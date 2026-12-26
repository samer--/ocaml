(* Gravitational motion simulator
   Run with --help for usage information.
 *)

open Gravlib
open Algebra.Float2D
open Integrators

(* Colours are (r, g, b) triples in 0..1. *)

let red    = (1.0, 0.5, 0.5)
let yellow = (1.0, 1.0, 0.5)
let green  = (0.5, 1.0, 0.5)
let blue   = (0.5, 0.5, 1.0)
let white  = (1.0, 1.0, 1.0)

(* ---- Predefined systems ----
   Each system is a list of (colour, (mass, position, velocity)) tuples.
   Positions and velocities are 2D vectors. *)

let zeroV = (0.0, 0.0)
let unit1 = (1.0, 0.0)
let unit2 = (0.0, 1.0)

let systems =
  [ ("sun-two-planets",    "1 star, 2 planets"),
    [ yellow, (500., zeroV          , zeroV)
    ; blue,   (10. , unit1          ,  1.0 *> unit2)
    ; red,    (0.1 , negV (unit1)   , -1.0 *> unit2)
    ]
  ; ("sun-contra-planets", "1 star, 3 planets (one retrograde)"),
    [ yellow, (500.0, zeroV         , -0.15 *> unit2)
    ; blue,   (50.0 ,  1.00 *> unit1,  1.10 *> unit2)
    ; red,    (20.0 , -1.00 *> unit1,  1.00 *> unit2)
    ; green,  (20.0 , -1.50 *> unit1,  1.00 *> unit2)
    ]
  ; ("sun-planet-moons",   "1 star, 1 planet, 2 moons"),
    [ yellow, (500.0, zeroV           , -0.02 *> unit2)
    ; blue,   (  8.0,  2.00 *> unit1  ,  1.00 *> unit2)
    ; red,    (  0.1,  2.10 *> unit1  ,  1.60 *> unit2)
    ; white,  (  0.5,  2.20 *> unit1  ,  1.40 *> unit2)
    ]
  ; ("sun-two-planets-moons",   "1 star, 2 planets, 1 moon, 1 spacecraft"),
    [ yellow, (500.0, zeroV           , -0.02 *> unit2)
    ; blue,   (  8.0,  2.00 *> unit1  ,  1.00 *> unit2)
    ; green,  (  8.0, -4.00 *> unit1  , -0.70 *> unit2)
    ; red,    (0.001,  2.10 *> unit1  ,  1.60 *> unit2)
    ; white,  (  0.1,  2.20 *> unit1  ,  1.40 *> unit2)
    ]
  ; ("binary-suns",        "2 stars in tight orbit, 2 planets"),
    [ yellow, (300.,   0.08  *> unit1, -2.0 *> unit2)
    ; blue,   (300., (-0.08) *> unit1,  2.0 *> unit2)
    ; green,  ( 10.,  unit1          ,  1.5 *> unit2)
    ; red,    (  0.1, negV (unit1)   , -1.5 *> unit2)
    ]
  ; ("three-body",         "Stable figure-8 three-body orbit"),
    (* Stable figure-8 three-body orbit
       https://joemcewen.github.io/_pages/codes/3body/
       https://arxiv.org/abs/math/0011268 *)
    (let a, b, v = (0.97000436, 0.24308753, (0.46620368, 0.4323657)) in
    [ yellow, (256., (-.a,   b), negV v)
    ; green,  (256., (  a, -.b), negV v)
    ; red,    (256., zeroV     , 2. *> v)
    ])
  ]

(* ---- Integrators ---- *)

let integrators : ((module INTEGRATOR) * (string * string)) list =
  [ (module HamiltonianRK4),        ("rk4",    "Runge-Kutta 4th order (not symplectic)")
  ; (module HamiltonianARK3_2),     ("ark32",  "Runge-Kutta 3rd order (not symplectic)")
  ; (module HamiltonianARK5_4),     ("ark54",  "Runge-Kutta 5th order (not symplectic)")
  ; (module HamiltonianVerlet),     ("verlet", "Hamiltonian Verlet (symplectic, 2nd order)")
  ; (module Symplectic (Sym2)),     ("sym2",   "Symplectic 2nd order (Yoshida)")
  ; (module Symplectic (Sym3)),     ("sym3",   "Symplectic 3rd order (Yoshida)")
  ; (module Symplectic (Sym4)),     ("sym4",   "Symplectic 4th order (Yoshida)")
  ; (module Symplectic (Sym6)),     ("sym6",   "Symplectic 6th order (Yoshida)")
  ]

(* ---- CLI argument definitions ---- *)

open Cmdliner

let system =
  let doc = "Predefined system to simulate." in
  let docv = "SYSTEM" in
  let choices = Arg.enum (List.map (fun ((n,d),b) -> (n,(b,(n,d)))) systems) in
  let default = let ((n,d),b) = List.nth systems 2 in (b,(n,d)) in
  Arg.(value & opt choices default & info ["system"; "s"] ~doc ~docv)

let integrator =
  let doc = "Numerical integration method." in
  let docv = "INTEGRATOR" in
  (* the enum value is the integrator's name, since first-class modules
     cannot be compared for the help output *)
  let names = List.map (fun (_, (n, _)) -> n) integrators in
  let choices = Arg.enum (List.map (fun n -> (n, n)) names) in
  let default = List.nth names 4 in
  Arg.(value & opt choices default & info ["integrator"; "i"] ~doc ~docv)

let fps =
  let doc = "Initial frames per second." in
  Arg.(value & opt float 60.0 & info ["fps"] ~doc ~docv:"FPS")

let softness =
  let doc = "If positive, then softening parameter to avoid singularity at zero \
             distance (the gravitational potential smoothly transitions to a \
             quadratic well at this scale). If negative, then attraction turns \
             to repulsion at this scale." in
  Arg.(value & opt float 0.001 & info ["softness"] ~doc ~docv:"EPSILON")

let bench =
  let doc = "Run in offline benchmark mode with the given number of \
             iterations (no GUI window)." in
  Arg.(value & opt (some int) None & info ["bench"; "b"]
         ~doc ~docv:"ITERATIONS")

let system_file =
  let doc = "Load a system from a flat text file, overriding --system; \
             see the README for the format." in
  Arg.(value & opt (some string) None & info ["system-file"] ~doc ~docv:"PATH")

let dump_file =
  let doc = "Write the current state to this path when the d key is pressed \
             in the simulator; the file can be loaded again with --system-file." in
  Arg.(value & opt (some string) None & info ["dump-file"] ~doc ~docv:"PATH")

(* ---- Main ---- *)

let load_system_file path =
  let contents =
    Format.printf "Loading system from %s..." path;
    let ic = open_in path in
    let s = really_input_string ic (in_channel_length ic) in
    close_in ic; s
  in
  try
    let (name, desc), bodies = Systems.parse contents in
    (bodies, ((if name = "" then Filename.basename path else name), desc))
  with
  | Systems.Parse_error m -> Printf.eprintf "%s: %s\n" path m; exit 1
  | Sys_error m -> Printf.eprintf "%s\n" m; exit 1

let run sys integrator_name fps0 softness bench_iters file_path dump_file =
  let open Utils in
  let system, (system_name, system_desc) =
    Option.fold ~none:sys ~some:load_system_file file_path in
  let (module Integrator) =
    fst (List.find (fun (_, (n, _)) -> n = integrator_name) integrators)
  in
  let module GravSim = Gravity.Sim2D (Integrator) in
  let colours, bodies = unzip system in
  let masses = List.map (fun (m,_,_) -> m) bodies in
  let grav = GravSim.system softness bodies in

  Format.printf "\nRunning system '%s' (%d bodies).\n" system_name (List.length system);
  Format.printf "Using integrator '%s'.\n%!" integrator_name;

  match bench_iters with
  | Some num_iter ->
    let open Core_bench in
    let energy_of_state, intcon, s0 = grav in
    let is = intcon.init (1.0 /. fps0) in
    let no_kick = Fun.(const id) in
    let step (is, st) =
      ignore (energy_of_state (snd st));
      let _, is', st' = intcon.advance is no_kick st in
      is', st'
    in
    let name = Printf.sprintf "system %s" system_name in
    let run () = ignore (iterate num_iter step (is, (0.0, s0))) in
    Bench.bench [Bench.Test.create ~name run]
  | None ->
    Nbodysim.gtk_system grav (system_name, system_desc) masses colours
      (1.0 /. fps0) (get_time () +. 0.5) dump_file
    |> Gtktools.(with_system setup_pixmap_backing animate_with_loop)

let cmd =
  let doc = "Gravitational motion simulator with symbolic equation derivation." in
  let sdocs = Manpage.s_common_options in
  let exits = Cmd.Exit.defaults in
  let man_entry (name, desc) =
    `P (Printf.sprintf "$(b,%s) — %s" name desc)
  in
  let man =
    [ `S Manpage.s_description;
      `P "Simulates the motion of massive objects under mutual \
          gravitational attraction. The equations of motion are derived \
          symbolically from the Hamiltonian at startup, then evaluated \
          numerically each frame.";
      `S "SYSTEMS" ]
    @ List.map man_entry (List.map (fun ((n,d),_) -> (n,d)) systems)
    @ [ `S "INTEGRATORS" ]
    @ List.map man_entry (List.map (fun (_,(n,d)) -> (n,d)) integrators)
    @ [ `S "KEYBOARD CONTROLS";
        `P "Press q to quit, or h to display the available keyboard controls";
        `S Manpage.s_examples;
        `P "$(b,gravity --system sun-planet-moons --integrator verlet)";
        `P "$(b,gravity -s three-body -i sym4 --fps 50 --softness 0.002)";
        `P "$(b,gravity -s binary-suns --bench 1000)";
        `P "$(b,gravity --system-file my-system.txt -i sym4)";
        `S Manpage.s_bugs;
        `P "Report bugs at https://github.com/samer--/ocaml/issues" ]
  in
  let info = Cmd.info "gravity" ~version:"2.0" ~doc ~sdocs ~exits ~man in
  Cmd.v info Term.(const run $ system $ integrator $ fps $ softness $ bench $ system_file $ dump_file)

let () = if not !Sys.interactive then exit (Cmd.eval cmd) else ()
