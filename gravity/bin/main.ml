(* Gravitational motion simulator
   Run with --help for usage information.
 *)

open Gravlib
open Integrators

(* ---- CLI argument definitions ---- *)

open Cmdliner

let system =
  let doc = "Predefined system to simulate." in
  let docv = "SYSTEM" in
  let choices = Arg.enum (List.map (fun ((n,d),b) -> (n,(b,(n,d)))) Scenarios.systems) in
  let default = let ((n,d),b) = Scenarios.default_system in (b,(n,d)) in
  Arg.(value & opt choices default & info ["system"; "s"] ~doc ~docv)

let integrator =
  let doc = "Numerical integration method." in
  let docv = "INTEGRATOR" in
  (* the enum value is the integrator's name, since first-class modules
     cannot be compared for the help output *)
  let names = List.map (fun (_, (n, _)) -> n) Scenarios.integrators in
  let choices = Arg.enum (List.map (fun n -> (n, n)) names) in
  let default = Scenarios.default_integrator in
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

let dump_dir =
  let doc = "Directory for d-key state dumps; each press writes a \
             timestamped system file there (default: the current directory)." in
  Arg.(value & opt string "." & info ["dump-dir"] ~doc ~docv:"DIR")

(* ---- Main ---- *)

let load_system_file path =
  try Desktop.load_system path with
  | Systems.Parse_error m -> Printf.eprintf "%s: %s\n" path m; exit 1
  | Sys_error m -> Printf.eprintf "%s\n" m; exit 1

let run sys integrator_name fps0 softness bench_iters file_path dump_dir =
  let open Utils in
  let system, (system_name, system_desc) =
    Option.fold ~none:sys ~some:load_system_file file_path in
  let (module Integrator) =
    fst (Option.get (Scenarios.find_integrator integrator_name))
  in
  let module GravSim = Gravity.Sim2D (Integrator) in
  let colours, bodies = unzip system in
  let masses = List.map (fun (m,_,_) -> m) bodies in
  let grav = GravSim.system softness bodies in

  Format.printf "\nRunning system '%s' (%d bodies).\n" system_name (List.length system);
  Format.printf "Using integrator '%s'.\n%!" integrator_name;

  match bench_iters with
  | Some num_iter ->
    let energy_of_state, intcon, s0 = grav in
    let is = intcon.init (1.0 /. fps0) in
    let no_kick = Fun.(const id) in
    let step (is, st) =
      ignore (energy_of_state (snd st));
      let _, is', st' = intcon.advance is no_kick st in
      is', st'
    in
    let t0 = Desktop.now () in
    ignore (iterate num_iter step (is, (0.0, s0)));
    let elapsed = Desktop.now () -. t0 in
    let name = Printf.sprintf "system %s" system_name in
    Format.printf "%s: %d iterations in %.3f s (%.1f iters/s)\n%!"
      name num_iter elapsed (float_of_int num_iter /. elapsed)
  | None ->
    let module App = Nbodysim.Make (Cairo_render) in
    let app = App.app grav (system_name, system_desc) masses colours
        (1.0 /. fps0) (Desktop.now () +. 0.5)
        ~now:Desktop.now ~dump_name:Desktop.dump_name
        ~save_dump:(Desktop.save_dump dump_dir)
    in
    Gtktools.with_system Gtktools.setup_pixmap_backing
      Gtktools.animate_with_loop app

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
    @ List.map man_entry (List.map (fun ((n,d),_) -> (n,d)) Scenarios.systems)
    @ [ `S "INTEGRATORS" ]
    @ List.map man_entry (List.map (fun (_,(n,d)) -> (n,d)) Scenarios.integrators)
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
  Cmd.v info Term.(const run $ system $ integrator $ fps $ softness $ bench $ system_file $ dump_dir)

let () = if not !Sys.interactive then exit (Cmd.eval cmd) else ()
