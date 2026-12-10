open Utils
open Algebra.VectorOps (Algebra.Float2D)

exception IgnoredKey

type thrust_mode = Absolute | Tangential | Radial

type 's state = { kx: float (* spatial zoom factor *)
                ; kt: float (* simulated seconds per real second *)
                ; grain: float (* target integration step (grain) *)
                ; pending: float (* accrued but not yet integrated sim time *)
                ; spf_target: float (* target seconds per frame *)
                ; spf_actual: float (* actual seconds per frame *)
                ; ds: float * 's (* simulated time and coordinates *)
                ; t_last: float (* physical time of last frame *)
                ; stop: bool
                ; focus: int option
                ; show_help: bool
                ; selected: int
                ; reference: int
                ; thrust_angle: float (* radians *)
                ; thrust_mode: thrust_mode
                ; thrust_steps: int (* logarithmic impulse size *)
                ; thrust: float option
                }

type shape = Point of (float * float)
           | Disc of int * (float * float)

let mode_string = function
  | Absolute -> "abs"
  | Tangential -> "tan"
  | Radial -> "rad"

let two_pi = 8. *. atan 1.0
let next_body n i = (i + 1) mod n
let impulse_factor = 2.0
let shift = 0x1_0000
let max_sim_delta = 0.5   (* per-frame sim-time cap (simulated seconds) *)
let max_steps = 2048      (* per-frame integration step cap *)

(* Plan the frame: adaptive step count for the total sim time at the target
   grain, returning the count and the exact step size covering the total. *)
let plan_frame total grain =
  let n = Float.(round (abs total /. grain)) in
  let n' = Utils.clamp 1 max_steps (int_of_float n) in
  (n', total /. float_of_int n')

let wrap_angle a =
  let y = Float.rem a two_pi in
  if y > Float.pi then y -. two_pi
  else if y < -.Float.pi then y +. two_pi
  else y

let rotate angle (vx, vy) =
  let c = cos angle and s = sin angle in
  (vx *. c -. vy *. s, vx *. s +. vy *. c)

let normalize v =
  let n = sqrt (v <*> v) in
  if n > 0.0 then (v </ n) else (0.0, 0.0)

let rel_velocity masses ps sel ref =
  let velocity mass p = if mass > 0.0 then p </ mass else (0.0, 0.0) in
  velocity (List.nth masses sel) (List.nth ps sel)
  <-> velocity (List.nth masses ref) (List.nth ps ref)

let typical_speed masses momenta =
  let speeds =
    List.filter_map (fun (m, q) ->
      if m > 0.0 then Some (sqrt (q <*> q) /. m) else None)
      (List.combine masses momenta)
  in
  let n = List.length speeds in
  if n = 0 then 0.0
  else List.fold_left (+.) 0.0 speeds /. float_of_int n

let thrust_vec s masses qs ps =
  let vdir = match s.thrust_mode with
    | Absolute -> (0.0, 0.0)
    | Tangential -> rel_velocity masses ps s.selected s.reference
    | Radial -> (List.nth qs s.selected) <-> (List.nth qs s.reference)
  in
  let (x, y) = normalize vdir in
  (if x = 0.0 && y = 0.0 then (1.0, 0.0) else (x, y))
  |> rotate s.thrust_angle

let set_colour cr (r,g,b) = Cairo.set_source_rgb cr r g b

let circle cr ((x,y), r) =
  Cairo.arc cr x y ~r ~a1:0. ~a2:two_pi;
  Cairo.Path.close cr

let cross cr (x, y) r =
  Cairo.move_to cr (x -. r) y;
  Cairo.line_to cr (x +. r) y;
  Cairo.move_to cr x (y -. r);
  Cairo.line_to cr x (y +. r)

let segment cr (sx, sy) (dx, dy) =
  Cairo.move_to cr sx sy;
  Cairo.line_to cr (sx +. dx) (sy +. dy)

let in_world_coordinates cx cy kx (ox,oy) cr f =
  Cairo.save cr;
  Cairo.translate cr cx cy;
  Cairo.scale cr kx (~-.kx);
  Cairo.translate cr (~-.ox) (~-.oy);
  f cr (uncurry max (Cairo.device_to_user_distance cr 3.0 3.0));
  Cairo.restore cr


let state_machine (energy_of_state, advance, s0) masses colours spf t_start =

  let v_ref = typical_speed masses (snd s0) /. 32.0 in

  let add_impulse k s qs ps =
    let i = k *. v_ref *. impulse_factor ** (float_of_int s.thrust_steps) in
    let dp = i *. List.nth masses s.selected *> thrust_vec s masses qs ps in
    List.mapi (fun i p -> if i = s.selected then p <+> dp else p) ps
  in
  let apply_kick sign ({ds=(t, (qs,ps)); _} as s) =
    {s with ds = (t, (qs, add_impulse sign s qs ps))}
  in
  let apply_thrust s sign dt (t, (qs, ps)) =
    (t, (qs, add_impulse (sign *. dt) s qs ps))
  in
  let adjust_thrust delta s =
    {s with thrust_steps = Utils.clamp (-6) 6 (delta + s.thrust_steps)}
  in
  let rotate_thrust k s =
    {s with thrust_angle = wrap_angle (s.thrust_angle +. k *. two_pi /. 32.0)}
  in
  let bindings =
    [ (Char.code '<', "<",  "slower frame rate", fun s -> {s with spf_target=1.25 *. s.spf_target})
    ; (Char.code '>', ">",  "faster frame rate", fun s -> {s with spf_target=max 0.005 (0.8 *. s.spf_target)})
    ; (Char.code '[', "[",  "coarser integration (larger step)", fun s -> {s with grain = s.grain *. 2.0})
    ; (Char.code ']', "]",  "finer integration (smaller step)", fun s -> {s with grain = s.grain *. 0.5})
    ; (Char.code '+', "+",  "speed up simulated time", fun s -> {s with kt = s.kt *. 1.25})
    ; (Char.code '_', "_",  "slow down simulated time", fun s -> {s with kt = s.kt *. 0.8})
    ; (Char.code 'r', "r",  "reverse time", fun s -> {s with kt=(~-.(s.kt))})
    ; (Char.code '-', "-",  "zoom out", fun s -> {s with kx=s.kx/.1.25})
    ; (Char.code '=', "=",  "zoom in", fun s -> {s with kx=s.kx*.1.25})
    ; (Char.code 'i', "i",  "reset to initial positions and velocities", fun s -> {s with ds=(0.0,s0)})
    ; (Char.code 's', "s",  "select the next body", fun s -> {s with selected = next_body (List.length colours) s.selected})
    ; (Char.code 'S', "S",  "select the next reference body", fun s -> {s with reference = next_body (List.length colours) s.reference})
    ; (Char.code '0', "0",  "centre view on origin", fun s -> {s with focus=None})
    ; (Char.code 'c', "c",  "centre view on selected body", fun s -> {s with focus = Some s.selected})
    ; (Char.code 'C', "C",  "centre view on reference body", fun s -> {s with focus = Some s.reference})
    ; (GdkKeysyms._Left, "←",  "rotate thrust direction anti-clockwise", rotate_thrust 1.0)
    ; (GdkKeysyms._Right, "→", "rotate thrust direction clockwise", rotate_thrust (-1.0))
    ; (GdkKeysyms._Up, "↑", "apply a forward thrust kick", apply_kick 1.0)
    ; (GdkKeysyms._Down, "↓", "apply a reverse thrust kick", apply_kick (-1.0))
    ; (shift + GdkKeysyms._Up, "Shift+Up",   "continuous thrust forward on",  fun s -> {s with thrust = Some 1.0})
    ; (shift + GdkKeysyms._Down, "Shift+Down", "continuous thrust reverse on", fun s -> {s with thrust = Some (-1.0)})
    ; (Char.code '.', ".", "continuous thrust off", fun s -> {s with thrust = None})
    ; (Char.code 'a', "a",  "increase the impulse size", adjust_thrust 1)
    ; (Char.code 'z', "z",  "decrease the impulse size", adjust_thrust (-1))
    ; (Char.code '/', "/",  "reset thrust angle to zero", fun s -> {s with thrust_angle = 0.})
    ; (Char.code '\\',"\\", "reset thrust angle to 90°", fun s -> {s with thrust_angle = Float.pi /. 2.})
    ; (Char.code 'x', "x",  "cycle thrust direction mode",
       fun s -> {s with thrust_mode = match s.thrust_mode with
         | Absolute -> Tangential
         | Tangential -> Radial
         | Radial -> Absolute})
    ; (Char.code 'h', "h",  "toggle this help screen", fun s -> {s with show_help = not s.show_help})
    ; (Char.code 'q', "q",  "quit", fun s -> {s with stop=true})
    ]
  in

  let draw_help (width,height) cr =
    (* dim the simulation behind the help *)
    Cairo.set_source_rgba cr 0.0 0.0 0.0 0.4;
    Cairo.rectangle cr 0. 0. ~w:width ~h:height;
    Cairo.fill cr;

    let title = "Key bindings" in
    Cairo.set_source_rgb cr 1.0 1.0 1.0;
    Cairo.set_font_size cr 26.;
    let te = Cairo.text_extents cr title in
    Cairo.move_to cr ((width -. te.width) /. 2.) 50.;
    Cairo.show_text cr title;

    (* two columns of (key, description) lines *)
    let n_left = (List.length bindings + 1) / 2 in
    let left, right = Utils.split_at n_left bindings in
    let line_h = 22. and x0 = 30. and y0 = 110. in
    let col_width = (width -. x0 *. 2.) /. 2. in
    let draw_col entries x =
      List.iteri (fun i (_, label, desc, _) ->
        let y = y0 +. float_of_int i *. line_h in
        Cairo.set_source_rgb cr 1.0 1.0 1.0;
        Cairo.set_font_size cr 13.;
        Cairo.move_to cr x y;
        Cairo.show_text cr (label ^ "  " ^ desc)) entries
    in
    draw_col left x0;
    draw_col right (x0 +. col_width)
  in

  let draw (width,height) cr st =
    let t0, ((qs, ps) as s0) = st.ds in
    let origin = match st.focus with
      | None -> (0.0,0.0)
      | Some i -> List.nth qs i
    in
    Cairo.select_font_face cr "Menlo";
    in_world_coordinates (width/.2.) (height/.2.) st.kx origin cr
      (fun cr pixel ->
        qs |> List.map (fun (x,y) -> Point (x,y))
        |> List.combine colours
        |> List.iter (fun (colour, shape) ->
          set_colour cr colour;
          circle cr (match shape with
            | Point pt    -> (pt, pixel)
            | Disc (r,pt) -> (pt, float r));
          Cairo.fill cr);
        Cairo.set_line_width cr (0.75 *. pixel);
        (* cross marker at the reference body *)
        set_colour cr (List.nth colours st.reference);
        cross cr (List.nth qs st.reference) (3.0 *. pixel);
        Cairo.stroke cr;
        (* ring highlight around the selected body *)
        let q_sel = List.nth qs st.selected in
        set_colour cr (List.nth colours st.selected);
        circle cr (q_sel, 2.0 *. pixel);
        Cairo.stroke cr;
        (* thrust direction line from the selected body *)
        let uvec = thrust_vec st masses qs ps
        and len = 5.0 +. 0.5 *. float_of_int st.thrust_steps in
        segment cr q_sel ((pixel *. len) *> uvec);
        Cairo.stroke cr);

    let energy = energy_of_state s0 in
    let t_now = get_time () in
    let spf_actual = 0.98 *. st.spf_actual +. 0.02 *. (t_now -. st.t_last) in
    let fps = 1. /. spf_actual in
    (* plan this frame's integration: real elapsed times the time scale, capped *)
    let elapsed = t_now -. st.t_last in
    let total = st.pending +. elapsed *. st.kt in
    let capped = Utils.clamp (~-.max_sim_delta) max_sim_delta total in
    let n, dt' = plan_frame capped st.grain in
    let thrust_deg = int_of_float (Float.round (st.thrust_angle *. (180.0 /. Float.pi))) in
    let thrust_state = match st.thrust with None -> "off" | Some 1.0 -> "fwd" | Some _ -> "rev" in
    let text = Printf.sprintf "T:%6.2f s, H:%8.5g, FPS:%4.0f(%.0f), KT:%.2f, N:%3d, DT:%6.3f ms, THRUST:%3d° %s MAG %d, THR:%s"
                  t0 energy fps (1.0 /. st.spf_target) st.kt n (1000.0 *. dt')
                  thrust_deg (mode_string st.thrust_mode) st.thrust_steps thrust_state in

    Cairo.set_source_rgb cr 0.9 0.9 0.9;
    Cairo.move_to cr 8. (height -. 8.);
    Cairo.set_font_size cr 13.;
    Cairo.show_text cr text;
    if st.show_help then begin
      draw_help (width,height) cr;
      { st with t_last=t_now; spf_actual }
    end else
      let thruster sign = fun f ds -> f (apply_thrust st sign dt' ds) in
      let advance' = Option.fold ~none:Fun.id ~some:thruster st.thrust (advance dt') in
      { st with ds=iterate n advance' st.ds; pending=total -. capped; t_last=t_now; spf_actual} in

  let handle s code =
    match List.find_opt (fun (key,_,_,_) -> key = code) bindings with
    | Some (_,_,_,hand) -> hand s
    | None -> raise IgnoredKey
  in

  let key_press s ev =
    let code, st = GdkEvent.Key.(keyval ev, state ev) in
    (* only fold the shift flag into keys whose keysym ignores shift, e.g. arrows *)
    let code = if List.mem `SHIFT st && code >= 0xff00 then code + shift else code in
    try handle s code, true
    with IgnoredKey -> s, true
  in
  let grain = spf /. 32.0 in
  ( { grain; pending=0.0; kt=1.0; spf_target=spf; spf_actual=spf
    ; kx=80.0; t_last=t_start; ds=(0.0, s0); stop=false; focus=None
    ; show_help=false; selected=0; reference=0; thrust_angle=0.0; thrust_mode=Tangential
    ; thrust_steps=0; thrust=None},
    (fun s -> s.spf_target), (fun s -> s.stop), draw,
    [ `KEY_PRESS; `KEY_RELEASE ], [ Gtktools.link (fun cs -> cs#key_press) key_press ])
  (* end of state_machine *)

let stop sref = (!sref).stop
let gtk_system spf colours masses def = state_machine def masses colours spf (get_time ()  +. 0.5)
