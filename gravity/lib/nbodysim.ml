open Utils
open Algebra.VectorOps (Algebra.Float2D)

exception IgnoredKey

module Trails = struct
  type point = Algebra.Float2D.t
  type t = point list list (* per body, newest first *)

  let max_len = 480 (* for motion trails *)

  (* Add [point] to the newest-first [trail], dropping the oldest point when
     the trail exceeds [max_len]. *)
  let push max_len point trail =
    let trail' = point :: trail in
    if List.length trail' <= max_len then trail'
    else List.rev (List.tl (List.rev trail'))

  let empty n : t = List.init n (fun _ -> [])
  let add : point list -> t -> t = List.map2 (push max_len)
  let iter2 (f : int -> 'a -> point list -> unit) : 'a list -> t -> unit =
    List.iter2 (fun x points -> f (List.length points) x points)
end

type thrust_mode = Absolute | Tangential | Radial

type 's state = { kx: float (* spatial zoom factor *)
                ; dt: float (* simulated time delta per step *)
                ; n_steps: int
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
                ; co_rotate: bool (* if true, rotate so thrust points up *)
                ; trails: Trails.t option
                ; relative_trails: bool
                ; size: float * float (* drawing area size as of the last draw *)
                }

let mode_string = function
  | Absolute -> "abs"
  | Tangential -> "tan"
  | Radial -> "rad"

let some_if b x = if b then Some x else None
let two_pi = 8. *. atan 1.0
let next_body n i = (i + 1) mod n
let impulse_factor = 2.0
let shift = 0x1_0000

let wrap_angle a =
  let y = Float.rem a two_pi in
  if y > Float.pi then y -. two_pi
  else if y < -.Float.pi then y +. two_pi
  else y

let rotate angle (vx, vy) =
  let c = cos angle and s = sin angle in
  (vx *. c -. vy *. s, vx *. s +. vy *. c)

let norm v = sqrt (v <*> v)

let normalize v =
  let n = norm v in
  if n > 0.0 then (v </ n) else (0.0, 0.0)

let rel_velocity masses ps sel ref =
  let velocity mass p = if mass > 0.0 then p </ mass else (0.0, 0.0) in
  let nth_velocity n = velocity (List.nth masses n) (List.nth ps n) in
  nth_velocity sel <-> nth_velocity ref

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
    | Radial -> (List.nth qs s.reference) <-> (List.nth qs s.selected)
  in
  let (x, y) = normalize vdir in
  (if x = 0.0 && y = 0.0 then (0.0, 1.0) else (x, y))
  |> rotate s.thrust_angle

(* ----------- Drawing tools -------------- *)
let set_rgb cr (r,g,b) = Cairo.set_source_rgb cr r g b
let set_rgba cr (r,g,b) a = Cairo.set_source_rgba cr r g b a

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

let trails cr n colour points =
  let k_alpha = 0.65 /. float_of_int n in
  Utils.cons_pairs points
  |> List.iteri (fun i ((x0,y0), (x1,y1)) ->
      set_rgba cr colour (0.75 -. k_alpha *. float_of_int i);
      Cairo.move_to cr x0 y0;
      Cairo.line_to cr x1 y1;
      Cairo.stroke cr)

let in_zoomed_view cr cx cy kx f =
  Cairo.save cr;
  Cairo.translate cr cx cy;
  Cairo.scale cr kx (~-.kx);
  f cr (norm (Cairo.device_to_user_distance cr 3.0 0.0));
  Cairo.restore cr

let in_relative_frame cr phi (ox,oy) f =
  Cairo.save cr;
  Cairo.rotate cr phi;
  Cairo.translate cr (~-.ox) (~-.oy);
  f cr;
  Cairo.restore cr

(* Position of world point p in view reference frame relative to position
   o and rotation phi. Capturing trails in this space can show orbits
   and trajectories in interesting ways. *)
let relative_point phi o p = rotate phi (p <-> o)

(* The on-screen device point of world point p under the view mapping used
   by in_zoomed_view and in_relative_frame (centre cx, cy; zoom kx with
   the y axis reflected; rotation phi about the origin o), and its inverse. *)
let device_point cx cy kx phi o p =
  let x, y = relative_point phi o p in
  (cx +. kx *. x, cy -. kx *. y)

let world_point cx cy kx phi o (sx, sy) =
  let rx = (sx -. cx) /. kx and ry = (cy -. sy) /. kx in
  let vx, vy = rotate (~-.phi) (rx, ry) in
  let ox, oy = o in
  (ox +. vx, oy +. vy)

(* picking: the body whose on-screen position is nearest to (sx, sy),
   if within [pick_radius] device pixels *)
let pick_radius = 15.0

let pick_body cx cy kx phi o qs (sx, sy) =
  let x0, y0 = world_point cx cy kx phi o (sx, sy) in
  let r = pick_radius /. kx in
  let r2 = r *. r in
  let sq x = x *. x in
  let d2 (x, y) = sq (x -. x0) +. sq (y -. y0) in
  match List.mapi (fun i p -> (i, p)) qs with
  | [] -> None
  | (i0, p0) :: rest ->
    let i, d =
      List.fold_left (fun (i, d) (j, p) ->
          let d' = d2 p in
          if d' < d then (j, d') else (i, d))
        (i0, d2 p0) rest
    in
    if d <= r2 then Some i else None

let view_spec s =
  some_if s.relative_trails
    (s.focus, (some_if s.co_rotate (s.thrust_mode, s.thrust_angle, s.selected, s.reference)))


let state_machine (energy_of_state, advance, s0) masses colours spf t_start =

  let v_ref = typical_speed masses (snd s0) /. 32.0 in
  let empty_trails = Trails.empty (List.length masses) in
  let toggle_trails = function | None -> Some empty_trails | Some _ -> None in
  let maybe_reset_trails s s' =
    if view_spec s = view_spec s' then s'
    else { s' with trails = Option.map (fun _ -> empty_trails) s.trails }
  in
  let adjust factor a n =
    (* multiply n by approx factor, keeping n an integer and a/n constant *)
    let adjusted_n = Float.(max 1.0 (round (factor *. (of_int n)))) in
    a *. (adjusted_n /. Float.of_int n), int_of_float adjusted_n
  in
  let adjust' factor a n =
    (* multiply n by approx factor, keeping n an integer and a*n constant *)
    let adjusted_n = Float.(max 1.0 (round (factor *. (of_int n)))) in
    a *. (Float.of_int n /. adjusted_n), int_of_float adjusted_n
  in
  let add_impulse k s (t, (qs, ps)) =
    let i = k *. v_ref *. impulse_factor ** (float_of_int s.thrust_steps) in
    let dp = i *. List.nth masses s.selected *> thrust_vec s masses qs ps in
    let ps' = List.mapi (fun i p -> if i = s.selected then p <+> dp else p) ps in
    (t, (qs, ps'))
  in
  let apply_kick k s = {s with ds = add_impulse k s s.ds} in
  let adjust_thrust delta s =
    {s with thrust_steps = Utils.clamp (-6) 6 (delta + s.thrust_steps)}
  in
  let rotate_thrust k s =
    {s with thrust_angle = wrap_angle (s.thrust_angle +. k *. two_pi /. 64.0)}
  in
  let bindings =
    [ (Char.code '<', "<",  "slower frame rate (more steps per frame)",
       fun s -> let spf_target, n_steps = adjust 1.25 s.spf_target s.n_steps in {s with spf_target; n_steps})
    ; (Char.code '>', ">",  "faster frame rate (fewer steps per frame)",
       fun s -> let spf_target, n_steps = adjust 0.8  s.spf_target s.n_steps in {s with spf_target; n_steps})
    ; (Char.code '[', "[",  "coarser integration (larger time step)",
       fun s -> let dt, n_steps = adjust' 0.5 s.dt s.n_steps in {s with dt; n_steps})
    ; (Char.code ']', "]",  "finer integration (smaller time step)",
       fun s -> let dt, n_steps = adjust' 2.0 s.dt s.n_steps in {s with dt; n_steps})
    ; (Char.code '+', "+",  "speed up simulated time",
       fun s -> let q, n_steps = adjust' 1.25 1.25 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; (Char.code '_', "_",  "slow down simulated time",
       fun s -> let q, n_steps = adjust' 0.8 0.8 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; (Char.code 'r', "r",  "reverse time", fun s -> {s with dt=(~-.(s.dt))})
    ; (Char.code '-', "-",  "zoom out", fun s -> {s with kx=s.kx/.1.25})
    ; (Char.code '=', "=",  "zoom in", fun s -> {s with kx=s.kx*.1.25})
    ; (Char.code 'i', "i",  "reset to initial positions and velocities",
       fun s -> {s with ds=(0.0,s0); trails = Option.map (fun _ -> empty_trails) s.trails})
    ; (Char.code 's', "s",  "select the next body", fun s -> {s with selected = next_body (List.length colours) s.selected})
    ; (Char.code 'S', "S",  "select the next reference body", fun s -> {s with reference = next_body (List.length colours) s.reference})
    ; (Char.code '0', "0",  "centre view on origin", fun s -> {s with focus=None})
    ; (Char.code 'c', "c",  "centre view on selected body", fun s -> {s with focus = Some s.selected})
    ; (Char.code 'C', "C",  "centre view on reference body", fun s -> {s with focus = Some s.reference})
    ; (Char.code 'x', "x",  "cycle thrust direction mode",
       fun s -> {s with thrust_mode = match s.thrust_mode with
         | Absolute -> Tangential
         | Tangential -> Radial
         | Radial -> Absolute})
    ; (GdkKeysyms._Left, "←",  "rotate thrust direction anti-clockwise", rotate_thrust 1.0)
    ; (GdkKeysyms._Right, "→", "rotate thrust direction clockwise", rotate_thrust (-1.0))
    ; (GdkKeysyms._Up, "↑", "apply a forward thrust kick", apply_kick 1.0)
    ; (GdkKeysyms._Down, "↓", "apply a reverse thrust kick", apply_kick (-1.0))
    ; (shift + GdkKeysyms._Up, "Shift+↑",   "continuous thrust forward on",  fun s -> {s with thrust = Some 1.0})
    ; (shift + GdkKeysyms._Down, "Shift+↓", "continuous thrust reverse on", fun s -> {s with thrust = Some (-1.0)})
    ; (Char.code '.', ".", "continuous thrust off", fun s -> {s with thrust = None})
    ; (Char.code 'a', "a",  "increase the impulse size", adjust_thrust 1)
    ; (Char.code 'z', "z",  "decrease the impulse size", adjust_thrust (-1))
    ; (Char.code '/', "/",  "reset thrust angle to zero", fun s -> {s with thrust_angle = 0.})
    ; (Char.code '?', "?", "reset thrust angle to 90°", fun s -> {s with thrust_angle = Float.pi /. 2.})
    ; (Char.code 'u', "u",  "toggle co-rotation of view with thrust", fun s -> {s with co_rotate = not s.co_rotate})
    ; (Char.code 't', "t",  "toggle motion trails", fun s -> {s with trails = toggle_trails s.trails})
    ; (Char.code 'm', "m",  "toggle trail mode (abs/rel)", fun s -> {s with relative_trails = not s.relative_trails})
    ; (Char.code 'h', "h",  "toggle this help screen", fun s -> {s with show_help = not s.show_help})
    ; (Char.code 'Q', "Q",  "quit", fun s -> {s with stop=true})
    ]
  in

  let draw_help (width,height) cr =
    (* dim the simulation behind the help *)
    set_rgba cr (0.0,0.0,0.0) 0.4;
    Cairo.rectangle cr 0. 0. ~w:width ~h:height;
    Cairo.fill cr;

    let title = "Key bindings" in
    set_rgb cr (1.0, 1.0, 1.0);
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
        Cairo.set_source_rgb cr 1.0 1.0 1.0;
        Cairo.set_font_size cr 13.;
        Cairo.move_to cr x (y0 +. float_of_int i *. line_h);
        Cairo.show_text cr (label ^ "  " ^ desc)) entries
    in
    draw_col left x0;
    draw_col right (x0 +. col_width);
    (* mouse hints under the key list *)
    let y = y0 +. float_of_int (max (List.length left) (List.length right)) *. line_h +. 30. in
    Cairo.set_source_rgb cr 1.0 1.0 1.0;
    Cairo.set_font_size cr 13.;
    Cairo.move_to cr x0 y;
    Cairo.show_text cr "Click a body to select it; shift-click to set the reference body."
  in

  let draw (width,height) cr st =
    let st = { st with size = width, height } in
    let t0, ((qs, ps) as s0) = st.ds in
    let origin = match st.focus with
      | None -> (0.0,0.0)
      | Some i -> List.nth qs i
    in
    let cx, cy = width /. 2., height /. 2. in
    let (ux,uy) as uvec = thrust_vec st masses qs ps in
    let u_phi = if st.co_rotate then atan2 ux uy else 0.0 in
    let draw_trails cr = Option.iter (Trails.iter2 (trails cr) colours) st.trails in

    in_zoomed_view cr cx cy st.kx (fun cr pixel ->
      (* after-image trails: previous body positions, drawn in the
         reference frame they were captured in *)
      Cairo.set_line_width cr (0.5 *. pixel);
      if st.relative_trails then draw_trails cr;

      in_relative_frame cr u_phi origin (fun cr ->
        if not st.relative_trails then draw_trails cr;

        (* bodies *)
        List.iter2 (fun colour pt ->
          set_rgb cr colour;
          circle cr (pt, pixel);
          Cairo.fill cr) colours qs;

        Cairo.set_line_width cr (0.75 *. pixel); (* applies to everything else *)
        let q_sel = List.nth qs st.selected in

        (* cross marker at the reference body *)
        set_rgb cr (List.nth colours st.reference);
        cross cr (List.nth qs st.reference) (3.0 *. pixel);
        Cairo.stroke cr;

        (* ring highlight around the selected body *)
        set_rgb cr (List.nth colours st.selected);
        circle cr (q_sel, 2.0 *. pixel);
        Cairo.stroke cr;

        (* thrust direction line from the selected body *)
        let len = 5.0 +. 0.5 *. float_of_int st.thrust_steps in
        segment cr q_sel ((pixel *. len) *> uvec);
        Cairo.stroke cr));

    (* Status bar *)
    Cairo.select_font_face cr "Menlo";
    let energy = energy_of_state s0 in
    let t_now = get_time () in
    let spf_actual = 0.98 *. st.spf_actual +. 0.02 *. (t_now -. st.t_last) in
    let fps = 1. /. spf_actual in
    let n, dt = st.n_steps, st.dt in
    let thrust_deg = int_of_float (Float.round (st.thrust_angle *. (180.0 /. Float.pi))) in
    let thrust_state = match st.thrust with None -> "off" | Some 1.0 -> "fwd" | Some _ -> "rev" in
    let text = Printf.sprintf "T:%6.2f, H:%8.5g, FPS:%4.0f(%.0f), N: %d N*DT: %f ms, THRUST:%3d° %s MAG %d %s"
                  t0 energy fps (1.0 /. st.spf_target) n (1000.0 *. float_of_int n *. dt)
                  thrust_deg (mode_string st.thrust_mode) st.thrust_steps thrust_state
    in
    Cairo.set_source_rgb cr 0.9 0.9 0.9;
    Cairo.move_to cr 8. (height -. 8.);
    Cairo.set_font_size cr 13.;
    Cairo.show_text cr text;
    if st.show_help then begin
      draw_help (width,height) cr;
      { st with t_last=t_now; spf_actual }
    end else
      let to_frame = if st.relative_trails then relative_point u_phi origin else Fun.id in
      let trails = Option.map (Trails.add (List.map to_frame qs)) st.trails in
      let thruster sign = fun f ds -> f (add_impulse (sign *. dt) st ds) in
      let advance' = Option.fold ~none:Fun.id ~some:thruster st.thrust (advance dt) in
      { st with ds=iterate n advance' st.ds; trails; t_last=t_now; spf_actual}
  in
  let handle s code =
    match List.find_opt (fun (key,_,_,_) -> key = code) bindings with
    | Some (_,_,_,hand) -> hand s
    | None -> raise IgnoredKey
  in

  let key_press s ev =
    let code, st = GdkEvent.Key.(keyval ev, state ev) in
    (* only fold the shift flag into keys whose keysym ignores shift, e.g. arrows *)
    let code = if List.mem `SHIFT st && code >= 0xff00 then code + shift else code in
    try maybe_reset_trails s (handle s code), true
    with IgnoredKey -> s, true
  in

  let button_press s ev =
    let open GdkEvent.Button in
    if button ev <> 1 then (s, true)
    else
      let w, h = s.size in
      if w <= 0.0 || h <= 0.0 then (s, true)
      else
        let _, (qs, ps) = s.ds in
        let origin = match s.focus with
          | None -> (0.0,0.0)
          | Some i -> List.nth qs i
        in
        let uphi = if s.co_rotate then
          let ux, uy = thrust_vec s masses qs ps in atan2 ux uy
        else 0.0
        in
        match pick_body (w/.2.) (h/.2.) s.kx uphi origin qs (x ev, y ev) with
        | Some i ->
          (* shift is the lowest modifier bit; primary click selects the
             body, shift-click the reference body *)
          let s' = if state ev land 1 <> 0 then { s with reference = i } else { s with selected = i } in
          maybe_reset_trails s s', true
        | None -> s, true
  in
  let n_steps = 32 in
  ( { dt=spf/.(float_of_int n_steps); n_steps; spf_target=spf; spf_actual=spf
    ; kx=80.0; t_last=t_start; ds=(0.0, s0); stop=false; focus=None; co_rotate=false
    ; show_help=false; selected=0; reference=0; thrust_angle=0.0; thrust_mode=Tangential
    ; thrust_steps=0; thrust=None; trails = Some empty_trails; relative_trails=false; size=(0.,0.) },
    (fun s -> s.spf_target), (fun s -> s.stop), draw,
    [ `KEY_PRESS; `KEY_RELEASE; `BUTTON_PRESS ],
    [ Gtktools.link (fun cs -> cs#key_press) key_press
    ; Gtktools.link (fun cs -> cs#button_press) button_press ])
  (* end of state_machine *)

let stop sref = (!sref).stop
let gtk_system spf colours masses def = state_machine def masses colours spf (get_time ()  +. 0.5)
