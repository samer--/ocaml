module V = Algebra.VectorOps (Algebra.Float2D)
open V

exception IgnoredKey

module Trails = struct
  type point = Algebra.Float2D.t
  type t = int * point list list (* shared length, then per body an oldest-first trail *)

  let max_len = 480

  let empty n : t = (0, List.init n (fun _ -> []))
  let add (points : point list) ((n, trails) : t) : t =
    let trails' = List.map2 (fun p t -> t @ [p]) points trails in
    if n < max_len then (n + 1, trails')
    else (n, List.map List.tl trails')

  let iter2 (f : int -> 'a -> point list -> unit) xs (n, trails) =
    List.iter2 (fun x points -> f n x points) xs trails
end

type thrust_mode = Absolute | Tangential | Radial

type ('i, 's) state =
  { kx: float (* spatial zoom factor *)
  ; is: 'i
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
  ; lagrange: (int * int) option
  ; size: float * float (* drawing area size as of the last draw *)
  }


(* dummy state record for testing *)
let dummy =
  { is=(); spf_target=0.0; spf_actual=0.0; co_rotate=false; show_help=false;
    kx=0.0; t_last=0.0; ds=(0.0, ()); stop=false; focus=None; selected=0; reference=0;
    thrust_angle=0.0; thrust_mode=Tangential; thrust_steps=0; thrust=None;
    trails=Some (0, []); relative_trails=false; lagrange=None; size=(0.0, 0.0) }

type key =
  | Char of char
  | Left | Right | Up | Down
  | Shift_left | Shift_right | Shift_up | Shift_down

type ('i, 's, 'ctx) app =
  { initial: ('i, 's) state
  ; frame_period: ('i, 's) state -> float
  ; should_stop: ('i, 's) state -> bool
  ; draw: (float * float) -> 'ctx -> ('i, 's) state -> ('i, 's) state
  ; key_press: ('i, 's) state -> key -> ('i, 's) state * bool
  ; button_press: ('i, 's) state -> x:float -> y:float -> shift:bool -> ('i, 's) state * bool
  ; scroll: ('i, 's) state -> dy:float -> ('i, 's) state * bool
  }

let mode_string = function
  | Absolute -> "abs"
  | Tangential -> "tan"
  | Radial -> "rad"

let some_if b x = if b then Some x else None
let two_pi = 8. *. atan 1.0
let next_body n i = (i + 1) mod n
let impulse_factor = 2.0
let thrust_len steps = 5.0 +. 0.5 *. float_of_int steps
let pick_radius = 15.0
let shift = 0x1_0000

(* scroll zoom: exponential in the vertical scroll delta so zooming in
   and out feel symmetric, clamped to keep the view sane; scroll_sens is
   a feel knob tuned on a trackpad, with a positive delta zooming in *)
let zoom_sens = 0.04
let min_kx, max_kx = 0.1, 20000.0
let zoom kx dy = Utils.clamp min_kx max_kx (kx *. exp (zoom_sens *. dy))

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
  n, if n > 0.0 then (v </ n) else (0.0, 0.0)

let velocity mass p = if mass > 0.0 then p </ mass else (0.0, 0.0)

(* filename for a state dump: supports up to one dump per second.
   Pure UTC formatter used by tests; platform backends can use local time. *)
let dump_name_at now =
  let floor_div a b =
    let q = a / b in
    if (a mod b <> 0) && ((a < 0) <> (b < 0)) then q - 1 else q
  in
  let secs = int_of_float (floor now) in
  let days = floor_div secs 86400 in
  let secs_of_day = secs - days * 86400 in
  let hh = secs_of_day / 3600 in
  let mm = (secs_of_day mod 3600) / 60 in
  let ss = secs_of_day mod 60 in
  let z = days + 719468 in
  let era = floor_div z 146097 in
  let doe = z - era * 146097 in
  let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 in
  let y = yoe + era * 400 in
  let doy = doe - (365 * yoe + yoe / 4 - yoe / 100) in
  let mp = (5 * doy + 2) / 153 in
  let d = doy - (153 * mp + 2) / 5 + 1 in
  let m = mp + (if mp < 10 then 3 else -9) in
  let y = if m <= 2 then y + 1 else y in
  Printf.sprintf "dump%04d-%02d-%02dT%02d:%02d:%02d.sexp"
    y m d hh mm ss

let rel_velocity masses ps sel ref =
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
  let vel = match s.thrust_mode with
    | Absolute -> (0.0, 0.0)
    | Tangential -> rel_velocity masses ps s.selected s.reference
    | Radial -> (List.nth qs s.reference) <-> (List.nth qs s.selected)
  in
  let mag, uvec = normalize vel in
  (if mag = 0.0 then (0.0, 1.0) else uvec)
  |> rotate s.thrust_angle

(* world point p in the view frame: relative to the origin o, rotated by phi *)
let relative_point phi o p = rotate phi (p <-> o)

(* the device point of a world point under the view transform, and its inverse *)
let world_point (cx, cy) kx phi o (sx, sy) =
  o <+> rotate (~-.phi) ((sx -. cx, cy -. sy) </ kx)

(* the focused body's position, or the world origin when nothing is focused *)
let focus_point qs = Option.fold ~none:(0.0, 0.0) ~some:(List.nth qs)

(* the world angle of the thrust direction, or zero when not co-rotating *)
let view_angle co_rotate (ux, uy) = if co_rotate then atan2 ux uy else 0.0

let pick_body radius qs cursor =
  let r2 = S.sqr radius in
  let d2 p = sqrV (p <-> cursor) in
  match List.mapi (fun i p -> (i, d2 p)) qs with
  | [] -> None
  | (i0, d0) :: rest ->
    let i, min_d2 = List.fold_left (Utils.min_by snd) (i0, d0) rest in
    some_if (min_d2 <= r2) i

let view_spec s =
  some_if s.relative_trails
    (s.focus, (some_if s.co_rotate (s.thrust_mode, s.thrust_angle, s.selected, s.reference)))


module type BACKEND = sig
  type ctx
  val set_source_rgb : ctx -> float -> float -> float -> unit
  val set_source_rgba : ctx -> float -> float -> float -> float -> unit
  val arc : ctx -> float -> float -> r:float -> a1:float -> a2:float -> unit
  val close_path : ctx -> unit
  val move_to : ctx -> float -> float -> unit
  val line_to : ctx -> float -> float -> unit
  val rectangle : ctx -> float -> float -> w:float -> h:float -> unit
  val fill : ctx -> unit
  val stroke : ctx -> unit
  val save : ctx -> unit
  val restore : ctx -> unit
  val translate : ctx -> float -> float -> unit
  val scale : ctx -> float -> float -> unit
  val rotate : ctx -> float -> unit
  val set_line_width : ctx -> float -> unit
  val set_font_size : ctx -> float -> unit
  val select_font_face : ctx -> string -> unit
  val text_extents_width : ctx -> string -> float
  val show_text : ctx -> string -> unit
  val device_to_user_distance : ctx -> float -> float -> float * float
end

module Make (B : BACKEND) = struct
(* ----------- Drawing tools -------------- *)
let set_rgb cr (r,g,b) = B.set_source_rgb cr r g b
let set_rgba cr (r,g,b) a = B.set_source_rgba cr r g b a

let circle cr (x,y) r =
  B.arc cr x y ~r ~a1:0. ~a2:two_pi;
  B.close_path cr

let cross cr (x, y) r =
  B.move_to cr (x -. r) y;
  B.line_to cr (x +. r) y;
  B.move_to cr x (y -. r);
  B.line_to cr x (y +. r)

let cross' cr (x, y) r =
  B.move_to cr (x -. r) (y -. r);
  B.line_to cr (x +. r) (y +. r);
  B.move_to cr (x +. r) (y -. r);
  B.line_to cr (x -. r) (y +. r)

let vector cr (sx, sy) (dx, dy) =
  B.move_to cr sx sy;
  B.line_to cr (sx +. dx) (sy +. dy)

let trails cr n colour points =
  let k_alpha = 0.65 /. float_of_int Trails.max_len in
  let alpha0 = 0.75 -. k_alpha *. float_of_int n in
  Utils.cons_pairs points
  |> List.iteri (fun i ((x0,y0), (x1,y1)) ->
      set_rgba cr colour (alpha0 +. k_alpha *. float_of_int i);
      B.move_to cr x0 y0;
      B.line_to cr x1 y1;
      B.stroke cr)

let in_zoomed_view cr cx cy kx f =
  B.save cr;
  B.translate cr cx cy;
  B.scale cr kx (~-.kx);
  f cr (norm (B.device_to_user_distance cr 3.0 0.0));
  B.restore cr

let in_relative_frame cr phi (ox,oy) f =
  B.save cr;
  B.rotate cr phi;
  B.translate cr (~-.ox) (~-.oy);
  f cr;
  B.restore cr

let app (energy_of_state, (intcon : _ Integrators.controller), s0) name_desc masses colours spf t_start ~now ~dump_name ~save_dump =

  let v_ref = typical_speed masses (snd s0) /. 32.0 in
  let nbodies = List.length masses in
  let empty_trails = Trails.empty nbodies in
  let toggle_trails = function | None -> Some empty_trails | Some _ -> None in
  let maybe_reset_trails s s' =
    if view_spec s = view_spec s' then s'
    else { s' with trails = Option.map (fun _ -> empty_trails) s.trails }
  in
  let scale_frame_rate factor s =
    let ratio, is = intcon.scale_span factor s.is in
    { s with spf_target = s.spf_target *. ratio; is }
  in
  let scale_accuracy factor s = { s with is=intcon.scale_accuracy factor s.is } in
  let scale_time factor s = { s with is=snd (intcon.scale_span factor s.is) } in

  (* Thrust and impulse on selected body *)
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

  let dump (_, (qs, ps)) =
    let mk_body (rgb, (m, (q, p))) = (rgb, (m, q, velocity m p)) in
    let bodies = List.(map mk_body (combine colours (combine masses (combine qs ps)))) in
    save_dump (dump_name ()) (Systems.to_string (name_desc, bodies))
  in
  let bindings =
    [ (Char '<', "<",  "slower frame rate (more steps per frame)", scale_frame_rate 1.25)
    ; (Char '>', ">",  "faster frame rate (fewer steps per frame)", scale_frame_rate 0.8)
    ; (Char '[', "[",  "coarser integration (larger time step)", scale_accuracy 0.5)
    ; (Char ']', "]",  "finer integration (smaller time step)", scale_accuracy 2.0)
    ; (Char '+', "+",  "speed up simulated time", scale_time 1.25)
    ; (Char '_', "_",  "slow down simulated time", scale_time 0.8)
    ; (Char 'r', "r",  "reverse time", scale_time (-1.))
    ; (Char '-', "-",  "zoom out", fun s -> {s with kx=s.kx/.1.25})
    ; (Char '=', "=",  "zoom in", fun s -> {s with kx=s.kx*.1.25})
    ; (Char 'i', "i",  "reset to initial positions and velocities",
       fun s -> {s with ds=(0.0,s0); trails = Option.map (fun _ -> empty_trails) s.trails})
    ; (Char 'd', "d",  "dump the current state to a system file", fun s -> dump s.ds; s)
    ; (Char 's', "s",  "select the next body", fun s -> {s with selected = next_body nbodies s.selected})
    ; (Char 'S', "S",  "select the next reference body", fun s -> {s with reference = next_body nbodies s.reference})
    ; (Char '0', "0",  "centre view on origin", fun s -> {s with focus=None})
    ; (Char 'c', "c",  "centre view on selected body", fun s -> {s with focus = Some s.selected})
    ; (Char 'C', "C",  "centre view on reference body", fun s -> {s with focus = Some s.reference})
    ; (Char 'x', "x",  "cycle thrust direction mode",
       fun s -> {s with thrust_mode = match s.thrust_mode with
         | Absolute -> Tangential
         | Tangential -> Radial
         | Radial -> Absolute})
    ; (Left, "Left",  "rotate thrust direction anti-clockwise", rotate_thrust 1.0)
    ; (Right, "Right", "rotate thrust direction clockwise", rotate_thrust (-1.0))
    ; (Up, "Up", "apply a forward thrust kick", apply_kick 1.0)
    ; (Down, "Down", "apply a reverse thrust kick", apply_kick (-1.0))
    ; (Shift_up, "Shift+Up",   "continuous thrust forward on",  fun s -> {s with thrust = Some 1.0})
    ; (Shift_down, "Shift+Down", "continuous thrust reverse on", fun s -> {s with thrust = Some (-1.0)})
    ; (Char '.', ".", "continuous thrust off", fun s -> {s with thrust = None})
    ; (Char 'a', "a",  "increase the impulse size", adjust_thrust 1)
    ; (Char 'z', "z",  "decrease the impulse size", adjust_thrust (-1))
    ; (Char '/', "/",  "reset thrust angle to zero", fun s -> {s with thrust_angle = 0.})
    ; (Char '?', "?", "reset thrust angle to 90 deg", fun s -> {s with thrust_angle = Float.pi /. 2.})
    ; (Char 'u', "u",  "toggle co-rotation of view with thrust", fun s -> {s with co_rotate = not s.co_rotate})
    ; (Char 't', "t",  "toggle motion trails", fun s -> {s with trails = toggle_trails s.trails})
    ; (Char 'm', "m",  "toggle trail mode (abs/rel)", fun s -> {s with relative_trails = not s.relative_trails})
    ; (Char 'L', "L",  "hide Lagrange points", fun s -> {s with lagrange=None})
    ; (Char 'l', "l",  "show Lagrange points",
       fun s -> if s.reference = s.selected then s else { s with lagrange=Some (s.reference, s.selected)})
    ; (Char 'h', "h",  "toggle this help screen", fun s -> {s with show_help = not s.show_help})
    ; (Char 'Q', "Q",  "quit", fun s -> {s with stop=true})
    ]
  in

  let draw_help (width,height) cr =
    (* dim the simulation behind the help *)
    set_rgba cr (0.0,0.0,0.0) 0.4;
    B.rectangle cr 0. 0. ~w:width ~h:height;
    B.fill cr;

    let title = "Key bindings" in
    set_rgb cr (1.0, 1.0, 1.0);
    B.set_font_size cr 26.;
    let te_width = B.text_extents_width cr title in
    B.move_to cr ((width -. te_width) /. 2.) 50.;
    B.show_text cr title;

    (* two columns of (key, description) lines *)
    B.set_font_size cr 13.;
    set_rgb cr (1.0, 1.0, 1.0);
    let line_h = 22. and x0 = 30. and y0 = 110. in
    let y_of_line l = y0 +. line_h *. float_of_int l in
    let n_left = (List.length bindings + 1) / 2 in
    let left, right = Utils.split_at n_left bindings in
    let col_width = (width -. x0 *. 2.) /. 2. in
    let draw_col entries x =
      List.iteri (fun i (_, label, desc, _) ->
        B.move_to cr x (y_of_line i);
        B.show_text cr (label ^ "  " ^ desc)) entries
    in
    draw_col left x0;
    draw_col right (x0 +. col_width);
    (* mouse hints under the key list *)
    B.move_to cr x0 (30. +. y_of_line n_left);
    B.show_text cr "Click a body to select it; shift-click to set the reference body.";
    B.move_to cr x0 (30. +. y_of_line (n_left + 1));
    B.show_text cr "Scroll the wheel or drag with two fingers to zoom the view.";
    B.move_to cr x0 (30. +. y_of_line (n_left + 2));
    B.show_text cr "Status bar W is half width of viewport."
  in

  let draw (width,height) cr st =
    let st = { st with size = width, height } in
    let t0, ((qs, ps) as s0) = st.ds in
    let origin = focus_point qs st.focus in
    let cx, cy = width /. 2., height /. 2. in
    let uvec = thrust_vec st masses qs ps in
    let uphi = view_angle st.co_rotate uvec in
    let draw_trails cr = Option.iter (Trails.iter2 (trails cr) colours) st.trails in
    let lagrange_points = st.lagrange |> Option.map (fun (sun, planet) ->
        (List.nth colours planet,
         Lagrange.points
           ~m_sun:(List.nth masses sun) ~q_sun:(List.nth qs sun)
           ~m_planet:(List.nth masses planet) ~q_planet:(List.nth qs planet)))
    in
    in_zoomed_view cr cx cy st.kx (fun cr pixel ->
      (* render trails pre-zoom view or relative frame according to relative_trails *)
      B.set_line_width cr (0.5 *. pixel);
      if st.relative_trails then draw_trails cr;

      in_relative_frame cr uphi origin (fun cr ->
        if not st.relative_trails then draw_trails cr;

        (* bodies, then reference and selected markers, then thrust direction *)
        List.iter2 (fun colour pt ->
          set_rgb cr colour;
          circle cr pt pixel;
          B.fill cr) colours qs;

        B.set_line_width cr (0.75 *. pixel);
        set_rgb cr (List.nth colours st.reference);
        cross' cr (List.nth qs st.reference) (2.4 *. pixel);
        B.stroke cr;

        let q_sel = List.nth qs st.selected in
        set_rgb cr (List.nth colours st.selected);
        circle cr q_sel (2.0 *. pixel);
        B.stroke cr;
        vector cr q_sel ((pixel *. thrust_len st.thrust_steps) *> uvec);
        B.stroke cr;

        (* Lagrange points if enabled *)
        lagrange_points |> Option.iter (fun (colour, points) ->
          B.set_line_width cr (0.75 *. pixel);
          set_rgb cr colour;
          points |> List.iter (fun (_, p) ->
            cross cr p (2.0 *. pixel);
            B.stroke cr)
        )));

    (* Lagrange point labels, in screen space *)
    lagrange_points |> Option.iter (fun (_, points) ->
      B.set_font_size cr 11.;
      set_rgb cr (0.85, 0.85, 0.85);
      List.iter (fun (label, p) ->
        let a, b = st.kx *> relative_point uphi origin p in
        let sx, sy = cx +. a, cy -. b in
        B.move_to cr sx sy;
        B.show_text cr label) points
    );

    (* Status bar *)
    let draw_status (n_steps, span) =
      let energy = energy_of_state s0 in
      let t_now = now () in
      let spf_actual = 0.98 *. st.spf_actual +. 0.02 *. (t_now -. st.t_last) in
      let fps = 1. /. spf_actual in
      let thrust_deg = int_of_float (Utils.round_float (st.thrust_angle *. (180.0 /. Float.pi))) in
      let thrust_state = match st.thrust with None -> "off" | Some 1.0 -> "fwd" | Some _ -> "rev" in
      let text = Printf.sprintf "W: %.3f, T:%6.2f, H:%8.5g, FPS:%4.0f(%.0f), N: %d SPAN: %7.2f ms, THRUST:%3d deg %s MAG %d %s"
                    (width /. (2. *. st.kx)) t0 energy fps (1.0 /. st.spf_target) n_steps (1000. *. span)
                    thrust_deg (mode_string st.thrust_mode) st.thrust_steps thrust_state
      in
      B.set_source_rgb cr 0.9 0.9 0.9;
      B.move_to cr 8. (height -. 8.);
      B.set_font_size cr 13.;
      B.show_text cr text;
      t_now, spf_actual
    in

    B.select_font_face cr "Menlo"; (* for help and status bar *)
    if st.show_help then begin
      draw_help (width,height) cr;
      let t_now, spf_actual = draw_status (0, 0.0) in
      { st with t_last=t_now; spf_actual }
    end else
      let open Utils in
      let to_frame = if st.relative_trails then relative_point uphi origin else id in
      let trails = Option.map (Trails.add (List.map to_frame qs)) st.trails in
      let thruster sign dt  = add_impulse (sign *. dt) st in
      let maybe_kick = Option.fold ~none:(const id) ~some:thruster st.thrust in
      let n_span, is, ds = intcon.advance st.is maybe_kick st.ds in
      let t_now, spf_actual = draw_status n_span in
      { st with ds; is=is; trails; t_last=t_now; spf_actual}
  in

  (* User control inputs *)
  let handle s code =
    match List.find_opt (fun (key,_,_,_) -> key = code) bindings with
    | Some (_,_,_,hand) -> hand s
    | None -> raise IgnoredKey
  in

  let key_press s key =
    try maybe_reset_trails s (handle s key), true
    with IgnoredKey -> s, true
  in

  let button_press s ~x ~y ~shift =
    let _, (qs, ps) = s.ds in
    let origin = focus_point qs s.focus in
    let uphi = view_angle s.co_rotate (thrust_vec s masses qs ps) in
    let cursor = world_point (s.size </ 2.) s.kx uphi origin (x, y) in
    match pick_body (pick_radius /. s.kx) qs cursor with
    | None -> s, true
    | Some i ->
      let s' = if shift then { s with reference = i } else { s with selected = i } in
      maybe_reset_trails s s', true
  in

  let scroll_press s ~dy =
    if dy = 0.0 then s, true
    else { s with kx = zoom s.kx dy }, true
  in

  { initial = { is=intcon.init spf; spf_target=spf; spf_actual=spf
    ; kx=80.0; t_last=t_start; ds=(0.0, s0); stop=false; focus=None; co_rotate=false
    ; show_help=false; selected=0; reference=0; thrust_angle=0.0; thrust_mode=Tangential
    ; thrust_steps=0; thrust=None; trails = Some empty_trails; relative_trails=false
    ; lagrange=None; size=(0.,0.) }
  ; frame_period = (fun s -> s.spf_target)
  ; should_stop = (fun s -> s.stop)
  ; draw
  ; key_press
  ; button_press
  ; scroll = scroll_press }

end
