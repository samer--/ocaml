open Utils

let two_pi = 8. *. atan 1.0
let report name x = Printf.printf "\n%s = %f\n%!" name x; x

exception IgnoredKey

let next_body n i = (i + 1) mod n

let typical_speed masses momenta =
  let speeds =
    List.filter_map (fun (m, (x,y)) ->
      if m > 0.0 then Some (sqrt (x*.x +. y*.y) /. m) else None)
      (List.combine masses momenta)
  in
  let n = List.length speeds in
  if n = 0 then 0.0
  else List.fold_left (+.) 0.0 speeds /. float_of_int n

let kick_momentum mass delta_v angle (x, y) =
  (x +. mass *. delta_v *. cos angle, y +. mass *. delta_v *. sin angle)

type thrust_mode = Absolute | Tangential

let rotate (vx, vy) angle =
  let c = cos angle and s = sin angle in
  (vx *. c -. vy *. s, vx *. s +. vy *. c)

let normalize (x, y) =
  let n = sqrt (x *. x +. y *. y) in
  if n > 0.0 then (x /. n, y /. n) else (0.0, 0.0)

let thrust_direction mode angle vdir =
  let base = match mode with
    | Absolute -> (1.0, 0.0)
    | Tangential ->
      let (x, y) = normalize vdir in
      if x = 0.0 && y = 0.0 then (1.0, 0.0) else (x, y)
  in
  rotate base angle

let wrap_angle a =
  let y = Float.rem a two_pi in
  if y > Float.pi then y -. two_pi
  else if y < -.Float.pi then y +. two_pi
  else y

type 's state = { kx: float (* spatial zoom factor *)
                ; dt: float (* simulated time delta per step *)
                ; n_steps: int
                ; spf_target: float
                ; spf_actual: float
                ; ds: float * 's (* simulated time and coordinates *)
                ; t_last: float (* physical time of last frame *)
                ; stop: bool
                ; focus: int option
                ; show_help: bool
                ; selected: int
                ; thrust_angle: float (* radians *)
                ; thrust_mode: thrust_mode
                }

type shape = Point of (float * float)
           | Disc of int * (float * float)

let circle cr (red,green,blue) ((x,y), r) =
  Cairo.set_source_rgb cr red green blue;
  Cairo.arc cr x y ~r ~a1:0. ~a2:two_pi;
  Cairo.Path.close cr

let in_world_coordinates cx cy kx (ox,oy) cr f =
  Cairo.save cr;
  Cairo.translate cr cx cy;
  Cairo.scale cr kx (~-.kx);
  Cairo.translate cr (~-.ox) (~-.oy);
  f cr (uncurry max (Cairo.device_to_user_distance cr 3.0 3.0));
  Cairo.restore cr


let state_machine (energy_of_state, advance, s0) masses colours spf t_start =

  let position_of_nth (pos,_) i = List.nth pos i in
  let delta_v = 0.1 *. typical_speed masses (snd s0) in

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

  let apply_kick sign s =
    let t, (pos, mom) = s.ds in
    let mass = List.nth masses s.selected in
    let (dx, dy) = thrust_direction s.thrust_mode s.thrust_angle (List.nth mom s.selected) in
    let mom' = List.mapi (fun i (x,y) ->
      if i = s.selected
      then (x +. sign *. mass *. delta_v *. dx, y +. sign *. mass *. delta_v *. dy)
      else (x,y)) mom
    in {s with ds = (t, (pos, mom'))}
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
    ; (Char.code '_', "_",  "speed up simulated time",
       fun s -> let q, n_steps = adjust' 1.25 1.25 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; (Char.code '+', "+",  "slow down simulated time",
       fun s -> let q, n_steps = adjust' 0.8 0.8 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; (Char.code 'r', "r",  "reverse time", fun s -> {s with dt=(report "dt" (~-.(s.dt)))})
    ; (Char.code '-', "-",  "zoom out", fun s -> {s with kx=s.kx/.1.25})
    ; (Char.code '=', "=",  "zoom in", fun s -> {s with kx=s.kx*.1.25})
    ; (Char.code 'i', "i",  "reset to initial positions and velocities", fun s -> {s with ds=(0.0,s0)})
    ; (GdkKeysyms._Tab, "Tab",  "select the next body", fun s -> {s with selected = next_body (List.length colours) s.selected})
    ; (Char.code '0', "0",  "centre view on origin", fun s -> {s with focus=None})
    ; (Char.code 'c', "c",  "centre view on selected body", fun s -> {s with focus = Some s.selected})
    ; (GdkKeysyms._Left, "Left",  "rotate thrust direction anti-clockwise", fun s -> {s with thrust_angle = wrap_angle (s.thrust_angle +. (two_pi /. 64.))})
    ; (GdkKeysyms._Right, "Right", "rotate thrust direction clockwise", fun s -> {s with thrust_angle = wrap_angle (s.thrust_angle -. (two_pi /. 64.))})
    ; (GdkKeysyms._Up, "Up", "apply a forward thrust kick", apply_kick 1.0)
    ; (GdkKeysyms._Down, "Down", "apply a reverse thrust kick", apply_kick (-1.0))
    ; (Char.code 'x', "x",  "cycle thrust direction mode",
       fun s -> {s with thrust_mode = match s.thrust_mode with
         | Absolute -> Tangential
         | Tangential -> Absolute})
    ; (Char.code 'h', "h",  "toggle this help screen", fun s -> {s with show_help = not s.show_help})
    ; (Char.code 'q', "q",  "quit", fun s -> {s with stop=true})
    ]
  in

  let split n l =
    let rec take k acc = function
      | l when k = 0 -> List.rev acc, l
      | x::xs -> take (k-1) (x::acc) xs
      | [] -> List.rev acc, []
    in take n [] l
  in

  let draw_help (width,height) cr =
    (* dim the simulation behind the help *)
    Cairo.set_source_rgba cr 0.0 0.0 0.0 0.5;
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
    let left, right = split n_left bindings in
    let line_h = 26. and x0 = 60. and y0 = 110. in
    let col_width = (width -. x0 *. 2.) /. 2. in
    let draw_col entries x =
      List.iteri (fun i (_, label, desc, _) ->
        let y = y0 +. float_of_int i *. line_h in
        Cairo.set_source_rgb cr 1.0 1.0 1.0;
        Cairo.set_font_size cr 16.;
        Cairo.move_to cr x y;
        Cairo.show_text cr (label ^ "   " ^ desc)) entries
    in
    draw_col left x0;
    draw_col right (x0 +. col_width)
  in

  let draw (width,height) cr state =
    let t0,s0 = state.ds in
    let origin = match state.focus with
      | None -> (0.0,0.0)
      | Some i -> position_of_nth s0 i
    in
    in_world_coordinates (width/.2.) (height/.2.) state.kx origin cr
      (fun cr pixel ->
        let (_, (pos, _)) = state.ds in
        pos |> List.map (fun (x,y) -> Point (x,y))
        |> List.combine colours
        |> List.iter (fun (colour, shape) ->
          circle cr colour (match shape with
            | Point pt    -> (pt, pixel)
            | Disc (r,pt) -> (pt, float r));
          Cairo.fill cr);
        (* ring highlight around the selected body *)
        let sx, sy = position_of_nth s0 state.selected in
        circle cr (List.nth colours state.selected) ((sx, sy), 2.0 *. pixel);
        Cairo.set_line_width cr (0.75 *. pixel);
        Cairo.stroke cr;
        (* thrust direction line from the selected body *)
        let (dx, dy) =
          thrust_direction state.thrust_mode state.thrust_angle
            (List.nth (snd s0) state.selected)
        and len = 5.0 *. pixel in
        Cairo.move_to cr sx sy;
        Cairo.line_to cr (sx +. len *. dx) (sy +. len *. dy);
        Cairo.stroke cr);

    let energy = energy_of_state s0 in
    let t_now = get_time () in
    let spf_actual = 0.98 *. state.spf_actual +. 0.02 *. (t_now -. state.t_last) in
    let fps = 1. /. spf_actual in
    let thrust_deg = int_of_float (Float.round (state.thrust_angle *. (180.0 /. Float.pi))) in
    let text = Printf.sprintf "t:%6.2f, H:%8.5g, fps:%4.0f (%4.0f), n: %d n*dt: %f, thrust:%3d deg"
                  t0 energy fps (1.0 /. state.spf_target) state.n_steps
                  (float_of_int state.n_steps *. state.dt) thrust_deg in

    Cairo.set_source_rgb cr 0.9 0.5 0.05;
    Cairo.move_to cr 8. (height -. 8.);
    Cairo.set_font_size cr 18.;
    Cairo.show_text cr text;
    if state.show_help then begin
      draw_help (width,height) cr;
      { state with t_last=t_now; spf_actual }
    end else
      { state with ds=iterate state.n_steps (advance state.dt) state.ds;
                   t_last=t_now; spf_actual} in

  let handle s code =
    match List.find_opt (fun (key,_,_,_) -> key = code) bindings with
    | Some (_,_,_,hand) -> hand s
    | None -> raise IgnoredKey
  in

  let key_press s ev =
    let code, _ = GdkEvent.Key.(keyval ev, string ev) in
    (* Printf.printf "keypress %d (%s)\n%!" code str; *)
    try handle s code, true
    with IgnoredKey -> s, true
  in
  let n_steps = 32 in
  ( { dt=spf/.(float_of_int n_steps); n_steps; spf_target=spf; spf_actual=spf
    ; kx=80.0; t_last=t_start; ds=(0.0, s0); stop=false; focus=None
    ; show_help=false; selected=0; thrust_angle=0.0; thrust_mode=Absolute},
    (fun s -> s.spf_target), (fun s -> s.stop), draw,
    [ `KEY_PRESS; `KEY_RELEASE ], [ Gtktools.link (fun cs -> cs#key_press) key_press ])
  (* end of state_machine *)

let stop sref = (!sref).stop
let gtk_system spf colours masses def = state_machine def masses colours spf (get_time ()  +. 0.5)
