open Utils

let two_pi = 8. *. atan 1.0
let report name x = Printf.printf "\n%s = %f\n%!" name x; x

exception IgnoredKey

let next_body n i = (i + 1) mod n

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
                }

type shape = Point of (float * float)
           | Disc of int * (float * float)

let render (_t0,(pos, _)) =
  let render1 (x,y) = Point (x,y) in
  List.map render1 pos

let fill_circle cr ((x,y), r) =
  Cairo.arc cr x y ~r ~a1:0. ~a2:two_pi;
  Cairo.Path.close cr;
  Cairo.fill cr

let display cx cy kx (ox,oy) cr colours shapes =
  let pixel cr = uncurry max (Cairo.device_to_user_distance cr 3.0 3.0) in
  let display1 a_pixel (colour, shape) =
    let (r,g,b) = colour in begin
      Cairo.set_source_rgb cr r g b;
      fill_circle cr (match shape with
        | Point pt    -> (pt, a_pixel);
        | Disc (r,pt) -> (pt, float r))
      end in

  Cairo.save cr;
  Cairo.translate cr cx cy;
  Cairo.scale cr kx (~-.kx);
  Cairo.translate cr (~-.ox) (~-.oy);
  List.iter (display1 (pixel cr)) (List.combine colours shapes);
  Cairo.restore cr


let state_machine (energy_of_state, advance, s0) colours spf t_start =

  let position_of_nth (pos,_) i = List.nth pos i in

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

  let bindings =
    [ ('<',  "slower frame rate (more steps per frame)",
       fun s -> let spf_target, n_steps = adjust 1.25 s.spf_target s.n_steps in {s with spf_target; n_steps})
    ; ('>',  "faster frame rate (fewer steps per frame)",
       fun s -> let spf_target, n_steps = adjust 0.8  s.spf_target s.n_steps in {s with spf_target; n_steps})
    ; ('[',  "coarser integration (larger time step)",
       fun s -> let dt, n_steps = adjust' 0.5 s.dt s.n_steps in {s with dt; n_steps})
    ; (']',  "finer integration (smaller time step)",
       fun s -> let dt, n_steps = adjust' 2.0 s.dt s.n_steps in {s with dt; n_steps})
    ; ('_',  "speed up simulated time",
       fun s -> let q, n_steps = adjust' 1.25 1.25 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; ('+',  "slow down simulated time",
       fun s -> let q, n_steps = adjust' 0.8 0.8 s.n_steps in {s with dt = q *. s.dt; n_steps})
    ; ('r',  "reverse time", fun s -> {s with dt=(report "dt" (~-.(s.dt)))})
    ; ('-',  "zoom out", fun s -> {s with kx=s.kx/.1.25})
    ; ('=',  "zoom in", fun s -> {s with kx=s.kx*.1.25})
    ; ('i',  "reset to initial positions and velocities", fun s -> {s with ds=(0.0,s0)})
    ; ('0',  "centre view on origin", fun s -> {s with focus=None})
    ; ('1',  "centre view on body 1", fun s -> {s with focus=Some 0})
    ; ('2',  "centre view on body 2", fun s -> {s with focus=Some 1})
    ; ('3',  "centre view on body 3", fun s -> {s with focus=Some 2})
    ; ('4',  "centre view on body 4", fun s -> {s with focus=Some 3})
    ; ('n',  "select next body", fun s -> {s with selected = next_body (List.length colours) s.selected})
    ; ('h',  "toggle this help screen", fun s -> {s with show_help = not s.show_help})
    ; ('q',  "quit", fun s -> {s with stop=true})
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
      List.iteri (fun i (key, desc, _) ->
        let y = y0 +. float_of_int i *. line_h in
        Cairo.set_source_rgb cr 1.0 1.0 1.0;
        Cairo.set_font_size cr 16.;
        Cairo.move_to cr x y;
        Cairo.show_text cr (String.make 1 key ^ "   " ^ desc)) entries
    in
    draw_col left x0;
    draw_col right (x0 +. col_width)
  in

  let draw (width,height) cr state =
    let t0,s0 = state.ds in
    let origin = match state.focus with
      | None -> (0.0,0.0)
      | Some i -> position_of_nth s0 i in
    state.ds |> render |> display (width/.2.) (height/.2.) state.kx origin cr colours;

    (* ring highlight around the selected body *)
    let pixel = uncurry max (Cairo.device_to_user_distance cr 3.0 3.0) in
    let bx, by = position_of_nth s0 state.selected in
    let ox, oy = origin in
    let sx = (width /. 2.) +. state.kx *. (bx -. ox) in
    let sy = (height /. 2.) -. state.kx *. (by -. oy) in
    let (r,g,b) = List.nth colours state.selected in
    Cairo.set_source_rgb cr r g b;
    Cairo.set_line_width cr 2.0;
    Cairo.arc cr sx sy ~r:(2.5 *. pixel) ~a1:0. ~a2:two_pi;
    Cairo.stroke cr;

    let energy = energy_of_state s0 in
    let t_now = get_time () in
    let spf_actual = 0.98 *. state.spf_actual +. 0.02 *. (t_now -. state.t_last) in
    let fps = 1. /. spf_actual in
    let text = Printf.sprintf "t:%6.2f, H:%8.5g, fps:%4.0f (%4.0f), n: %d n*dt: %f"
                  t0 energy fps (1.0 /. state.spf_target) state.n_steps
                  (float_of_int state.n_steps *. state.dt) in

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

  let handle s char =
    match List.find_opt (fun (key,_,_) -> key = char) bindings with
    | Some (_,_,hand) -> hand s
    | None -> raise IgnoredKey
  in

  let key_press s ev =
    let code, _ = GdkEvent.Key.(keyval ev, string ev) in
    (* Printf.printf "keypress %d (%s)\n%!" code str; *)
    try handle s (Char.chr code), true
    with IgnoredKey -> s, true
  in
  let n_steps = 32 in
  ( { dt=spf/.(float_of_int n_steps); n_steps; spf_target=spf; spf_actual=spf
    ; kx=80.0; t_last=t_start; ds=(0.0, s0); stop=false; focus=None
    ; show_help=false; selected=0},
    (fun s -> s.spf_target), (fun s -> s.stop), draw,
    [ `KEY_PRESS; `KEY_RELEASE ], [ Gtktools.link (fun cs -> cs#key_press) key_press ])
  (* end of state_machine *)

let stop sref = (!sref).stop
let gtk_system spf colours def = state_machine def colours spf (get_time ()  +. 0.5)
