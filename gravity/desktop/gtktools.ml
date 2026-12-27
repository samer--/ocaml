open Gravlib
open Nbodysim

type 's painter = (float * float) -> Cairo.context -> 's -> 's

type 's ui = {quit       : (unit -> unit)
             ;prepaint   : (unit -> unit)
             ;paint      : (unit -> unit)
             ;should_stop: (unit -> bool)
             ;frame_period: (unit -> float)
             }

let key_of_gdk ev =
  let code, st = GdkEvent.Key.(keyval ev, state ev) in
  let shifted = List.mem `SHIFT st in
  match code with
  | c when c = GdkKeysyms._Left  -> Some (if shifted then Shift_left  else Left)
  | c when c = GdkKeysyms._Right -> Some (if shifted then Shift_right else Right)
  | c when c = GdkKeysyms._Up    -> Some (if shifted then Shift_up    else Up)
  | c when c = GdkKeysyms._Down  -> Some (if shifted then Shift_down  else Down)
  | c when c >= 32 && c <= 126 -> Some (Char (Char.chr c))
  | _ -> None

let with_system setup action (app : (_, _, Cairo.context) Nbodysim.app) =
  let _ = GtkMain.Main.init () in
  let w = GWindow.window ~title:"Gravity" ~width:800 ~height:600
                         ~resizable:true ~focus_on_map:true () in
  let area = GMisc.drawing_area ~packing:w#add () in
  let quit _ = print_endline "Quitting"; GtkMain.Main.quit () in
  let sref = ref app.initial in

  area#misc#set_can_focus true;
  area#misc#set_app_paintable true;

  ignore (w#connect#destroy ~callback:quit);
  ignore (area#event#add [ `KEY_PRESS; `BUTTON_PRESS; `SCROLL ]);

  ignore (area#event#connect#key_press ~callback:(fun ev ->
    match key_of_gdk ev with
    | None -> true
    | Some key ->
      let state, continue = app.key_press !sref key in
      sref := state; continue));

  ignore (area#event#connect#button_press ~callback:(fun ev ->
    let state, continue =
      if GdkEvent.Button.button ev = 1 then
        let shifted = GdkEvent.Button.state ev land 1 <> 0 in
        app.button_press !sref
          ~x:(GdkEvent.Button.x ev) ~y:(GdkEvent.Button.y ev) ~shift:shifted
      else (!sref, true)
    in
    sref := state; continue));

  ignore (area#event#connect#scroll ~callback:(fun ev ->
    let dy = match GdkEvent.Scroll.direction ev with
      | `SMOOTH -> GdkEvent.Scroll.delta_y ev
      | `UP -> -1.0
      | `DOWN -> 1.0
      | `LEFT | `RIGHT -> 0.0
    in
    let state, continue = app.scroll !sref ~dy in
    sref := state; continue));

  let prepaint, paint = setup (fun _ -> ()) app.draw area w sref in

  w#present ();
  area#misc#grab_focus ();
  Fun.protect
    ~finally:(fun () -> w#destroy ())
    (fun () -> action { quit=GMain.quit; prepaint; paint
                      ; frame_period = (fun () -> app.frame_period !sref)
                      ; should_stop  = (fun () -> app.should_stop !sref)})


let setup_double_buffer _connect draw_cr area _ sref =
  let on_draw (ctx : Cairo.context) =
    let w = float area#misc#allocated_width in
    let h = float area#misc#allocated_height in
    Cairo.set_source_rgb ctx 0. 0. 0.;
    Cairo.paint ctx;
    sref := draw_cr (w, h) ctx !sref;
    true
  in
  ignore (area#misc#connect#draw ~callback:on_draw);
  ((fun () -> ()), (fun () -> area#misc#queue_draw ()))


let setup_pixmap_backing _connect draw_cr area _w sref =
  let backing = ref (Cairo.Image.create Cairo.Image.ARGB32 ~w:400 ~h:400) in

  let configure _window ev =
    let width = GdkEvent.Configure.width ev in
    let height = GdkEvent.Configure.height ev in
    if width > 0 && height > 0 then
      backing := Cairo.Image.create Cairo.Image.ARGB32 ~w:width ~h:height;
    true
  in
  let on_draw (ctx : Cairo.context) =
    Cairo.set_source_surface ctx !backing ~x:0. ~y:0.;
    Cairo.paint ctx;
    true
  in
  let paint_backing () =
    let cr = Cairo.create !backing in
    let w = float area#misc#allocated_width in
    let h = float area#misc#allocated_height in
    Cairo.set_source_rgb cr 0.0 0.0 0.0;
    Cairo.paint cr;
    sref := draw_cr (w, h) cr !sref
  in
  area#misc#set_double_buffered false;
  ignore (area#event#connect#configure ~callback:(configure ()));
  ignore (area#misc#connect#draw ~callback:on_draw);
  (paint_backing, fun () -> area#misc#queue_draw ())


(* Timeout driven render loop: render and queue a draw at a short interval
   determined by the frame period returned by the `ui`. Timing will drift.*)
let animate_with_timeouts (ui: 's ui) =
  let animate () =
    if ui.should_stop () then (ui.quit (); false)
    else (ui.prepaint (); ui.paint (); true)
  in
  let ms = int_of_float (1000.0 *. ui.frame_period ()) in
  ignore (Glib.Timeout.add ~ms ~callback:animate);
  GMain.main ()

(* Synchronous sleep-based timing loop. Will not drift.
   Painting is still queued asynchronously however. *)
let animate_with_loop (ui: 's ui) =
  let rec check_pending t =
    if not (Glib.Main.pending ()) then update t
    else if Glib.Main.iteration false && not (ui.should_stop ()) then check_pending t
    else ()
  and update t =
    ui.prepaint (); Desktop.sleep_until t; ui.paint ();
    check_pending (t +. ui.frame_period ())
  in update (Desktop.now ())
