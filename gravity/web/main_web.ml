open Gravlib

let now () = Js.Date.now () /. 1000.0

let dump_name () =
  let d = Js.Date.make () in
  Printf.sprintf "dump%04d-%02d-%02dT%02d:%02d:%02d.sexp"
    (int_of_float (Js.Date.getFullYear d))
    (int_of_float (Js.Date.getMonth d) + 1)
    (int_of_float (Js.Date.getDate d))
    (int_of_float (Js.Date.getHours d))
    (int_of_float (Js.Date.getMinutes d))
    (int_of_float (Js.Date.getSeconds d))

let save_dump name contents =
  let blob = Web_ffi.make_blob [| contents |] in
  let url = Web_ffi.create_object_url blob in
  let a = Web_ffi.create_element Web_ffi.document "a" in
  Web_ffi.set_href a url;
  Web_ffi.set_download a name;
  let body = Web_ffi.body Web_ffi.document in
  Web_ffi.append_child body a;
  Web_ffi.click a;
  Web_ffi.remove_child body a;
  Web_ffi.revoke_object_url url

let key_of_event ev =
  let k = Web_ffi.key ev in
  let shift = Web_ffi.key_shift ev in
  match k with
  | "ArrowLeft" -> Some (if shift then Nbodysim.Shift_left else Nbodysim.Left)
  | "ArrowRight" -> Some (if shift then Nbodysim.Shift_right else Nbodysim.Right)
  | "ArrowUp" -> Some (if shift then Nbodysim.Shift_up else Nbodysim.Up)
  | "ArrowDown" -> Some (if shift then Nbodysim.Shift_down else Nbodysim.Down)
  | _ when String.length k = 1 -> Some (Nbodysim.Char k.[0])
  | _ -> None

let parse_query search =
  let s =
    if String.length search > 0 && search.[0] = '?' then
      String.sub search 1 (String.length search - 1)
    else search
  in
  let decode s =
    try Web_ffi.decode_uri_component s with _ -> s
  in
  if s = "" then []
  else
    String.split_on_char '&' s
    |> List.filter_map (fun pair ->
        if pair = "" then None
        else
          match String.index_opt pair '=' with
          | None -> Some (decode pair, "")
          | Some i ->
            let k = String.sub pair 0 i in
            let v = String.sub pair (i + 1) (String.length pair - i - 1) in
            Some (decode k, decode v))

let basename_of_url url =
  let no_query =
    match String.index_opt url '?' with
    | Some i -> String.sub url 0 i
    | None -> url
  in
  match String.rindex_opt no_query '/' with
  | Some i -> String.sub no_query (i + 1) (String.length no_query - i - 1)
  | None -> no_query

let system_from_contents url contents =
  let (name, desc), bodies = Systems.parse contents in
  let name = if name = "" then basename_of_url url else name in
  (bodies, (name, desc))

let run_web (app : (_, _, Canvas_backend.ctx) Nbodysim.app) =
  let canvas = Web_ffi.get_element_by_id Web_ffi.document "canvas" in
  let ctx = Canvas_backend.create canvas in
  let sref = ref app.initial in
  let cur_w = ref 0.0 and cur_h = ref 0.0 and cur_dpr = ref 0.0 in
  let sync_canvas () =
    let w = max 1.0 (Web_ffi.inner_width Web_ffi.window) in
    let h = max 1.0 (Web_ffi.inner_height Web_ffi.window) in
    let dpr = max 1.0 (Web_ffi.device_pixel_ratio Web_ffi.window) in
    if w <> !cur_w || h <> !cur_h || dpr <> !cur_dpr then begin
      cur_w := w; cur_h := h; cur_dpr := dpr;
      Canvas_backend.resize ctx canvas ~width:w ~height:h ~dpr
    end;
    (w, h)
  in
  let paint () =
    let w, h = sync_canvas () in
    Canvas_backend.begin_frame ctx ~width:w ~height:h;
    sref := app.draw (w, h) ctx !sref
  in

  ignore (Web_ffi.add_key_listener Web_ffi.window "keydown" (fun ev ->
    if Web_ffi.key_ctrl ev || Web_ffi.key_meta ev || Web_ffi.key_alt ev then ()
    else
      match key_of_event ev with
      | None -> ()
      | Some key ->
        Web_ffi.key_prevent_default ev;
        let state, _ = app.key_press !sref key in
        sref := state));

  ignore (Web_ffi.add_mouse_listener canvas "mousedown" (fun ev ->
    if Web_ffi.mouse_button ev = 0 then begin
      let rect = Web_ffi.get_bounding_client_rect canvas in
      let x = Web_ffi.mouse_client_x ev -. Web_ffi.rect_left rect in
      let y = Web_ffi.mouse_client_y ev -. Web_ffi.rect_top rect in
      Web_ffi.mouse_prevent_default ev;
      let state, _ =
        app.button_press !sref ~x ~y ~shift:(Web_ffi.mouse_shift ev)
      in
      sref := state
    end));

  ignore (Web_ffi.add_wheel_listener canvas "wheel" (fun ev ->
    Web_ffi.wheel_prevent_default ev;
    let raw = Web_ffi.wheel_delta_y ev in
    let mode = Web_ffi.wheel_delta_mode ev in
    let dy =
      match mode with
      | 0 -> -. raw /. 50.0
      | 1 -> -. raw
      | _ -> -. raw *. 10.0
    in
    let state, _ = app.scroll !sref ~dy in
    sref := state));

  ignore (Web_ffi.add_resize_listener Web_ffi.window "resize" (fun _ ->
    ignore (sync_canvas ())));

  Web_ffi.focus canvas;

  ignore (paint ());
  let next_draw = ref (now () +. app.frame_period !sref) in
  let rec tick _ =
    if app.should_stop !sref then ()
    else begin
      let t = now () in
      if t >= !next_draw -. 0.002 then begin
        paint ();
        let period = app.frame_period !sref in
        let next = !next_draw +. period in
        next_draw := if next < t -. 0.002 then t +. period else next
      end;
      ignore (Web_ffi.request_animation_frame Web_ffi.window tick)
    end
  in
  ignore (Web_ffi.request_animation_frame Web_ffi.window tick)

let run_app bodies (system_name, system_desc) integrator_name fps softness =
  let (module Integrator) =
    fst (Option.get (Scenarios.find_integrator integrator_name))
  in
  let module GravSim = Gravity.Sim2D (Integrator) in
  let colours, bodies = Utils.unzip bodies in
  let masses = List.map (fun (m, _, _) -> m) bodies in
  let grav = GravSim.system softness bodies in
  let module App = Nbodysim.Make (Canvas_backend) in
  let app = App.app grav (system_name, system_desc) masses colours
      (1.0 /. fps) (now () +. 0.5)
      ~now ~dump_name ~save_dump
  in
  run_web app

let fail msg = Web_ffi.alert Web_ffi.window msg

let describe_exn exn =
  match Js.Exn.asJsExn exn with
  | Some e ->
    (match Js.Exn.stack e with
     | Some stack -> stack
     | None -> Printexc.to_string exn)
  | None -> Printexc.to_string exn

let fetch_system url on_ok on_err =
  let open Js.Promise in
  let p =
    Web_ffi.fetch url
    |> then_ (fun resp ->
        if Web_ffi.response_ok resp then
          Web_ffi.response_text resp
          |> then_ (fun text -> on_ok text; resolve ())
        else begin
          on_err (Printf.sprintf "Failed to load %s (HTTP %d)"
                   url (Web_ffi.response_status resp));
          resolve ()
        end)
    |> catch (fun _ ->
        on_err (Printf.sprintf "Failed to load %s" url);
        resolve ())
  in
  ignore p

let () =
  let query = parse_query (Web_ffi.search (Web_ffi.location Web_ffi.window)) in
  let qget k = List.assoc_opt k query in
  let fps =
    match qget "fps" with
    | Some s -> (try float_of_string s with _ -> 60.0)
    | None -> 60.0
  in
  let softness =
    match qget "softness" with
    | Some s -> (try float_of_string s with _ -> 0.001)
    | None -> 0.001
  in
  let integrator_name =
    match qget "integrator" with
    | Some name when Scenarios.find_integrator name <> None -> name
    | _ -> Scenarios.default_integrator
  in
  let start bodies name_desc =
    try run_app bodies name_desc integrator_name fps softness
    with exn -> fail ("Failed to start simulation: " ^ describe_exn exn)
  in
  match qget "system-file" with
  | Some url when url <> "" ->
    fetch_system url
      (fun text ->
        try
          let bodies, name_desc = system_from_contents url text in
          start bodies name_desc
        with
        | Systems.Parse_error m -> fail (url ^ ": " ^ m)
        | exn -> fail (url ^ ": " ^ describe_exn exn))
      fail
  | _ ->
    let (name, desc), bodies =
      match qget "system" with
      | Some name ->
        (match Scenarios.find_system name with
         | Some sys -> sys
         | None -> fail ("Unknown system: " ^ name); Scenarios.default_system)
      | None -> Scenarios.default_system
    in
    start bodies (name, desc)
