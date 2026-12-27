type ctx = {
  js : Web_ffi.ctx;
  mutable a : float; mutable b : float; mutable c : float;
  mutable d : float; mutable e : float; mutable f : float;
  mutable matrix_stack : (float * float * float * float * float * float) list;
  mutable font_family : string;
  mutable font_size : float;
  mutable dpr : float;
  mutable cur_x : float;
  mutable cur_y : float;
}

let create canvas =
  let js = Web_ffi.get_context canvas "2d" in
  { js; a = 1.; b = 0.; c = 0.; d = 1.; e = 0.; f = 0.; matrix_stack = [];
    font_family = "sans-serif"; font_size = 10.; dpr = 1.;
    cur_x = 0.; cur_y = 0. }

let set_font ctx =
  let family =
    if ctx.font_family = "Menlo" then "Menlo, monospace"
    else ctx.font_family
  in
  Web_ffi.set_font ctx.js (Printf.sprintf "%.4gpx %s" ctx.font_size family)

let reset_matrix ctx =
  ctx.a <- 1.; ctx.b <- 0.; ctx.c <- 0.; ctx.d <- 1.; ctx.e <- 0.; ctx.f <- 0.;
  ctx.matrix_stack <- []

let resize ctx canvas ~width ~height ~dpr =
  let w = max 1 (int_of_float (width *. dpr +. 0.5)) in
  let h = max 1 (int_of_float (height *. dpr +. 0.5)) in
  Web_ffi.set_canvas_width canvas w;
  Web_ffi.set_canvas_height canvas h;
  ctx.dpr <- dpr;
  reset_matrix ctx;
  Web_ffi.set_transform ctx.js dpr 0. 0. dpr 0. 0.;
  set_font ctx

let begin_frame ctx ~width ~height =
  reset_matrix ctx;
  Web_ffi.set_transform ctx.js ctx.dpr 0. 0. ctx.dpr 0. 0.;
  set_font ctx;
  Web_ffi.set_fill_style ctx.js "rgb(0, 0, 0)";
  Web_ffi.fill_rect ctx.js 0. 0. width height

let set_source_rgb ctx r g b =
  let color = Printf.sprintf "rgb(%d, %d, %d)"
    (int_of_float (r *. 255. +. 0.5))
    (int_of_float (g *. 255. +. 0.5))
    (int_of_float (b *. 255. +. 0.5))
  in
  Web_ffi.set_fill_style ctx.js color;
  Web_ffi.set_stroke_style ctx.js color

let set_source_rgba ctx r g b a =
  let color = Printf.sprintf "rgba(%d, %d, %d, %.4f)"
    (int_of_float (r *. 255. +. 0.5))
    (int_of_float (g *. 255. +. 0.5))
    (int_of_float (b *. 255. +. 0.5))
    a
  in
  Web_ffi.set_fill_style ctx.js color;
  Web_ffi.set_stroke_style ctx.js color

let arc ctx x y ~r ~a1 ~a2 =
  Web_ffi.arc ctx.js x y r a1 a2;
  ctx.cur_x <- x;
  ctx.cur_y <- y

let close_path ctx = Web_ffi.close_path ctx.js

let move_to ctx x y =
  Web_ffi.move_to ctx.js x y;
  ctx.cur_x <- x;
  ctx.cur_y <- y

let line_to ctx x y =
  Web_ffi.line_to ctx.js x y;
  ctx.cur_x <- x;
  ctx.cur_y <- y

let rectangle ctx x y ~w ~h =
  Web_ffi.rect ctx.js x y w h

let fill ctx =
  Web_ffi.fill ctx.js;
  Web_ffi.begin_path ctx.js

let stroke ctx =
  Web_ffi.stroke ctx.js;
  Web_ffi.begin_path ctx.js

let save ctx =
  Web_ffi.save ctx.js;
  ctx.matrix_stack <- (ctx.a, ctx.b, ctx.c, ctx.d, ctx.e, ctx.f) :: ctx.matrix_stack

let restore ctx =
  Web_ffi.restore ctx.js;
  match ctx.matrix_stack with
  | (a, b, c, d, e, f) :: rest ->
    ctx.a <- a; ctx.b <- b; ctx.c <- c; ctx.d <- d; ctx.e <- e; ctx.f <- f;
    ctx.matrix_stack <- rest
  | [] -> reset_matrix ctx

let translate ctx tx ty =
  Web_ffi.translate ctx.js tx ty;
  ctx.e <- ctx.e +. ctx.a *. tx +. ctx.c *. ty;
  ctx.f <- ctx.f +. ctx.b *. tx +. ctx.d *. ty

let scale ctx sx sy =
  Web_ffi.scale ctx.js sx sy;
  ctx.a <- ctx.a *. sx;
  ctx.b <- ctx.b *. sx;
  ctx.c <- ctx.c *. sy;
  ctx.d <- ctx.d *. sy

let rotate ctx angle =
  Web_ffi.rotate ctx.js angle;
  let cos_a = cos angle and sin_a = sin angle in
  let a = ctx.a and b = ctx.b and c = ctx.c and d = ctx.d in
  ctx.a <- a *. cos_a +. c *. sin_a;
  ctx.b <- b *. cos_a +. d *. sin_a;
  ctx.c <- -. a *. sin_a +. c *. cos_a;
  ctx.d <- -. b *. sin_a +. d *. cos_a

let set_line_width ctx width = Web_ffi.set_line_width ctx.js width

let set_font_size ctx size =
  ctx.font_size <- size;
  set_font ctx

let select_font_face ctx family =
  ctx.font_family <- family;
  set_font ctx

let text_extents_width ctx text =
  Web_ffi.text_metrics_width (Web_ffi.measure_text ctx.js text)

let show_text ctx text =
  Web_ffi.fill_text ctx.js text ctx.cur_x ctx.cur_y;
  ctx.cur_x <- ctx.cur_x +. text_extents_width ctx text

let device_to_user_distance ctx dx dy =
  let det = ctx.a *. ctx.d -. ctx.b *. ctx.c in
  if abs_float det < 1e-12 then (dx, dy)
  else
    ((ctx.d *. dx -. ctx.c *. dy) /. det,
     (-.ctx.b *. dx +. ctx.a *. dy) /. det)
