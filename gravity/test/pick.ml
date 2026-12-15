(* The mouse picking helpers: the view mapping between world and device
   points is round-trip invertible, and pick_body finds the nearest body
   within the pick radius, respecting the view rotation. *)

open Gravlib

let close a b = abs_float (a -. b) < 1e-9
let close_pt p q = close (fst p) (fst q) && close (snd p) (snd q)

(* The on-screen device point of world point p under the view mapping used
   by in_zoomed_view and in_relative_frame (centre cx, cy; zoom kx with
   the y axis reflected; rotation phi about the origin o), and its inverse. *)
let device_point cx cy kx phi o p =
  let x, y = Nbodysim.relative_point phi o p in
  (cx +. kx *. x, cy -. kx *. y)

let () =
  let dp = device_point and wp = Nbodysim.world_point in
  let phi, o = 0.7, (1.5, -2.0) in
  (* device_point and world_point are exact inverses under the same view *)
  List.iter
    (fun p ->
      assert (close_pt (wp 400.0 300.0 2.5 phi o (dp 400.0 300.0 2.5 phi o p)) p))
    [ (1.5, -2.0); (3.0, 1.0); (-4.0, 5.0) ];
  (* the view origin maps to the screen centre *)
  assert (close_pt (dp 400.0 300.0 2.0 0.0 o o) (400.0, 300.0));
  (* pick_body: nearest body within the radius *)
  let pb = Nbodysim.pick_body in
  let qs = [ (0.0, 0.0); (10.0, 0.0); (0.0, 10.0) ] in
  assert (pb 400.0 300.0 2.0 0.0 (0.0, 0.0) qs (400.0, 300.0) = Some 0);
  (* a click clearly outside the radius of every body selects nothing *)
  assert (pb 400.0 300.0 2.0 0.0 (0.0, 0.0) qs (400.0, 360.0) = None);
  (* view geometry: the focused point and co-rotation angle *)
  let fp = Nbodysim.focus_point and va = Nbodysim.view_angle in
  assert (fp None [(1.0, 0.0)] = (0.0, 0.0));
  assert (fp (Some 1) [(1.0, 0.0); (2.0, 3.0)] = (2.0, 3.0));
  assert (va false (1.0, 0.0) = 0.0);
  assert (close (va true (1.0, 0.0)) (Float.pi /. 2.0));
  assert (close (va true (0.0, 1.0)) 0.0);
  (* rotation is respected: with phi = pi/2 the body (1,0) sits at
     device (400, 298) *)
  let qr = [ (1.0, 0.0); (0.0, 1.0) ] in
  assert (pb 400.0 300.0 2.0 (Float.pi /. 2.0) (0.0, 0.0) qr (400.0, 298.0) = Some 0);
  assert (pb 400.0 300.0 2.0 (Float.pi /. 2.0) (0.0, 0.0) qr (398.0, 300.0) = Some 1)
