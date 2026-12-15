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
      assert (close_pt (wp (400.0, 300.0) 2.5 phi o (dp 400.0 300.0 2.5 phi o p)) p))
    [ (1.5, -2.0); (3.0, 1.0); (-4.0, 5.0) ];
  (* the view origin maps to the screen centre *)
  assert (close_pt (dp 400.0 300.0 2.0 0.0 o o) (400.0, 300.0));
  (* view geometry: the focused point and co-rotation angle *)
  let fp = Nbodysim.focus_point and va = Nbodysim.view_angle in
  assert (fp [(1.0, 0.0)] None = (0.0, 0.0));
  assert (fp [(1.0, 0.0); (2.0, 3.0)] (Some 1) = (2.0, 3.0));
  assert (va false (1.0, 0.0) = 0.0);
  assert (close (va true (1.0, 0.0)) (Float.pi /. 2.0));
  assert (close (va true (0.0, 1.0)) 0.0);
  (* pick_body: nearest body within a world-space radius of a cursor *)
  let pb = Nbodysim.pick_body in
  let qs = [ (0.0, 0.0); (10.0, 0.0); (0.0, 10.0) ] in
  assert (pb 7.5 qs (0.0, 0.0) = Some 0);
  (* just outside the radius of the nearest body *)
  assert (pb 7.5 qs (0.0, 7.6) = Some 2);
  (* clearly outside every body, and a zero radius needs an exact hit *)
  assert (pb 7.5 qs (100.0, 100.0) = None);
  assert (pb 0.0 qs (10.0, 0.0) = Some 1);
  assert (pb 0.0 qs (10.0, 5.0) = None);
  (* the rotated view: cursor converted through world_point and the
     radius scaled into world units, as the button handler does *)
  let qr = [ (1.0, 0.0); (0.0, 1.0) ] in
  assert (pb 7.5 qr (wp (400.0, 300.0) 2.0 (Float.pi /. 2.0) (0.0, 0.0) (400.0, 298.0)) = Some 0);
  assert (pb 7.5 qr (wp (400.0, 300.0) 2.0 (Float.pi /. 2.0) (0.0, 0.0) (398.0, 300.0)) = Some 1);
  (* scroll zoom: the identity delta, inverting the delta, and the clamps *)
  let zoom = Nbodysim.zoom in
  assert (zoom 80.0 0.0 = 80.0);
  assert (close (zoom (zoom 80.0 0.3) (-0.3)) 80.0);
  assert (zoom 100.0 (-200.0) = Nbodysim.min_kx);
  assert (zoom 100000.0 100.0 = Nbodysim.max_kx)
