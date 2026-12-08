(* Unit tests for the kick thrust helpers in Nbodysim. *)

let ts = Gravlib.Nbodysim.typical_speed
let km = Gravlib.Nbodysim.kick_momentum

let close a b = abs_float (a -. b) < 1e-9

let () =
  (* typical_speed: mean of |p| / m over the bodies *)
  assert (close (ts [1.0; 1.0] [(2.0, 0.0); (0.0, 2.0)]) 2.0);
  assert (close (ts [2.0; 1.0] [(2.0, 0.0); (0.0, 0.0)]) 0.5);
  assert (ts [1.0; 1.0] [(0.0, 0.0); (0.0, 0.0)] = 0.0);
  (* bodies with non-positive mass are ignored *)
  assert (close (ts [0.0; 2.0] [(100.0, 0.0); (2.0, 0.0)]) 1.0);
  (* kick_momentum: adds mass * delta_v along the direction of angle *)
  let x, y = km 2.0 0.5 0.0 (1.0, 1.0) in
  assert (close x 2.0 && close y 1.0);
  let x, y = km 2.0 0.5 (Float.pi /. 2.0) (0.0, 0.0) in
  assert (close x 0.0 && close y 1.0);
  let x, y = km 1.0 2.0 Float.pi (0.0, 0.0) in
  assert (close x (-2.0) && close y 0.0)