(* Unit tests for the kick thrust helpers in Nbodysim. *)

let ts = Gravlib.Nbodysim.typical_speed
let close a b = abs_float (a -. b) < 1e-9

let () =
  (* typical_speed: mean of |p| / m over the bodies *)
  assert (close (ts [1.0; 1.0] [(2.0, 0.0); (0.0, 2.0)]) 2.0);
  assert (close (ts [2.0; 1.0] [(2.0, 0.0); (0.0, 0.0)]) 0.5);
  assert (ts [1.0; 1.0] [(0.0, 0.0); (0.0, 0.0)] = 0.0);
  (* bodies with non-positive mass are ignored *)
  assert (close (ts [0.0; 2.0] [(100.0, 0.0); (2.0, 0.0)]) 1.0);
  (* kick_momentum: adds mass * delta_v along the direction of angle *)
  (* rotate: a quarter turn maps +x to +y and +y to -x *)
  let x, y = Gravlib.Nbodysim.rotate (Float.pi /. 2.0) (1.0, 0.0) in
  assert (close x 0.0 && close y 1.0);
  let x, y = Gravlib.Nbodysim.rotate (Float.pi /. 2.0) (0.0, 1.0) in
  assert (close x (-1.0) && close y 0.0);
  (* normalize: unit vector, null vector stays null *)
  let x, y = Gravlib.Nbodysim.normalize (3.0, 4.0) in
  assert (close x 0.6 && close y 0.8);
  let x, y = Gravlib.Nbodysim.normalize (0.0, 0.0) in
  assert (x = 0.0 && y = 0.0);
  (* thrust_direction *)
  let td = Gravlib.Nbodysim.thrust_vec in
  (* absolute: ignores the velocity, uses only the angle *)
  let x, y = td Gravlib.Nbodysim.Absolute 0.0 (0.0, 1.0) in
  assert (close x 1.0 && close y 0.0);
  let x, y = td Gravlib.Nbodysim.Absolute (Float.pi /. 2.0) (1.0, 0.0) in
  assert (close x 0.0 && close y 1.0);
  (* tangential: angle zero follows the velocity direction *)
  let x, y = td Gravlib.Nbodysim.Tangential 0.0 (0.0, 1.0) in
  assert (close x 0.0 && close y 1.0);
  let x, y = td Gravlib.Nbodysim.Tangential (Float.pi /. 2.0) (1.0, 0.0) in
  assert (close x 0.0 && close y 1.0);
  (* tangential with zero velocity falls back to the absolute direction *)
  let x, y = td Gravlib.Nbodysim.Tangential 0.0 (0.0, 0.0) in
  assert (close x 1.0 && close y 0.0);
  (* wrap_angle: keeps the angle in the canonical -pi to +pi range *)
  let wrap = Gravlib.Nbodysim.wrap_angle in
  let two_pi = 2.0 *. Float.pi in
  assert (close (wrap 0.0) 0.0);
  assert (close (wrap Float.pi) Float.pi);
  assert (close (wrap (-.Float.pi)) (-.Float.pi));
  assert (close (wrap (1.5 *. Float.pi)) (-0.5 *. Float.pi));
  assert (close (wrap (-1.5 *. Float.pi)) (0.5 *. Float.pi));
  assert (close (wrap (two_pi +. 0.25)) 0.25);
  assert (close (wrap (-.two_pi -. 0.25)) (-0.25));
  (* impulse_multiplier: factor raised to the integer step count *)
  let im = Gravlib.Nbodysim.impulse_multiplier in
  assert (close (im 1.25 0) 1.0);
  assert (close (im 1.25 1) 1.25);
  assert (close (im 1.25 2) 1.5625);
  assert (close (im 1.25 (-1)) 0.8);
  (* impulse_len: linear in steps with a floor *)
  let il = Gravlib.Nbodysim.impulse_len in
  assert (close (il 5.0 0) 5.0);
  assert (close (il 5.0 1) 10.0);
  assert (close (il 5.0 (-2)) 1.25);
  assert (close (il 5.0 (-3)) 1.25)
