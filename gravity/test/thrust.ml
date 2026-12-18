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
  let _, (x, y) = Gravlib.Nbodysim.normalize (3.0, 4.0) in
  assert (close x 0.6 && close y 0.8);
  let _, (x, y) = Gravlib.Nbodysim.normalize (0.0, 0.0) in
  assert (x = 0.0 && y = 0.0);
  (* rel_velocity: velocity of sel minus velocity of ref *)
  let rv = Gravlib.Nbodysim.rel_velocity in
  let x, y = rv [1.0; 2.0] [(1.0, 0.0); (4.0, 0.0)] 0 1 in
  assert (close x (-1.0) && close y 0.0);
  let x, y = rv [0.0; 1.0] [(100.0, 0.0); (2.0, 0.0)] 0 1 in
  assert (close x (-2.0) && close y 0.0);
  (* thrust_vec: absolute ignores the frame, uses only the angle *)
  let s0 : unit Gravlib.Nbodysim.state = {
    abs_dt=0.; kt=1.; spf_target=0.0; spf_actual=0.0; co_rotate=false; show_help=false;
    kx=0.0; t_last=0.0; ds=(0.0, ()); stop=false; focus=None; selected=0; reference=0;
    thrust_angle=0.0; thrust_mode=Tangential; thrust_steps=0; thrust=None;
    trails=Some (0, []); relative_trails=false; size=(0.0, 0.0) }
  in
  let td mode angle = Gravlib.Nbodysim.thrust_vec {s0 with thrust_mode=mode; thrust_angle=angle; selected=0; reference=1} in
  let x, y = td Gravlib.Nbodysim.Absolute 0.0 [1.0; 1.0] [(1.0, 1.0); (2.0, 2.0)] [(0.0, 0.0); (0.0, 0.0)] in
  assert (close x 0.0 && close y 1.0);
  let x, y = td Gravlib.Nbodysim.Absolute (Float.pi /. 2.0) [1.0; 1.0] [(1.0, 1.0); (2.0, 2.0)] [(0.0, 0.0); (0.0, 0.0)] in
  assert (close x (-1.0) && close y 0.0);
  (* tangential: follows the reference-relative velocity *)
  let x, y = td Gravlib.Nbodysim.Tangential 0.0 [1.0; 1.0] [(0.0, 0.0); (0.0, 0.0)] [(2.0, 0.0); (0.0, 0.0)] in
  assert (close x 1.0 && close y 0.0);
  let x, y = td Gravlib.Nbodysim.Tangential (Float.pi /. 2.0) [1.0; 1.0] [(0.0, 0.0); (0.0, 0.0)] [(2.0, 0.0); (0.0, 0.0)] in
  assert (close x 0.0 && close y 1.0);
  (* tangential with zero relative velocity falls back to absolute *)
  let x, y = td Gravlib.Nbodysim.Tangential 0.0 [1.0; 1.0] [(0.0, 0.0); (0.0, 0.0)] [(1.0, 0.0); (1.0, 0.0)] in
  assert (close x 0.0 && close y 1.0);
  (* radial: angle zero points from the selected toward the reference *)
  let x, y = td Gravlib.Nbodysim.Radial 0.0 [1.0; 1.0] [(3.0, 4.0); (0.0, 0.0)] [(0.0, 0.0); (0.0, 0.0)] in
  assert (close x (-0.6) && close y (-0.8));
  let x, y = td Gravlib.Nbodysim.Radial (Float.pi /. 2.0) [1.0; 1.0] [(0.0, 2.0); (0.0, 0.0)] [(0.0, 0.0); (0.0, 0.0)] in
  assert (close x 1.0 && close y 0.0);
  (* radial with selected at the reference falls back to absolute *)
  let x, y = td Gravlib.Nbodysim.Radial 0.0 [1.0; 1.0] [(1.0, 1.0); (1.0, 1.0)] [(0.0, 0.0); (0.0, 0.0)] in
  assert (close x 0.0 && close y 1.0);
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
