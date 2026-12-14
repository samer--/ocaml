open Gravlib

let () =
  let push = Nbodysim.Trails.push in
  (* newest-first ordering *)
  let t = push 4 (1.0, 0.0) [] in
  assert (t = [(1.0, 0.0)]);
  let t = push 4 (2.0, 0.0) t in
  assert (t = [(2.0, 0.0); (1.0, 0.0)]);
  (* capacity: the oldest points drop off as new ones arrive *)
  let t =
    List.fold_left (fun t i -> push 4 (float_of_int i, float_of_int i) t)
      [] [0; 1; 2; 3; 4; 5]
  in
  assert (List.length t = 4);
  assert (t = [(5.0, 5.0); (4.0, 4.0); (3.0, 3.0); (2.0, 2.0)]);
  (* exactly at capacity keeps every point *)
  let t = List.fold_left (fun t i -> push 2 (float_of_int i, 0.0) t) [] [0; 1] in
  assert (t = [(1.0, 0.0); (0.0, 0.0)]);
  (* zero capacity keeps nothing *)
  assert (push 0 (1.0, 0.0) [] = [])
