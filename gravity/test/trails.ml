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
  assert (push 0 (1.0, 0.0) [] = []);
  (* Trails.empty: one empty trail per body *)
  assert (Nbodysim.Trails.empty 3 = [[]; []; []]);
  (* Trails.add: zips the given points into the per-body trails *)
  let trails = Nbodysim.Trails.add [(1.0, 0.0); (0.0, 1.0)] (Nbodysim.Trails.empty 2) in
  assert (trails = [[(1.0, 0.0)]; [(0.0, 1.0)]]);
  (* Trails.add caps each trail at the module maximum length *)
  let long =
    List.fold_left (fun tr _ -> Nbodysim.Trails.add [(1.0, 0.0)] tr)
      (Nbodysim.Trails.empty 1) (List.init 481 Fun.id)
  in
  assert (List.length (List.hd long) = Nbodysim.Trails.max_len);
  (* Utils.cons_pairs: consecutive overlapping pairs *)
  let cp = Gravlib.Utils.cons_pairs in
  assert (cp [(1.0, 0.0); (2.0, 0.0); (3.0, 0.0)]
          = [((1.0, 0.0), (2.0, 0.0)); ((2.0, 0.0), (3.0, 0.0))]);
  assert (cp [(1.0, 0.0)] = []);
  assert (cp [] = []);
  (* relative_point: the position of a world point in the view relative
     frame: offset from the origin o, rotated by angle phi *)
  let sp = Nbodysim.relative_point in
  let close a b = abs_float (a -. b) < 1e-9 in
  let close_pt p q = close (fst p) (fst q) && close (snd p) (snd q) in
  (* no rotation: just the offset from the origin *)
  assert (close_pt (sp 0.0 (5.0, 5.0) (5.0, 5.0)) (0.0, 0.0));
  assert (close_pt (sp 0.0 (5.0, 5.0) (7.0, 3.0)) (2.0, -2.0));
  assert (close_pt (sp 0.0 (0.0, 0.0) (1.0, 1.0)) (1.0, 1.0));
  (* rotation about the origin, matching the relative frame transform *)
  assert (close_pt (sp (Float.pi /. 2.0) (0.0, 0.0) (1.0, 0.0)) (0.0, 1.0));
  assert (close_pt (sp Float.pi (0.0, 0.0) (1.0, 0.0)) (-1.0, 0.0))
