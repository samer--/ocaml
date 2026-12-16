open Gravlib

let () =
  (* Trails.empty: zero length, one empty trail per body *)
  assert (Nbodysim.Trails.empty 3 = (0, [[]; []; []]));
  (* Trails.add: zips one point into each body's trail, chronologically *)
  assert (Nbodysim.Trails.add [(1.0, 0.0); (0.0, 1.0)] (Nbodysim.Trails.empty 2)
          = (1, [[(1.0, 0.0)]; [(0.0, 1.0)]]));
  (* repeated adds keep chronological order in one body's trail *)
  let add1 tr p = Nbodysim.Trails.add [(p, 0.0)] tr in
  let _, t = List.fold_left add1 (Nbodysim.Trails.empty 1) [1.0; 2.0; 3.0] in
  assert (t = [[(1.0, 0.0); (2.0, 0.0); (3.0, 0.0)]]);
  (* at capacity the oldest points drop, the count holds at max_len *)
  let pts = List.init (Nbodysim.Trails.max_len + 3) float_of_int in
  let n, t = List.fold_left add1 (Nbodysim.Trails.empty 1) pts in
  assert (n = Nbodysim.Trails.max_len);
  let trail = List.hd t in
  assert (List.length trail = Nbodysim.Trails.max_len);
  assert (List.hd trail = (3.0, 0.0));
  assert (List.nth trail (Nbodysim.Trails.max_len - 1)
          = (float_of_int (Nbodysim.Trails.max_len + 2), 0.0));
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
