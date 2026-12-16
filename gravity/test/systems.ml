(* The flat text system format: comments, header lines, coloured and
   uncoloured bodies, and the error cases. *)

open Gravlib

let parse = Systems.parse

let () =
  (* a file with comments, header lines and coloured bodies *)
  let spec =
    "# a comment\n"
    ^ "name demo\n"
    ^ "desc two bodies\n"
    ^ "\n"
    ^ "1.0 0.0 0.0 0.0 1.0 1.0 0.5 0.5\n"
    ^ "0.5 4.0 0.0 0.0 2.0 0.2 0.8 0.4\n"
  in
  let (name, desc), bodies = parse spec in
  assert (name = "demo" && desc = "two bodies");
  assert (bodies =
    [ ((1.0, 0.5, 0.5), (1.0, (0.0, 0.0), (0.0, 1.0)))
    ; ((0.2, 0.8, 0.4), (0.5, (4.0, 0.0), (0.0, 2.0))) ]);
  (* no headers or colours: defaults and successive palette colours *)
  let (name, desc), bodies = parse "2.0 0.0 0.0 0.0 0.0\n1.0 1.0 0.0 0.0 0.0\n" in
  assert (name = "" && desc = "");
  assert (bodies =
    [ (List.nth Systems.palette 0, (2.0, (0.0, 0.0), (0.0, 0.0)))
    ; (List.nth Systems.palette 1, (1.0, (1.0, 0.0), (0.0, 0.0))) ]);
  (* a header with several words *)
  let (name, desc), _ = parse "name two planet system\ndesc the second planet\n1.0 0 0 0 0\n" in
  assert (name = "two planet system" && desc = "the second planet");
  (* errors: no bodies, bad numbers, wrong column counts *)
  let fails s = try ignore (parse s); false with Systems.Parse_error _ -> true in
  assert (fails "");
  assert (fails "# only a comment\n");
  assert (fails "not a number line\n");
  assert (fails "1.0 0 0 0 0 0 0 0 0\n");
  assert (fails "1.0 0 0 0\n")