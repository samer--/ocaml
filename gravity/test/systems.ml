(* The S-expression system format: names, descriptions, coloured and
   paletted bodies, and the error cases. *)

open Gravlib

let parse = Systems.parse

let () =
  (* a fully specified system *)
  let spec =
    {|
(sun-two-planets-moons
  (desc "1 star, 2 planets, 1 moon, 1 spacecraft")
  (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 -0.02) (colour 1.0 1.0 0.5))
  (body (mass 8.0) (pos 2.0 0.0) (vel 0.0 1.0) (colour 0.5 0.5 1.0)))
|}
  in
  let (name, desc), bodies = parse spec in
  assert (name = "sun-two-planets-moons");
  assert (desc = "1 star, 2 planets, 1 moon, 1 spacecraft");
  assert (bodies =
    [ ((1.0, 1.0, 0.5), (500.0, (0.0, 0.0), (0.0, -0.02)))
    ; ((0.5, 0.5, 1.0), (8.0, (2.0, 0.0), (0.0, 1.0))) ]);
  (* no description or colours: defaults and successive palette colours *)
  let (name, desc), bodies = parse "(demo (body (mass 2.0) (pos 0 0) (vel 0 0)))" in
  assert (name = "demo" && desc = "");
  assert (bodies =
    [ (List.nth Systems.palette 0, (2.0, (0.0, 0.0), (0.0, 0.0))) ]);
  (* errors: unparseable, no bodies, missing properties, bad shapes *)
  let fails s = try ignore (parse s); false with Systems.Parse_error _ -> true in
  assert (fails "");
  assert (fails "(demo)");
  assert (fails "(demo (body (mass 1.0) (pos 0 0)))");
  assert (fails "(demo (body (mass 1.0) (pos 0) (vel 0 0)))");
  assert (fails "(demo (body (mass 1.0) (pos 0 0 0) (vel 0 0)))");
  assert (fails "(demo (body (mass wat) (pos 0 0) (vel 0 0)))")