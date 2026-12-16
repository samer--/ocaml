(* Loading gravitational systems from a flat text format.

   A line beginning with '#' is a comment. A line whose first word is
   'name' or 'desc' sets the system's name or description. Every other
   line is one body with the columns

       mass  x  y  vx  vy  [r g b]

   where r g b is an optional colour in 0..1; bodies without an explicit
   colour take successive colours from the palette. *)

type point = float * float
type body = (float * float * float) * (float * point * point)
type system = (string * string) * body list

exception Parse_error of string

(* palette used when a body line carries no colour *)
let palette =
  [ (1.0, 1.0, 0.5)   (* yellow *)
  ; (0.5, 0.5, 1.0)   (* blue *)
  ; (1.0, 0.5, 0.5)   (* red *)
  ; (0.5, 1.0, 0.5)   (* green *)
  ; (1.0, 1.0, 1.0)   (* white *)
  ]

let words line =
  (* split the line on any run of spaces or tabs *)
  let n = String.length line in
  let rec go i acc =
    if i >= n then List.rev acc
    else match line.[i] with
      | ' ' | '\t' -> go (i + 1) acc
      | _ ->
        let j = ref i in
        while !j < n && line.[!j] <> ' ' && line.[!j] <> '\t' do incr j done;
        go !j (String.sub line i (!j - i) :: acc)
  in go 0 []

let num l s =
  try float_of_string s
  with Failure _ -> raise (Parse_error (Printf.sprintf "line %d: not a number: %s" l s))

let parse input =
  let name = ref "" and desc = ref "" in
  let bodies = ref [] in
  List.iteri (fun i0 line0 ->
    let l = i0 + 1 in
    let line = String.trim line0 in
    if line <> "" && line.[0] <> '#' then
      match words line with
      | "name" :: rest -> name := String.concat " " rest
      | "desc" :: rest -> desc := String.concat " " rest
      | w ->
        let m, x, y, vx, vy, colour =
          match w with
          | [m; x; y; vx; vy] -> m, x, y, vx, vy, None
          | [m; x; y; vx; vy; r; g; b] -> m, x, y, vx, vy, Some (num l r, num l g, num l b)
          | _ ->
            raise (Parse_error
              (Printf.sprintf "line %d: expected 5 or 8 numbers, got %d" l (List.length w)))
        in
        let mass = num l m and px, py = num l x, num l y and vx, vy = num l vx, num l vy in
        bodies := (colour, (mass, (px, py), (vx, vy))) :: !bodies)
    (String.split_on_char '\n' input);
  let bodies = List.rev !bodies in
  if bodies = [] then raise (Parse_error "no bodies");
  let n_palette = List.length palette in
  let coloured i (colour, spec) =
    (match colour with Some c -> c | None -> List.nth palette (i mod n_palette)), spec
  in
  ((!name, !desc), List.mapi coloured bodies)