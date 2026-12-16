(* Loading gravitational systems from a flat text format.

   A line beginning with '#' is a comment. A line whose first word is
   'name' or 'desc' sets the system's name or description. Every other
   line is one body with the columns

       mass  x  y  vx  vy  r  g  b

   where r g b is the body's colour in 0..1. *)

type point = float * float
type body = (float * float * float) * (float * point * point)
type system = (string * string) * body list

exception Parse_error of string

let failf fmt = Printf.ksprintf (fun m -> raise (Parse_error m)) fmt
let non_empty msg = function | [] -> raise (Parse_error msg) | l -> l

let words n line =
  (* split the line on any run of spaces or tabs *)
  let is_ws i = let c = line.[i] in c = ' ' || c = '\t' in
  let rec next_ws i = if i >= n || is_ws i then i else next_ws (i+1) in
  let rec go i acc =
    if i >= n then List.rev acc
    else if is_ws i then go (i + 1) acc
    else (let j = next_ws i in go j (String.sub line i (j - i) :: acc))
  in
  go 0 []

let parse input =
  let name = ref "" and desc = ref "" in
  let bodies = ref [] in
  String.split_on_char '\n' input
  |> List.map String.trim
  |> List.iteri (fun i0 line ->
    let l = i0 + 1 in
    if line <> "" && line.[0] <> '#' then
      let num s =
        try float_of_string s
        with Failure _ -> failf "line %d: not a number: %s" l s
      in
      match words (String.length line) line with
      | "name" :: rest -> name := String.concat " " rest
      | "desc" :: rest -> desc := String.concat " " rest
      | w ->
        let m, x, y, vx, vy, colour =
          match w with
          | [m; x; y; vx; vy; r; g; b] -> m, x, y, vx, vy, (num r, num g, num b)
          | _ -> failf "line %d: expected 8 numbers, got %d" l (List.length w)
        in
        bodies := (colour, (num m, (num x, num y), (num vx, num vy))) :: !bodies);
  ((!name, !desc), non_empty "no bodies" (List.rev !bodies))
