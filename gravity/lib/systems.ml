(* Loading gravitational systems from an S-expression file.

   The format is a single list whose head is the system name and whose
   remaining items are properties:

     (sun-two-planets-moons
       (desc "1 star, 2 planets, 1 moon, 1 spacecraft")
       (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 -0.02) (colour 1.0 1.0 0.5))
       (body (mass 8.0) (pos 2.0 0.0) (vel 0.0 1.0) (colour 0.5 0.5 1.0)))

   mass, pos and vel are required on each body. *)

type sexp = Atom of string | List of sexp list

type point = float * float
type body = (float * float * float) * (float * point * point)
type system = (string * string) * body list

exception Parse_error of string

let failf fmt = Printf.ksprintf (fun m -> raise (Parse_error m)) fmt
let fold ~atom ~list = function | Atom a -> atom a | List l -> list l
let fail msg _ = failf "%s" msg

let parse_sexp input =
  let n = String.length input in
  let pos = ref 0 in
  let error () = failwith "invalid S-expression" in
  let skip_ws () =
    let rec loop () =
      if !pos < n then
        match input.[!pos] with
        | ' ' | '\t' | '\n' | '\r' -> incr pos; loop ()
        | ';' ->
          while !pos < n && input.[!pos] <> '\n' do incr pos done;
          loop ()
        | _ -> ()
    in
    loop ()
  in
  let parse_string () =
    let buf = Buffer.create 16 in
    incr pos;
    let rec loop () =
      if !pos >= n then error ()
      else
        match input.[!pos] with
        | '"' -> incr pos; Buffer.contents buf
        | '\\' ->
          incr pos;
          if !pos >= n then error ();
          (match input.[!pos] with
           | 'n' -> Buffer.add_char buf '\n'
           | 't' -> Buffer.add_char buf '\t'
           | 'r' -> Buffer.add_char buf '\r'
           | '"' -> Buffer.add_char buf '"'
           | '\\' -> Buffer.add_char buf '\\'
           | c -> Buffer.add_char buf c);
          incr pos; loop ()
        | c -> Buffer.add_char buf c; incr pos; loop ()
    in
    loop ()
  in
  let parse_atom () =
    let start = !pos in
    while !pos < n &&
      (match input.[!pos] with
       | ' ' | '\t' | '\n' | '\r' | '(' | ')' | '"' | ';' -> false
       | _ -> true)
    do incr pos done;
    if !pos = start then error ();
    String.sub input start (!pos - start)
  in
  let rec parse () =
    skip_ws ();
    if !pos >= n then error ();
    match input.[!pos] with
    | '(' ->
      incr pos;
      let rec items acc =
        skip_ws ();
        if !pos >= n then error ()
        else if input.[!pos] = ')' then (incr pos; List (List.rev acc))
        else items (parse () :: acc)
      in
      items []
    | ')' -> error ()
    | '"' -> Atom (parse_string ())
    | _ -> Atom (parse_atom ())
  in
  let s = parse () in
  skip_ws ();
  if !pos <> n then error ();
  s

let to_number s = try float_of_string s with Failure _ -> failf "not a number: %s" s
let as_number = fold ~atom:to_number ~list:(fail "expected a number")
let as_string = fold ~atom:Fun.id ~list:(fail "expected string")

let one = function | [a] -> a | _ -> failf "expected exactly one value"
let pair = function | [a; b] -> a, b | _ -> failf "expected (x y)"
let triple = function | [a; b; c] -> a, b, c | _ -> failf "expected (x y z)"
let non_empty msg = function | [] -> failf "%s" msg | l -> l

let required k props =
  match List.assoc_opt k props with
  | None -> failf "missing %s" k
  | Some v -> v

let body_of props =
  let numbers key = List.map as_number (required key props) in
  (triple (numbers "colour"),
   (one (numbers "mass"), pair (numbers "pos"), pair (numbers "vel")))

let parse input : system =
  let top = try parse_sexp input with _ -> failf "cannot parse the S-expression" in
  match top with
  | List (Atom name :: items) ->
    (* the properties of a list form, as (name, property atoms) pairs *)
    let decons = function | List (Atom k :: rest) -> Some (k, rest) | _ -> None in
    let props = List.filter_map decons in
    let body (k, rest) = if k = "body" then Some (body_of (props rest)) else None in
    let p = props items in
    ((name, as_string (one (required "desc" p))),
     non_empty "no bodies" (List.filter_map body p))
  | List _ -> failf "the system name must be an atom"
  | Atom _ -> failf "expected a list for the system"

(* Render a system in the loadable format: a name atom, a quoted desc,
   then one (body ...) form per body. Floats are printed with
   string_of_float, which round-trips exactly through float_of_string. *)
let to_string ((name, desc), bodies) : string =
  let f = string_of_float in
  let point (x, y) = f x ^ " " ^ f y in
  let body ((r, g, b), (mass, pos, vel)) =
    Printf.sprintf "\n  (body (mass %s) (pos %s) (vel %s) (colour %s %s %s))"
      (f mass) (point pos) (point vel) (f r) (f g) (f b)
  in
  Printf.sprintf "(%s\n  (desc \"%s\")%s)" name desc (String.concat "" (List.map body bodies))
