(* Loading gravitational systems from an S-expression file, parsed with
   sexplib.

   The format is a single list whose head is the system name and whose
   remaining items are properties:

     (sun-two-planets-moons
       (desc "1 star, 2 planets, 1 moon, 1 spacecraft")
       (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 -0.02) (colour 1.0 1.0 0.5))
       (body (mass 8.0) (pos 2.0 0.0) (vel 0.0 1.0) (colour 0.5 0.5 1.0)))

   mass, pos and vel are required on each body. *)

open Sexplib
open Sexp

type point = float * float
type body = (float * float * float) * (float * point * point)
type system = (string * string) * body list

exception Parse_error of string

let failf fmt = Printf.ksprintf (fun m -> raise (Parse_error m)) fmt
let fold ~atom ~list = function | Atom a -> atom a | List l -> list l
let fail msg _ = failf "%s" msg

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
  let top = try of_string input with _ -> failf "cannot parse the S-expression" in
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

let load path =
  let contents =
    Format.printf "Loading system from %s..." path;
    let ic = open_in path in
    let s = really_input_string ic (in_channel_length ic) in
    close_in ic; s
  in
  let (name, desc), bodies = parse contents in
  (bodies, ((if name = "" then Filename.basename path else name), desc))

let save path (bodies, name_desc) =
  let contents = to_string (name_desc, bodies) in
  let oc = open_out path in
  output_string oc contents;
  close_out oc
