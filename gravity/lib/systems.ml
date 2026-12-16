(* Loading gravitational systems from an S-expression file, parsed with
   sexplib.

   The format is a single list whose head is the system name and whose
   remaining items are properties:

     (sun-two-planets-moons
       (desc "1 star, 2 planets, 1 moon, 1 spacecraft")
       (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 -0.02) (colour 1.0 1.0 0.5))
       (body (mass 8.0) (pos 2.0 0.0) (vel 0.0 1.0) (colour 0.5 0.5 1.0)))

   mass, pos and vel are required on each body; colour is optional and
   uncoloured bodies take successive colours from the palette. *)

open Sexplib

type point = float * float
type body = (float * float * float) * (float * point * point)
type system = (string * string) * body list

exception Parse_error of string

(* palette used when a body has no colour *)
let palette =
  [ (1.0, 1.0, 0.5)   (* yellow *)
  ; (0.5, 0.5, 1.0)   (* blue *)
  ; (1.0, 0.5, 0.5)   (* red *)
  ; (0.5, 1.0, 0.5)   (* green *)
  ; (1.0, 1.0, 1.0)   (* white *)
  ]

let failf fmt = Printf.ksprintf (fun m -> raise (Parse_error m)) fmt

let as_atom = function
  | Sexp.Atom a -> a
  | Sexp.List _ -> failf "expected an atom"

let as_number = function
  | Sexp.Atom s -> (try float_of_string s with Failure _ -> failf "not a number: %s" s)
  | Sexp.List _ -> failf "expected a number"

let as_pair = function
  | Sexp.List [a; b] -> as_number a, as_number b
  | _ -> failf "expected (x y)"

let one = function
  | [a] -> a
  | _ -> failf "expected exactly one value"

(* the properties of a list form, as (name, property atoms) pairs *)
let props = function
  | Sexp.List items ->
    List.filter_map (function
      | Sexp.List (Sexp.Atom k :: rest) -> Some (k, rest)
      | _ -> None) items
  | Sexp.Atom _ -> failf "expected a property list"

let required k props =
  match List.assoc_opt k props with
  | Some v -> v
  | None -> failf "missing %s" k

let body_of props =
  let mass = as_number (one (required "mass" props)) in
  let pos = as_pair (Sexp.List (required "pos" props)) in
  let vel = as_pair (Sexp.List (required "vel" props)) in
  let colour = match List.assoc_opt "colour" props with
    | Some [r; g; b] -> Some (as_number r, as_number g, as_number b)
    | Some _ -> failf "colour needs three numbers"
    | None -> None
  in
  (colour, (mass, pos, vel))

let parse input =
  let top = try Sexp.of_string input with _ -> failf "cannot parse the S-expression" in
  match top with
  | Sexp.List (Sexp.Atom name :: items) ->
    let p = props (Sexp.List items) in
    let desc = match List.assoc_opt "desc" p with
      | Some [Sexp.Atom d] -> d
      | _ -> ""
    in
    let body_forms = List.filter_map (fun (k, rest) -> if k = "body" then Some rest else None) p in
    if body_forms = [] then raise (Parse_error "no bodies");
    let n_palette = List.length palette in
    let coloured i (colour, spec) =
      (match colour with Some c -> c | None -> List.nth palette (i mod n_palette)), spec
    in
    let parse_body rest = body_of (props (Sexp.List rest)) in
    ((name, desc), List.mapi coloured (List.map parse_body body_forms))
  | Sexp.List _ -> failf "the system name must be an atom"
  | Sexp.Atom _ -> failf "expected a list for the system"