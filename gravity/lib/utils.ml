type 'a pair = 'a * 'a

let ( -| ) f g x = f (g x)
let ( % ) f g x = f (g x) (* same as in Batteries *)
let id = Fun.id
let const = Fun.const
let uncurry f (x,y) = f x y
let pair x y = (x,y)

(* returns all distinct subsets of two elements as a list of pairs *)
(* pairs : 'a list -> ('a * 'a) list *)
let rec pairs = function
		| [] -> []
		| x::xs -> (List.map (pair x) xs) @ pairs xs

let rec cons_pairs = function
  | x :: ((y :: _) as t) -> (x,y) :: cons_pairs t
  | _ -> []

let apply_to x f = f x
let rec rep n a = if n=0 then [] else a::rep (n-1) a
let rec iota n = if n=0 then [] else iota (n-1) @ [n]
let rec iterate n f x = if n=0 then x else iterate (n-1) f (f x)

let rec unzip = function
  | [] -> [], []
  | (x,y)::pairs -> let xs, ys = unzip pairs in x::xs, y::ys

let rec unzip3 = function
  | [] -> [], [], []
  | (x,y,z)::xyzs -> let xs, ys, zs = unzip3 xyzs in x::xs, y::ys, z::zs

let split_at n =
  let rec aux k acc = function
    | x::xs when k > 0 -> aux (k-1) (x::acc) xs
    | l -> List.rev acc, l
  in aux n []

type ('a, 'b) either = Left of 'a | Right of 'b

let min_by f x y = if f x < f y then x else y
let clamp l u x = max l (min u x)
let divby y x = x /. y
let setup_call_cleanup setup cleanup f =
  let x = setup () in
  let y = try Left (f x) with e -> Right e in
  cleanup x;
  match y with
    | Left y -> y
    | Right e -> raise e

let rec list_flip_map = function
  | []    -> fun _ -> []
  | x::xs -> let g = list_flip_map xs in fun f -> f x::g f

let rec list_flip_fold2 f = function
  | []    -> fun _ s -> s
  | x::xs -> let ffxs = list_flip_fold2 f xs in
             let fx = f x in
             fun ys s -> match ys with
               | y::ys -> ffxs ys (fx y s)
               | [] -> failwith "list_flip_fold2: unequal list lengths"

let rec repeat n thunk =
  if n=0 then () else (thunk (); repeat (n-1) thunk)

(* Float.round is not implemented by Melange 5.1, so use floor/ceil. *)
let round_float x =
  if x >= 0.0 then floor (x +. 0.5) else ceil (x -. 0.5)

(* Format a float nicely: strip trailing .0 for integers, use %g for others *)
let float_str x =
  (* Float.is_integer uses caml_trunc_float, unavailable in Melange 5.1. *)
  if Float.is_finite x && x = floor x then Printf.sprintf "%.0f" x
  else Printf.sprintf "%g" x
