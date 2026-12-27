module F = Float
open Algebra
open Utils

module VecTypes (V: VECTOR) = struct
  type c = V.t * V.t
  type s = V.Scalar.t
end

type ('t,'c) controller = {
  init : float -> 't;
  scale_span : float -> 't -> float * 't;
  scale_accuracy : float -> 't -> 't;
  advance : 't -> (float -> (float*'c) -> (float*'c)) -> float*'c -> (int * float) * 't * (float*'c);
}

module type INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> sig
  open VecTypes (V)

  type t

  val step: (c -> V.t) -> (c -> V.t) -> s -> s*c -> s*c
  (* the controller record bundles the integrator's own state type with
     the span, accuracy and advance controls used by the drivers *)
  val controller : (c -> V.t) -> (c -> V.t) -> (t, c) controller
end

module EqualStepsController = struct
  type t = int * float

  let scale_int factor n =
    let n' = F.(max 1.0 (Utils.round_float (factor *. (of_int n)))) |> int_of_float in
    F.of_int n' /. F.of_int n, n'

  let init span = 32, span /. 32.0
  let scale_span factor (n, dt) =
    let ratio, n = scale_int (abs_float factor) n in
    ratio, (n, dt *. copysign 1.0 factor)

  let scale_accuracy factor (n, dt) =
    (* provides accuracy control by scaling the number of steps *)
    let ratio, n' = scale_int factor n in
    (n', dt /. ratio)

  (* advance by fixed substeps: n chosen from the seed so that n*dt = span *)
  let advance step (n, dt) kick ds =
    (n, float_of_int n *. dt), (n, dt), iterate n (step dt % kick dt) ds
end

module RungeKutta4 (V: VECTOR) = struct
  (** Runge-Kutta integrator, 4th order
   *  Works for any vector space.
   *)
  open V
  module SO = ScalarOps (V.Scalar)
  open SO

	let two = one + one
	let six = two + two + two

	let step f h (t, x) =
		let h2 = h/two in
    let t_ = t + h2 in
    let t2 = t + h in
		let k1 = f t x in
		let k2 = f t_ (x <+> h2*>k1) in
		let k3 = f t_ (x <+> h2*>k2) in
		let k4 = f t2  (x <+> h *>k3) in
		(t2, x <+> (h/six)*>(k1 <+> two*>k2 <+> two*>k3 <+> k4))
end

(* Coefficients of an embedded Runge-Kutta pair in natural Butcher
   order: c and A as in the literature (c starts at stage 2, k1 is at
   t with no coefficient row), and the two reconstruction rows b (high
   order, propagated) and b' (low order, error estimate). [order] is
   the order p of the low-order method; the step-size controller scales
   the error with h^{-1/(p+1)}. The engine reverses the rows internally
   to pair them with its cons-built stage list. *)
module type TABLEAU = sig
  val order : int
  val c : float list
  val a : float list list
  val b : float list
  val b' : float list
end

module BogackiShampine : TABLEAU = struct
  (* the Bogacki-Shampine 2(3) pair: 3rd order solution, 2nd order error *)
  let order = 2
  let c = [ 0.5; 0.75; 1. ]
  let a =
    [ [ 0.5 ]
    ; [ 0.; 0.75 ]
    ; [ 2./.9.; 1./.3.; 4./.9. ]
    ]
  let b  = [ 2./.9.; 1./.3.; 4./.9.; 0. ]
  let b' = [ 7./.24.; 1./.4.; 1./.3.; 1./.8. ]
end

module DormandPrince45 : TABLEAU = struct
  (* the classic Dormand-Prince 4(5) pair, propagated 5th order with a
     4th order embedded estimate; the last stages are FSAL but reuse is
     not exploited here *)
  let order = 4
  let c = [ 0.2; 0.3; 0.8; 8./.9.; 1.; 1. ]
  let a =
    [ [ 0.2 ]
    ; [ 3./.40.; 9./.40. ]
    ; [ 44./.45.; -56./.15.; 32./.9. ]
    ; [ 19372./.6561.; -25360./.2187.; 64448./.6561.; -212./.729. ]
    ; [ 9017./.3168.; -355./.33.; 46732./.5247.; 49./.176.; -5103./.18656. ]
    ; [ 35./.384.; 0.; 500./.1113.; 125./.192.; -2187./.6784.; 11./.84. ]
    ]
  let b =
    [ 35./.384.; 0.; 500./.1113.; 125./.192.; -2187./.6784.; 11./.84.; 0. ]
  let b' =
    [ 5179./.57600.; 0.; 7571./.16695.; 393./.640.; -92097./.339200.; 187./.2100.; 1./.40. ]
end

(* An embedded Runge-Kutta pair over any float-scalared vector space,
   driven by tableau T: generic stage evaluation, the fixed high-order
   step, and an error-controlled advance with the controller exponent
   matched to the pair's order. *)
module EmbeddedPair (V: VECTOR with module Scalar = Float) (T: TABLEAU) = struct
  module VO = VectorOps (V)
  open VO

  let n = List.length T.b
  let safety = 0.9
  let max_steps = 1_000
  let exponent = -1.0 /. float_of_int (T.order + 1)

  let norm v = sqrt (v <*> v)

  (* the stage list is built consing in reverse order, so the
     reconstruction rows are reversed here once, at functor
     application, to stay aligned: row_j pairs with ks_j.
     The natural-order tableaux are not touched. *)
  let a  = List.map List.rev T.a
  let b  = List.rev T.b
  let b' = List.rev T.b'

  (* weighted combination of the stage vectors ks, by reconstruction or
     Butcher row; rows are never empty, so the partial match is safe. *)
  let[@warning "-8"] comb (r::row) (k::ks) =
    List.fold_left2 (fun acc r k -> acc <+> r *> k) (r *> k) row ks

  (* one step of size h: the propagated solution y_hi and the embedded
     estimate y_lo. ks is built reversed by consing each new stage. *)
  let stage f h (t, x) =
    let push_stage ks ci ai = f (t +. ci *. h) (x <+> h *> comb ai ks) :: ks in
    let ks = List.fold_left2 push_stage [f t x] T.c a in
    (x <+> h *> comb b ks, x <+> h *> comb b' ks)

  let advance atol rtol kick f dt0 span (t0, x0) =
    let tend = t0 +. span in
    let dir, past_end = if span >= 0.0 then (1.0, (<=) tend) else (-1.0, (>=) tend) in
    let rec walk dt (t, x, n) =
      if past_end t || n >= max_steps then (t, x), (n, dt)
      else
        let rec step dt =
          let _, x = kick dt (t, x) in
          let h = dir *. dt in
          let y_hi, y_lo = stage f h (t, x) in
          let err = norm (y_hi <-> y_lo) /. (atol +. rtol *. norm y_hi) in
          (* Format.printf "t = %f | dt = %f | err = %f\r%!" t0 dt err; *)
          let dt' = clamp 0.2 6. (safety *. (err ** exponent)) *. dt in
          if err > 1. then step dt' else walk dt' (t +. h, y_hi, n + 1)
        in
        step (min dt (abs_float (tend -. t)))
    in
    (t0, x0, 0) |> walk (if dt0 > 0.0 then dt0 else if span = 0.0 then 0.0 else abs_float span /. 32.0)
end

module HamiltonianRK4: INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> struct
  module V = V
  module RK = RungeKutta4 (VSum (V) (V))
  include EqualStepsController

  let step dHdp dHdq dt (t,x) =
    RK.step (fun _ x -> (dHdp x, V.negV (dHdq x))) dt (t,x)

  let controller dHdp dHdq =
    { init; scale_span; scale_accuracy; advance=advance (step dHdp dHdq) }
end

(* An adaptive Runge-Kutta INTEGRATOR built on any embedded pair
   tableau: the controller state is (atol, span, abs_dt) with the
   absolute tolerance carried so scale_accuracy can act on it. *)
module HamiltonianARK (T: TABLEAU) : INTEGRATOR =
  functor (V: VECTOR with module Scalar = Float) -> struct
  module V = V
  module RK = EmbeddedPair (VSum (V) (V)) (T)

  type t = float * float * float

  let step dHdp dHdq dt (t,x) =
    let y_hi, _ = RK.stage (fun _ x -> (dHdp x, V.negV (dHdq x))) dt (t, x) in
    (t +. dt, y_hi)

  let controller dHdp dHdq =
    (* Setting rtol to zero in this module as zeros of position and momentum have
       no special significance in gravitational system. *)
    let init (span : float) = 1.0e-6, span, 0.0 in
    let scale_span factor (atol, span, abs_dt) = factor, (atol, factor *. span, abs_dt) in
    let scale_accuracy factor (atol, span, abs_dt) = atol /. factor, span, abs_dt in
    let advance dHdp dHdq (atol, span, abs_dt) kick ds =
      let ds', (n, abs_dt') = RK.advance atol 0.0 kick (fun _ x -> (dHdp x, V.negV (dHdq x))) abs_dt span ds in
      (n, span), (atol, span, abs_dt'), ds'
    in
    {init; scale_span; scale_accuracy; advance=advance dHdp dHdq}
end

(* the 2(3) Bogacki-Shampine pair (ark32) and the 4(5) Dormand-Prince
   pair (ark54) behind the same controller *)
module HamiltonianARK3_2 = HamiltonianARK (BogackiShampine)
module HamiltonianARK5_4 = HamiltonianARK (DormandPrince45)

(*
  Symplectic integrators

  https://scicomp.stackexchange.com/questions/20533/test-of-3rd-order-vs-4th-order-symplectic-integrator-with-strange-result
  http://www.unige.ch/~hairer/software.html
  https://reference.wolfram.com/language/tutorial/NDSolveSPRK.html
  https://github.com/yl3dy/nbody_playground/blob/master/nbody_sim/engines/naive.py
*)


module HamiltonianVerlet: INTEGRATOR = functor (V:VECTOR with module Scalar = Float) -> struct
  module VO = VectorOps (V)
  open VO
  module SO = ScalarOps (V.Scalar)
  open SO
  include EqualStepsController

  let step dHdp dHdq dt (t,(q,p)) =
		let d2 = 0.5*dt in
    let p1 = p  <-> d2 *> dHdq (q,p) in
    let q2 = q  <+> dt *> dHdp (q,p1) in
    let p2 = p1 <-> d2 *> dHdq (q2,p1) in
    (t + dt, (q2,p2))

  let controller dHdp dHdq =
    { init; scale_span; scale_accuracy; advance=advance (step dHdp dHdq)}
end
module type COEFFICIENTS = sig val coeffs: (float * float) list end


let divl (y:float): float list -> float list = List.map (divby y)

module Sym2 = struct let coeffs = [1.0,0.5; 0.0,0.5] end
module Sym3 = struct
  let coeffs = List.combine ([ 2.; -2.;  3.] |> divl 3.)
                            ([ 7.; 18.; -1.] |> divl 24.)
end

module Sym4 = struct
  let coeffs =
    let r = Stdlib.Float.(pow 2. (1./.3.)) in
    List.combine ([1.; 1. -. r; 1. -. r; 1.] |> divl (2. -. r) |> divl 2.)
                 ([0.; 1.     ;    -. r; 1.] |> divl (2. -. r))
end

module Sym6 = struct
  (* Yoshida, H. (1990). Construction of higher order symplectic
     integrators, Phys. Lett. A 150, 262. Sixth order, seven leapfrog
     stages with the symmetric weights below. *)
  let coeffs =
    let wsz =
      [ 0.7845136104775572638194976338663488541694
      ; 0.2355732133593581336867938195797906189093
      ; -1.177679984178871006946415680563694156856
      ; 1.315186320683911218884249728988910089441
      ; -1.177679984178871006946415680563694156856
      ; 0.2355732133593581336867938195797906189093
      ; 0.7845136104775572638194976338663488541694
      ; 0.0 (* NB trailing zero to simplify below *)
      ]
    in
    (* each stage of weight w is kick w/2, drift w, kick w/2; adjacent
       half-kicks merge into (wi + wi+1) / 2. *)
    let mean (a, b) = (a +. b) /. 2.0 in
    List.(0.0 :: wsz |> cons_pairs |> map mean |> combine wsz)
end

module Symplectic (C:COEFFICIENTS): INTEGRATOR = functor (V:VECTOR with module Scalar = Float) -> struct
  module VO = VectorOps (V)
  open VO
  module SO = ScalarOps (V.Scalar)
  open SO
  include EqualStepsController

  let step dHdp dHdq dt (t,(q,p)) =
    let kick_drift (q,p) (c,d) =
      let p1 = p  <-> (d*dt) *> dHdq (q,p) in
      let q1 = q  <+> (c*dt) *> dHdp (q,p1) in
      (q1,p1)
    in
    (t + dt, List.fold_left kick_drift (q,p) C.coeffs)

  let controller dHdp dHdq =
    { init; scale_span; scale_accuracy; advance=advance (step dHdp dHdq)}
end
