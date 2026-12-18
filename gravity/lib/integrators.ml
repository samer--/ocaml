open Algebra
open Utils

module VecTypes (V: VECTOR) = struct
  type c = V.t * V.t
  type s = V.Scalar.t
end

module type INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> sig
  open VecTypes (V)
  val step: (c -> V.t) -> (c -> V.t) -> s -> s*c -> s*c
  (* Advance the state over a signed span of simulated time, seeding the
     first step (or the substep count for fixed-step integrators) at dt0;
     a zero dt0 picks |span|/32. Returns the new state together with the
     step count and the suggested next step size. *)
  val advance: (c -> V.t) -> (c -> V.t) -> s -> s -> s*c -> (s*c) * (int * s)
end

module EqualStepsController = functor (V:VECTOR with module Scalar = Float) -> struct
  (* guard against extreme seeds: at most this many substeps per advance *)
  let max_steps = 4_000

  (* advance by fixed substeps: n chosen from the seed so that n*dt = span *)
  let advance step dt0 span s =
    (* [dt0] is the absolute value of the step, not a signed value for handling reversed time.
       Backwards stepping is handled by giving a negative [span]. *)
    if span = 0.0 then (s, (0, 0.0))
    else
      let dt0 = if dt0 > 0.0 then dt0 else abs_float span /. 32.0 in
      let n = clamp 1 max_steps (int_of_float (floor (abs_float span /. dt0 +. 0.5))) in
      let dt = span /. float_of_int n in
      iterate n (step dt) s, (n, abs_float dt)
end

module RungeKutta4 (V: VECTOR) = struct
  (** Runge-Kutta integrator, 4th order
   *  Works for any vector space.
   *)
  open V
  open ScalarOps (Scalar)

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

(* Adaptive step-size Runge-Kutta over any float-scalared vector space,
   using the Bogacki-Shampine 2(3) embedded pair: a 3rd order solution
   with a 2nd order error estimate and error-controlled step sizes. *)
module BogackiShampine32 (V: VECTOR with module Scalar = Float) = struct
  open VectorOps (V)

  let safety = 0.9
  let atol = 1.0e-6
  let rtol = 1.0e-6
  let max_steps = 1_000

  let norm v = sqrt (v <*> v)

  (* one Bogacki-Shampine step of size h: the 3rd order solution y3 and
     the embedded 2nd order estimate y2 *)
  let stage f h (t, x) =
    let k1 = f t x in
    let k2 = f (t +. h /. 2.0) (x <+> (h /. 2.0) *> k1) in
    let k3 = f (t +. 3.0 *. h /. 4.0) (x <+> (3.0 *. h /. 4.0) *> k2) in
    let y3 = x <+> h *> ((2.0 /. 9.0) *> k1 <+> (1.0 /. 3.0) *> k2 <+> (4.0 /. 9.0) *> k3) in
    let k4 = f (t +. h) y3 in
    let y2 = x <+> h *> ((7.0 /. 24.0) *> k1 <+> (1.0 /. 4.0) *> k2 <+> (1.0 /. 3.0) *> k3 <+> (1.0 /. 8.0) *> k4) in
    (y3, y2)

  let step f h (t,x) = (t +. h), fst (stage f h (t, x))

  let advance f dt0 span (t0, x0) : ((s * v) * (int * s)) =
    let tend = t0 +. span in
    let dir, past_end = if span >= 0.0 then (1.0, (<=) tend) else (-1.0, (>=) tend) in
    let rec aux dt (t, x, n) =
      if past_end t || n >= max_steps then (t, x), (n, dt)
      else
        let h = dir *. min dt (abs_float (tend -. t)) in
        let y3, y2 = stage f h (t, x) in
        let err = norm (y3 <-> y2) /. (atol +. rtol *. norm y3) in
        (* error control: on success the next step is the suggestion, on
           failure the same step is retried with the (smaller) suggestion *)
        (if err <= 1.0 then (t +. h, y3, n + 1) else (t, x, n))
        |> aux (clamp 0.2 6. (safety *. (err ** (-1. /. 3.))) *. dt)
    in
    (t0, x0, 0) |> aux (if dt0 > 0.0 then dt0 else if span = 0.0 then 0.0 else abs_float span /. 32.0)
end

module HamiltonianRK4: INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> struct
  module V = V
  module RK = RungeKutta4 (VSum (V) (V))
  open EqualStepsController (V)

  let step dHdp dHdq dt (t,x) =
    let f _ x = (dHdp x, V.negV (dHdq x)) in
    RK.step f dt (t,x)

  let advance dHdp dHdq = advance (step dHdp dHdq)
end

module HamiltonianRK3: INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> struct
  module V = V
  module RK = BogackiShampine32 (VSum (V) (V))
  open EqualStepsController (V)

  let step dHdp dHdq dt (t,x) =
    let f _ x = (dHdp x, V.negV (dHdq x)) in
    RK.step f dt (t,x)

  let advance dHdp dHdq = advance (step dHdp dHdq)
end

module HamiltonianARK3_2: INTEGRATOR = functor (V: VECTOR with module Scalar = Float) -> struct
  module V = V
  module RK = BogackiShampine32 (VSum (V) (V))

  let step dHdp dHdq dt (t,x) =
    let f _ x = (dHdp x, V.negV (dHdq x)) in
    RK.step f dt (t,x)

  let advance dHdp dHdq dt0 span (t,x) =
    let f _ x = (dHdp x, V.negV (dHdq x)) in
    RK.advance f dt0 span (t,x)
end

(*
  Symplectic integrators

  https://scicomp.stackexchange.com/questions/20533/test-of-3rd-order-vs-4th-order-symplectic-integrator-with-strange-result
  http://www.unige.ch/~hairer/software.html
  https://reference.wolfram.com/language/tutorial/NDSolveSPRK.html
  https://github.com/yl3dy/nbody_playground/blob/master/nbody_sim/engines/naive.py
*)


module HamiltonianVerlet: INTEGRATOR = functor (V:VECTOR with module Scalar = Float) -> struct
  open VectorOps (V)
  open ScalarOps (Scalar)
  open EqualStepsController (V)

  let step dHdp dHdq dt (t,(q,p)) =
		let d2 = 0.5*dt in
    let p1 = p  <-> d2 *> dHdq (q,p) in
    let q2 = q  <+> dt *> dHdp (q,p1) in
    let p2 = p1 <-> d2 *> dHdq (q2,p1) in
    (t + dt, (q2,p2))

  let advance dHdp dHdq = advance (step dHdp dHdq)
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
  open VectorOps (V)
  open ScalarOps (Scalar)
  open EqualStepsController (V)

  let step dHdp dHdq dt (t,(q,p)) =
    let kick_drift (q,p) (c,d) =
      let p1 = p  <-> (d*dt) *> dHdq (q,p) in
      let q1 = q  <+> (c*dt) *> dHdp (q,p1) in
      (q1,p1)
    in
    (t + dt, List.fold_left kick_drift (q,p) C.coeffs)

  let advance dHdp dHdq = advance (step dHdp dHdq)
end
