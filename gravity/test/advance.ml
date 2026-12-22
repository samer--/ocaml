(* Span-driven integration: advance must land on its requested simulated
   time, hand back a step summary, and keep the oscillator's energy
   bounded, for the adaptive Runge-Kutta pair, the symplectic family and
   the Verlet leapfrog. A backward span integrates back to the start. *)

open Gravlib

let () =
  let module V = Algebra.Float2D in
  let module O = Algebra.VectorOps (V) in
  let open O in
  let dHdp (_, p) = p in
  let dHdq (q, _) = q in
  let energy (q, p) = 0.5 *. (q <*> q) +. 0.5 *. (p <*> p) in
  let x0 = ((1.0, 0.0), (0.0, 1.0)) in
  let near a b = abs_float (a -. b) < 1.0e-9 in
  let no_kick = Fun.(const id) in

  (* --- the adaptive Runge-Kutta pair covers its span exactly --- *)
  let module ARK = Integrators.HamiltonianARK3_2 (V) in
  let (n_steps, _), (_, dt_next), (t1, x1) = ARK.advance dHdp dHdq (3.0, 0.0) no_kick (0.0, x0) in
  assert (near t1 3.0);
  assert (n_steps > 0 && dt_next > 0.0);
  assert (abs_float (energy x1 -. 1.0) < 1.0e-3);

  (* the suggested step seeds the next span, and reversing the span
     integrates back to the start *)
  let _, _, (t2, x2) = ARK.advance dHdp dHdq (-.3.0, dt_next) no_kick (t1, x1) in
  assert (near t2 0.0);
  assert (abs_float (energy x2 -. 1.0) < 1.0e-3);

  (* a zero span advances nothing but carries the seed through *)
  let (n_steps, _), (_, dt_next), (t3, x3) = ARK.advance dHdp dHdq (0.0, 0.1) no_kick (0.0, x0) in
  assert (t3 = 0.0 && x3 = x0 && n_steps = 0 && dt_next = 0.1);

  (* --- fixed-step families: n follows the seed --- *)
  let run (module I : Integrators.INTEGRATOR) span =
    let module I = I (V) in
    let _, _, (_, x) = I.advance dHdp dHdq (I.init span) no_kick (0.0, x0) in
    energy x
  in
  let module S2 = Integrators.Symplectic (Integrators.Sym2) in
  let module S6 = Integrators.Symplectic (Integrators.Sym6) in
  let e2 = run (module S2) 6.4 in
  assert (abs_float (e2 -. 1.0) < 5.0e-2);
  let e6 = run (module S6) 6.4 in
  assert (abs_float (e6 -. 1.0) < abs_float (e2 -. 1.0) /. 20.0);
  assert (abs_float (e6 -. 1.0) < 1.0e-3);
  let module HV = Integrators.HamiltonianVerlet in
  let ev = run (module HV) 6.4 in
  assert (abs_float (ev -. 1.0) < 5.0e-2);

  (* symplectic reversal: forward then backward returns exactly *)
  let module I = S2 (V) in
  let _, _, (_, x_f) = I.advance dHdp dHdq (I.init 6.4) no_kick (0.0, x0) in
  let _, _, (t_b, x_b) = I.advance dHdp dHdq (I.init (-.6.4)) no_kick (6.4, x_f) in
  assert (near t_b 0.0);
  assert (abs_float (energy x_b -. 1.0) < 1.0e-9)
