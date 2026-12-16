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

  (* --- the adaptive Runge-Kutta pair covers its span exactly --- *)
  let module ARK = Integrators.HamiltonianRungeKutta (V) in
  let (t1, x1), (n_steps, dt_next) = ARK.advance dHdp dHdq 0.0 3.0 (0.0, x0) in
  assert (near t1 3.0);
  assert (n_steps > 0 && dt_next > 0.0);
  assert (abs_float (energy x1 -. 1.0) < 1.0e-3);

  (* the suggested step seeds the next span, and reversing the span
     integrates back to the start *)
  let (t2, x2), _ = ARK.advance dHdp dHdq dt_next (-.3.0) (t1, x1) in
  assert (near t2 0.0);
  assert (abs_float (energy x2 -. 1.0) < 1.0e-3);

  (* a zero span advances nothing but carries the seed through *)
  let (t3, x3), (n_steps, dt_next) = ARK.advance dHdp dHdq 0.1 0.0 (0.0, x0) in
  assert (t3 = 0.0 && x3 = x0 && n_steps = 0 && dt_next = 0.1);

  (* --- fixed-step families: n follows the seed --- *)
  let run (module I : Integrators.INTEGRATOR) dt0 span =
    let module I = I (V) in
    let (_, x), (n_steps, dt_next) = I.advance dHdp dHdq dt0 span (0.0, x0) in
    (n_steps, dt_next, energy x)
  in
  let module S2 = Integrators.Symplectic (Integrators.Sym2) in
  let module S6 = Integrators.Symplectic (Integrators.Sym6) in
  let n, dt_next, e2 = run (module S2) 0.2 6.4 in
  assert (n = 32);
  assert (abs_float (dt_next -. 0.2) < 1.0e-12);
  assert (abs_float (e2 -. 1.0) < 5.0e-2);
  let _, _, e6 = run (module S6) 0.2 6.4 in
  assert (abs_float (e6 -. 1.0) < abs_float (e2 -. 1.0) /. 20.0);
  assert (abs_float (e6 -. 1.0) < 1.0e-3);
  let module HV = Integrators.HamiltonianVerlet in
  let n, dt_next, ev = run (module HV) 0.2 6.4 in
  assert (n = 32);
  assert (abs_float (dt_next -. 0.2) < 1.0e-12);
  assert (abs_float (ev -. 1.0) < 5.0e-2);

  (* symplectic reversal: forward then backward returns exactly *)
  let module I = S2 (V) in
  let (_, x_f), (_, dt_next) = I.advance dHdp dHdq 0.2 6.4 (0.0, x0) in
  let (t_b, x_b), _ = I.advance dHdp dHdq dt_next (-.6.4) (6.4, x_f) in
  assert (near t_b 0.0);
  assert (abs_float (energy x_b -. 1.0) < 1.0e-9)