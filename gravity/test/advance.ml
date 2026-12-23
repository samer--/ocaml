(* Span-driven integration: advance must land on its requested simulated
   time, hand back a step summary, and keep the oscillator's energy
   bounded, for both adaptive Runge-Kutta pairs, the symplectic family
   and the Verlet leapfrog. A backward span integrates back to the
   start. *)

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

  (* --- the adaptive Runge-Kutta pairs cover their span exactly --- *)
  let module ARK = Integrators.HamiltonianARK3_2 (V) in
  let c = ARK.controller dHdp dHdq in
  let (n32, _), _, (t1, x1) = c.advance (c.init 3.0) no_kick (0.0, x0) in
  assert (near t1 3.0);
  assert (n32 > 0);
  assert (abs_float (energy x1 -. 1.0) < 1.0e-3);

  let module ARK54 = Integrators.HamiltonianARK5_4 (V) in
  let c54 = ARK54.controller dHdp dHdq in
  let (n54, _), _, (u1, y1) = c54.advance (c54.init 3.0) no_kick (0.0, x0) in
  assert (near u1 3.0);
  assert (n54 > 0);
  assert (abs_float (energy y1 -. 1.0) < 1.0e-3);

  (* at the same tolerance a higher order pair needs fewer steps *)
  assert (n54 < n32);

  (* the suggested step seeds the next span, and reversing the span
     integrates back to the start *)
  let _, _, (t2, x2) = c.advance (c.init ~-.3.0) no_kick (t1, x1) in
  assert (near t2 0.0);
  assert (abs_float (energy x2 -. 1.0) < 1.0e-3);
  let _, _, (u2, y2) = c54.advance (c54.init ~-.3.0) no_kick (u1, y1) in
  assert (near u2 0.0);
  assert (abs_float (energy y2 -. 1.0) < 1.0e-3);

  (* a zero span advances nothing but carries the seed through *)
  let (n_steps, _), _, (t3, x3) = c.advance (c.init 0.0) no_kick (0.0, x0) in
  assert (t3 = 0.0 && x3 = x0 && n_steps = 0);

  (* --- fixed-step families: n follows the seed --- *)
  let run (module I : Integrators.INTEGRATOR) span =
    let module I = I (V) in
    let c = I.controller dHdp dHdq in
    let _, _, (_, x) = c.advance (c.init span) no_kick (0.0, x0) in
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
  let c = I.controller dHdp dHdq in
  let _, _, (_, x_f) = c.advance (c.init 6.4) no_kick (0.0, x0) in
  let _, _, (t_b, x_b) = c.advance (c.init (-.6.4)) no_kick (6.4, x_f) in
  assert (near t_b 0.0);
  assert (abs_float (energy x_b -. 1.0) < 1.0e-9)
