(* Order of accuracy of the symplectic integrators on a harmonic
   oscillator, q'' + q = 0 with q(0) = (1,0), p(0) = (0,1), unit period
   2 pi. At the same step size the 6th order Yoshida method must keep the
   energy error far below the 2nd order leapfrog. *)

open Gravlib

let () =
  let module V = Algebra.Float2D in
  let module O = Algebra.VectorOps (V) in
  let module S2 = Integrators.Symplectic (Integrators.Sym2) in
  let module S6 = Integrators.Symplectic (Integrators.Sym6) in
  let open O in
  let dHdp (_, p) = p in
  let dHdq (q, _) = q in
  let energy (q, p) = 0.5 *. (q <*> q) +. 0.5 *. (p <*> p) in
  let run (module I : Integrators.INTEGRATOR) dt n =
    let module I = I (V) in
    let _, st =
      List.fold_left
        (fun (t, st) _ -> I.step dHdp dHdq dt (t, st))
        (0.0, ((1.0, 0.0), (0.0, 1.0)))
        (List.init n Fun.id)
    in
    energy st
  in
  let dt = 0.2 and n = 32 in
  let e2 = abs_float (run (module S2) dt n -. 1.0) in
  let e6 = abs_float (run (module S6) dt n -. 1.0) in
  (* e2 is O(dt^2) while e6 is O(dt^6), so demand a clean gap; e2 itself
     can pass near a zero of its phase-dependent oscillation, so only
     bound it loosely *)
  assert (e6 < e2 /. 20.0);
  assert (e6 < 1.0e-3);
  assert (e2 < 5.0e-2)
