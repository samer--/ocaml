(* The Lagrange math: L4/L5 are the exact equilateral vertices whatever
   the mass ratio, the collinear L1-L3 roots land on the classical
   small-mu values with zero residual, and the world transform maps the
   frame positions onto the reference-selected pair. *)

open Gravlib

let close a b = abs_float (a -. b) < 1.0e-9
let close_pt (a, b) (c, d) = close a c && close b d
let approx a b eps = abs_float (a -. b) < eps
let sqrt3 = sqrt 3.0

let () =
  (* L4/L5: the equilateral vertices, exact for any mass ratio *)
  let l4, l5 = Lagrange.l45 0.2 in
  assert (close_pt l4 (0.5, sqrt3 /. 2.0));
  assert (close_pt l5 (0.5, ~-.sqrt3 /. 2.0));
  let l4b, _ = Lagrange.l45 0.5 in
  assert (close_pt l4b (0.5, sqrt3 /. 2.0));

  (* collinear roots at the Earth-Moon ratio, vs the classical
     expansion through (mu/3)^(2/3): L1/L2 at 1 -+ c + c^2/3, L3 at
     -1+7mu/12 *)
  let mu = 0.012153 in
  let l1, l2, l3 = Lagrange.l123 mu in
  let cbrt_mu3 = (mu /. 3.0) ** (1.0 /. 3.0) in
  let cbrt2 = cbrt_mu3 ** 2.0 in
  assert (approx l1 (1.0 -. cbrt_mu3 +. cbrt2 /. 3.0) 1.0e-3);
  assert (approx l2 (1.0 +. cbrt_mu3 +. cbrt2 /. 3.0) 1.0e-3);
  assert (approx l3 (~-.1.0 +. (7.0 /. 12.0) *. mu) 1.0e-3);

  (* the roots genuinely balance the residual, and sit in their bands *)
  let f = Lagrange.residual mu in
  assert (abs_float (f l1) < 1.0e-6);
  assert (abs_float (f l2) < 1.0e-6);
  assert (abs_float (f l3) < 1.0e-6);
  assert (l1 > 0.0 && l1 < 0.99 && l2 > 1.01 && l2 < 3.0 && l3 < 0.0 && l3 > -1.0);

  (* world transform: sun at (10,5), planet at (12,5) *)
  let pts =
    Lagrange.points ~mode:Lagrange.All
      ~m_sun:500.0 ~q_sun:(10.0, 5.0) ~m_planet:8.0 ~q_planet:(12.0, 5.0)
  in
  let x1, _, _ = Lagrange.l123 (8.0 /. 508.0) in
  let pos name = List.assoc name pts in
  assert (approx (fst (pos "L4")) 11.0 1.0e-9);
  assert (approx (snd (pos "L4")) (5.0 +. 2.0 *. sqrt3 /. 2.0) 1.0e-9);
  assert (approx (fst (pos "L1")) (10.0 +. 2.0 *. x1) 1.0e-9);
  assert (approx (snd (pos "L1")) 5.0 1.0e-9);
  assert (List.length pts = 5);

  (* L45 mode draws only the equilateral pair *)
  let pts45 =
    Lagrange.points ~mode:Lagrange.L45
      ~m_sun:500.0 ~q_sun:(0.0, 0.0) ~m_planet:8.0 ~q_planet:(2.0, 0.0)
  in
  assert (List.length pts45 = 2);
  assert (List.for_all (fun (l, _) -> l = "L4" || l = "L5") pts45);

  (* degenerate pairs produce no points in any mode *)
  assert (Lagrange.points ~mode:Lagrange.All
            ~m_sun:500.0 ~q_sun:(0.0, 0.0) ~m_planet:8.0 ~q_planet:(0.0, 0.0) = []);
  assert (Lagrange.points ~mode:Lagrange.All
            ~m_sun:0.0 ~q_sun:(0.0, 0.0) ~m_planet:8.0 ~q_planet:(2.0, 0.0) = []);

  (* the sim pairing: focused body as sun, reference as planet, so the
     selected body stays free to pilot; without a focus, or with the
     reference focused, the reference-selected pair is used *)
  assert (Nbodysim.lagrange_pair (Some 2) 1 0 = (2, 1));
  assert (Nbodysim.lagrange_pair None 1 0 = (1, 0));
  assert (Nbodysim.lagrange_pair (Some 1) 1 0 = (1, 0))