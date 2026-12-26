(* Lagrange points of the circular restricted three-body problem,
   applied instantaneously to a massive central body ('sun') and an
   orbiting body ('planet'): the co-rotating frame is centred on the sun
   with its x axis toward the planet, scaled by their separation R.
   L4 and L5 are the exact equilateral vertices, at (1/2, +-sqrt(3)/2)
   whatever the mass ratio; the collinear points L1-L3 are the roots of
   the acceleration-balance residual, which is strictly increasing on
   each of the brackets (0,1), (1,3) and (-1,0), and so are located by
   plain bisection.

   The approximation is exact only for circular orbits, where the
   points rotate rigidly with the line of centres; for eccentric orbits
   they drift with the true anomaly. *)

open Algebra.VectorOps (Algebra.Float2D)

(* which points to compute: the equilateral pair only, or all five *)
type mode = L45 | All

(* L4 and L5 in the frame: the two equilateral vertices. They are
   independent of the mass ratio at this origin. *)
let l4, l5 = let b = 0.5 *. sqrt 3.0 in (0.5, b), (0.5, ~-.b)

(* The collinear residual in the synodic frame; a point at distance x
   from the sun balances centrifugal acceleration against the pull of
   both bodies. Strictly increasing on each bracket below, so a
   bracketed sign change locates the unique root. *)
let residual mu x =
  let g z = z /. (abs_float z ** 3.0) in
  (x -. mu) -. (1.0 -. mu) *. g x -. mu *. g (x -. 1.0)

let bisect f lo hi =
  let rec go lo hi =
    let mid = 0.5 *. (lo +. hi) in
    if hi -. lo < 1.0e-9 then mid
    else if f mid > 0.0 then go lo mid
    else go mid hi
  in
  go lo hi

(* L1 (between the bodies), L2 (beyond the planet) and L3
   (beyond the sun) on the x axis of the frame. *)
let l123 mu = let f = bisect (residual mu) in (f 0. 1., f 1. 3., f (-1.) 0.)
let rotate90 (x, y) = ~-.y, x

(* Labelled world positions of the mode's points, or [] when the pair
   degenerates (zero separation or a non-positive mass). *)
let points ~mode ~m_sun ~q_sun ~m_planet ~q_planet =
  if m_sun <= 0.0 || m_planet <= 0.0 then []
  else
    let d = q_planet <-> q_sun in
    let r = sqrt (d <*> d) in
    if r <= 0.0 then []
    else
      let u = d </ r in
      let v = rotate90 u in
      let at (a, b) = q_sun <+> r *> (a *> u <+> b *> v) in
      let eq = [ ("L4", at l4); ("L5", at l5) ] in
      match mode with
      | L45 -> eq
      | All ->
        let x1, x2, x3 = l123 (m_planet /. (m_sun +. m_planet)) in
        [ ("L1", at (x1, 0.0)); ("L2", at (x2, 0.0)); ("L3", at (x3, 0.0)) ] @ eq
