(* Built-in systems and integrators shared by the native and web front ends. *)

open Algebra.Float2D
open Integrators

(* Colours are (r, g, b) triples in 0..1. *)

let red    = (1.0, 0.5, 0.5)
let yellow = (1.0, 1.0, 0.5)
let green  = (0.5, 1.0, 0.5)
let blue   = (0.5, 0.5, 1.0)
let white  = (1.0, 1.0, 1.0)

(* ---- Predefined systems ----
   Each system is a list of (colour, (mass, position, velocity)) tuples.
   Positions and velocities are 2D vectors. *)

let zeroV = (0.0, 0.0)
let unit1 = (1.0, 0.0)
let unit2 = (0.0, 1.0)

let systems =
  [ ("sun-two-planets",    "1 star, 2 planets"),
    [ yellow, (500., zeroV          , zeroV)
    ; blue,   (10. , unit1          ,  1.0 *> unit2)
    ; red,    (0.1 , negV (unit1)   , -1.0 *> unit2)
    ]
  ; ("sun-contra-planets", "1 star, 3 planets (one retrograde)"),
    [ yellow, (500.0, zeroV         , -0.15 *> unit2)
    ; blue,   (50.0 ,  1.00 *> unit1,  1.10 *> unit2)
    ; red,    (20.0 , -1.00 *> unit1,  1.00 *> unit2)
    ; green,  (20.0 , -1.50 *> unit1,  1.00 *> unit2)
    ]
  ; ("sun-planet-moons",   "1 star, 1 planet, 2 moons"),
    [ yellow, (500.0, zeroV           , -0.02 *> unit2)
    ; blue,   (  8.0,  2.00 *> unit1  ,  1.00 *> unit2)
    ; red,    (  0.1,  2.10 *> unit1  ,  1.60 *> unit2)
    ; white,  (  0.5,  2.20 *> unit1  ,  1.40 *> unit2)
    ]
  ; ("sun-two-planets-moons",   "1 star, 2 planets, 1 moon, 1 spacecraft"),
    [ yellow, (500.0, zeroV           , -0.02 *> unit2)
    ; blue,   (  8.0,  2.00 *> unit1  ,  1.00 *> unit2)
    ; green,  (  8.0, -4.00 *> unit1  , -0.70 *> unit2)
    ; red,    (0.001,  2.10 *> unit1  ,  1.60 *> unit2)
    ; white,  (  0.1,  2.20 *> unit1  ,  1.40 *> unit2)
    ]
  ; ("binary-suns",        "2 stars in tight orbit, 2 planets"),
    [ yellow, (300.,   0.08  *> unit1, -2.0 *> unit2)
    ; blue,   (300., (-0.08) *> unit1,  2.0 *> unit2)
    ; green,  ( 10.,  unit1          ,  1.5 *> unit2)
    ; red,    (  0.1, negV (unit1)   , -1.5 *> unit2)
    ]
  ; ("three-body",         "Stable figure-8 three-body orbit"),
    (* Stable figure-8 three-body orbit
       https://joemcewen.github.io/_pages/codes/3body/
       https://arxiv.org/abs/math/0011268 *)
    (let a, b, v = (0.97000436, 0.24308753, (0.46620368, 0.4323657)) in
    [ yellow, (256., (-.a,   b), negV v)
    ; green,  (256., (  a, -.b), negV v)
    ; red,    (256., zeroV     , 2. *> v)
    ])
  ]

(* ---- Integrators ---- *)

let integrators : ((module INTEGRATOR) * (string * string)) list =
  [ (module HamiltonianRK4),        ("rk4",    "Runge-Kutta 4th order (not symplectic)")
  ; (module HamiltonianARK3_2),     ("ark32",  "Runge-Kutta 3rd order (not symplectic)")
  ; (module HamiltonianARK5_4),     ("ark54",  "Runge-Kutta 5th order (not symplectic)")
  ; (module HamiltonianVerlet),     ("verlet", "Hamiltonian Verlet (symplectic, 2nd order)")
  ; (module Symplectic (Sym2)),     ("sym2",   "Symplectic 2nd order (Yoshida)")
  ; (module Symplectic (Sym3)),     ("sym3",   "Symplectic 3rd order (Yoshida)")
  ; (module Symplectic (Sym4)),     ("sym4",   "Symplectic 4th order (Yoshida)")
  ; (module Symplectic (Sym6)),     ("sym6",   "Symplectic 6th order (Yoshida)")
  ]


let find_system name =
  List.find_opt (fun ((n, _), _) -> n = name) systems

let find_integrator name =
  List.find_opt (fun (_, (n, _)) -> n = name) integrators

let default_system = List.nth systems 2
let default_integrator = List.nth (List.map (fun (_, (n, _)) -> n) integrators) 4
