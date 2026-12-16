; The sun-two-planets-moons system: 1 star, 2 planets, 1 moon, 1 spacecraft.
; (The same system as the built-in of the same name.)
;
; The file is an S-expression: the head is the system name, a 'desc'
; property gives the description, and each 'body' needs mass, pos and
; vel with an optional colour in 0..1; uncoloured bodies take successive
; palette colours.

(sun-two-planets-moons
  (desc "1 star, 2 planets, 1 moon, 1 spacecraft")
  (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 -0.02) (colour 1.0 1.0 0.5))
  (body (mass 8.0)   (pos 2.0 0.0) (vel 0.0 1.0)   (colour 0.5 0.5 1.0))
  (body (mass 8.0)   (pos -4.0 0.0) (vel 0.0 -0.7) (colour 0.5 1.0 0.5))
  (body (mass 0.001) (pos 2.1 0.0)  (vel 0.0 1.6)  (colour 1.0 0.5 0.5))
  (body (mass 0.1)   (pos 2.2 0.0)  (vel 0.0 1.4)  (colour 1.0 1.0 1.0)))