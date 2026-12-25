# Gravitational motion simulator

This program simulates the motion of massive objects under gravitational interaction --
stars, planets and moons if you like.

This code was written around December 2016 but I'm only just putting it in a github repo.

The ideas behind this implementation are:

- Express the dynamics in terms of a Hamiltonian, ie an energy function that includes
  the gravitation potential energies and the kinetic energies.

- Derive the equations of motion by differentiation of the Hamiltonian

- Do the differentation *symbolically* - ie, the Hamiltonian is expressed as a symbolic
  formula and the equations of motion are symbolic equations which only have to be derived
  once. After that, we just evaluate the symbolic expression with numerical substitions
  for the variables.

- Parameterise Hamiltonian computation by a module representing the vector space in which
  the computations are done. These can be normal numerical vectors (ie lists of numbers),
  or symbolic vectors (lists of symbolic expressions).

- Integrate the equations of motion using a 4th order Runge-Kutta integrator. This is an
  ok integrator, but it does not conserve energy, so the system can run away. What we need
  is a *symplectic* integrator that conserves energy, but I haven't got round to doing that.

## Prequisites

You need an OCaml with packages graphics, lablgtk2, cairo2 and cairo2-gtk.
You might also need an X11 server unless you have a Gtk built for Mac OS using the native 
graphics system. You can do `opam install . --deps-only` to install OCaml dependencies.

## Building

Type `make` and pray.

## Running

The `gravity` command takes an integer to select one of the predefined systems and two
floating point numbers representing the time step for integration and a small number
which removes the singularity at the bottom of the gravitational potential well - that is
instead of diverging towards minus infinity as the distance goes to zero, the potential
transitions to a quadratic energy well. For example
```
./gravity --system sun-planet-moons --softness=0.005
```
will run a system with one sun, one planet, and two satellites of the planet.
You can press 'Q' to exit.  You can use 's' to select different bodies, and the
arrow keys to control and apply thrust to the selected body.  Click a body to
select it, or shift-click to choose the reference body.  Press 'l' to show the
Lagrange points of the reference body as the planet around the focused body as
the sun (off, the equilateral L4/L5 pair, or all five points of the
circular-restricted approximation), so the selected body stays free to pilot.
Without a focus the reference and selected bodies are the pair.  Scroll the
wheel or drag with two fingers to zoom the view.
There are many other keyboard commands, which you can see by pressing 'h'. 

The available systems are:

    sun-two-planets — 1 star, 2 planets
    sun-contra-planets — 1 star, 3 planets (one retrograde)
    sun-planet-moons — 1 star, 1 planet, 1 moon, 1 spacecraft
    binary-suns — 2 stars in tight orbit, 2 planets
    three-body — Stable figure-8 three-body orbit

You can also load a system from a file with `--system-file PATH`. The file is
an S-expression whose head is the system name and whose items are properties:
`desc` sets the description, and each `body` needs `mass`, `pos`, `vel` and
`colour`. For example:

    (demo
      (desc "a small binary system")
      (body (mass 500.0) (pos 0.0 0.0) (vel 0.0 1.0))
      (body (mass 200.0) (pos -3.0 0.0) (vel 0.0 -1.0) (colour 1.0 0.4 0.4)))

A complete example is checked in as `examples/sun-two-planets-moons.sexp`
(the same system as the built-in of that name).

## Running from OCaml command line

You might be able to get this working from an interactive top level, eg `ocaml`
or `utop`. I've included my `.ocamlinit` file to give you a hint as to how to
set it up, but you will have to edit it.

## To do

   - Key to reload entire system from system file
   - Colour assignment to facilitate large clouds
   - Named bodies, print selected and reference in status line
   - Include thrust force in integration as extra dH/dq term 
   - Alternative norm for error estimation in adaptive RK 
        - position errors measured relative to nearest bodies, to fix close passes
        - energy error: prevent gain/loss of overall system error
   - key to dump current state to system file
   - show Lagrange points of reference and selected body
   - System file format extensions:
        - Special velocities (circular, escape) and positions (lagrange points)
        - Named colours
        - Procedural generation of bodies
        - Initial conditions for view (eg simulated key presses)
        - Multiple systems per file, select by name
        - System directory: load all files, select by system name
