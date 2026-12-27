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

You need an OCaml with packages lablgtk3, cairo2 and cmdliner.
You might also need an X11 server unless you have a Gtk built for Mac OS using the native
graphics system. The optional web build also needs Melange (tested with
`melange.5.1.0-414` on OCaml 4.14 and Dune 3.20; Melange 6+ currently conflicts
with `core_bench` on OCaml 4.14 because they require incompatible `ppxlib`
versions). You can do `opam install . --deps-only` to install OCaml
dependencies.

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
Lagrange points of the current reference and selected bodies (the five points
of the circular-restricted approximation); the pair is latched, so you can
then select another body and pilot it into the points, and 'L' hides them.
Press 'd' to write the current positions and velocities to a timestamped
system file in --dump-dir (default: the current directory).
Scroll the wheel or drag with two fingers to zoom the view.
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

## Running in a web browser (GTK Broadway)

The native GTK3 application can be displayed in a web browser without
recompiling, using GTK's Broadway backend. This requires `broadwayd` (usually
provided by the `libgtk-3-bin` package on Debian/Ubuntu) and a GTK3 build that
includes the Broadway backend.

Run `make broadway` (or `scripts/broadway.sh --system sun-planet-moons`) and
open <http://127.0.0.1:8085/>. Arguments after the script name are passed to
`gravity`; `BROADWAY_DISPLAY` and `BROADWAY_PORT` can override the display
number (`:5`) and port (`8085`).

This is a server-backed display rather than a static web page: `broadwayd`
relays the GTK window over a local connection, and `--system-file`/`d` dumps
read and write files on the machine running the application. The launcher
binds to `127.0.0.1` and has no authentication or TLS; use it locally unless
you put it behind an appropriate proxy.

## Running as a static web page (Melange)

The simulation core and drawing are compiled to JavaScript with Melange and
rendered on an HTML canvas, while the native GTK build remains available from
the same code. Run

    make web-serve

to build the web assets (`dune build @web`) and serve them at
<http://127.0.0.1:8000/web/>. The generated static site is in
`_build/default/web/dist` (entry point `web/index.html`); that directory can be
copied to any static web host.

The command-line options can be passed as URL query parameters, for example:

    /web/?system=three-body&integrator=sym4&fps=50&softness=0.002
    /web/?system-file=my-system.sexp

`system-file` is fetched from a URL relative to the server root, so the file must be
available from the static site. The keyboard
and mouse controls are the same as in the native application; pressing `d`
downloads the current state as a timestamped system file instead of writing to
`--dump-dir`.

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
   - System file format extensions:
        - Special velocities (circular, escape) and positions (lagrange points)
        - Named colours
        - Procedural generation of bodies
        - Initial conditions for view (eg simulated key presses)
        - Multiple systems per file, select by name
        - System directory: load all files, select by system name
