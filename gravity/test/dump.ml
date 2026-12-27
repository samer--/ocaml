(* The system writer: to_string renders a system (including a description
   with spaces) so that it round-trips through the parser, and the
   velocity helper turns momenta into velocities for the dump. *)

open Gravlib

let () =
  (* round-trip, including a desc with spaces and a comma *)
  let sys =
    (("demo", "a demo system with spaces and a comma, yes"),
     [ (1.0, 0.5, 0.25), (200.0, (1.0, 2.0), (3.0, 4.0))
     ; (0.1, 0.2, 0.3), (8.0, (0.0, 0.0), (1.5, -2.5))
     ])
  in
  assert (Gravlib.Systems.parse (Gravlib.Systems.to_string sys) = sys);

  (* velocities from mass and momentum; zero mass yields no velocity *)
  assert (Nbodysim.velocity 2.0 (4.0, 6.0) = (2.0, 3.0));
  assert (Nbodysim.velocity 0.0 (4.0, 6.0) = (0.0, 0.0));

  (* a full dump of a live state: positions plus momenta become
     positions plus velocities, and the dump parses back *)
  let masses = [ 2.0; 4.0 ] in
  let qs = [ (1.0, 1.0); (2.0, 0.0) ] in
  let ps = [ (2.0, 4.0); (8.0, 0.0) ] in
  let colours = [ (1.0, 0.0, 0.0); (0.0, 1.0, 0.0) ] in
  let bodies = List.map (fun (colour, (mass, (q, p))) ->
      (colour, (mass, q, Nbodysim.velocity mass p)))
      (List.combine colours (List.combine masses (List.combine qs ps)))
  in
  let dumped = Gravlib.Systems.parse (Gravlib.Systems.to_string (("snapshot", "dumped me"), bodies)) in
  let vels = List.map (fun (_, (_, _, v)) -> v) (snd dumped) in
  assert (vels = [ (1.0, 2.0); (2.0, 0.0) ]);
  assert (fst (fst dumped) = "snapshot");

  (* the dump filename is a timestamped, filename-safe name *)
  let s = Nbodysim.dump_name_at 0.0 in
  assert (String.length s >= 12);
  assert (String.sub s 0 4 = "dump");
  assert (not (String.contains s '/') && not (String.contains s ' '))
