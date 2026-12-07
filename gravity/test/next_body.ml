(* Unit tests for Nbodysim.next_body: advancing a selected body index
   through the bodies, wrapping at the end. *)

let nb = Gravlib.Nbodysim.next_body

let () =
  (* advance within range *)
  assert (nb 5 0 = 1);
  assert (nb 5 3 = 4);
  (* wrap at the last body *)
  assert (nb 5 4 = 0);
  (* single body stays put *)
  assert (nb 1 0 = 0);
  (* zero-index wrap from the first body back to the last *)
  assert (nb 3 2 = 0)