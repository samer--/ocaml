open Gravlib

let now = Unix.gettimeofday

let dump_name () =
  let t = Unix.localtime (now ()) in
  Printf.sprintf "dump%04d-%02d-%02dT%02d:%02d:%02d.sexp"
    (t.tm_year + 1900) (t.tm_mon + 1) t.tm_mday t.tm_hour t.tm_min t.tm_sec

let load_system path =
  let contents =
    Format.printf "Loading system from %s..." path;
    let ic = open_in path in
    let s = really_input_string ic (in_channel_length ic) in
    close_in ic; s
  in
  let (name, desc), bodies = Systems.parse contents in
  (bodies, ((if name = "" then Filename.basename path else name), desc))

let save_dump dump_dir name contents =
  let path = Filename.concat dump_dir name in
  try
    let oc = open_out path in
    output_string oc contents;
    close_out oc;
    Format.printf "Dumped state to %s\n%!" path
  with Sys_error m ->
    Format.eprintf "Error dumping to %s: %s\n%!" path m

let sleep_until target =
  let rec delay t =
    try ignore (Unix.select [] [] [] t)
    with Unix.Unix_error(Unix.EINTR, _, _) ->
      let remaining = target -. now () in
      if remaining > 0.0 then delay remaining
  in
  let remaining = target -. now () in
  if remaining > 0.0 then delay remaining
