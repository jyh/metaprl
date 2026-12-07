(* File_type_base (mllib): a write that fails inside the value.  Every
   compiled theory cache (.cmoz) is written by MakeSingletonCombo's write:
   open the file (truncating it), write the magic number and the version,
   then output_value.  When output_value raises (here a value holding a
   closure, "functional value"), the old file is already gone and an 8-byte
   header is left in its place, so the next load fails "Failed to find the
   specified format" with no fallback (two probe sessions left a theory
   cache at 8 bytes, and the next session and the next build failed that
   way).  The writer now puts the value in a sibling file and renames it
   over the old one only when it is all out: the failed save below leaves
   the old file, which still loads, and no other file.  One combo (magic 0x111, version 5) whose raw
   value is a closure for the content "bad"; each line prints the result or
   the exception, and the file's header and size on disk.  The expected
   file is the output of the code as written, never typed. *)
open File_base_type
type raw = Good of string | Bad of (unit -> string)
module I = struct
  type select = unit
  type nonrec raw = raw
  type cooked = string
  type arg = unit
  let select = ()
  let suffix = "t"
  let magics = [ 0x111 ]
  let versions = [ 5 ]
  let disabled = ref false
  let marshal () c = if c = "bad" then Bad (fun () -> c) else Good c
  let unmarshal () = function Good s -> s | Bad f -> f ()
end
module T = struct type select = unit type cooked = string type arg = unit end
module C = File_type_base.MakeSingletonCombo (I)
module FB = File_type_base.MakeFileBase (T) (C)

let root = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "test_file_type_base_write_%d" (Unix.getpid ()))
let path = Filename.concat root "m.t"
let disk () =
  if not (Sys.file_exists path) then "(none)" else
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let r = try let m = input_binary_int ic in let v = input_binary_int ic in Printf.sprintf "magic 0x%x version %d, %d bytes" m v n with End_of_file -> Printf.sprintf "short, %d bytes" n in
  close_in ic; r
let others () =
  match List.filter (fun f -> f <> "m.t") (Array.to_list (Sys.readdir root)) with
  | [] -> ""
  | l -> "; other files: " ^ String.concat " " (List.sort compare l)
let attempt what f =
  let r =
    try f () with
    | Failure s ->
        let first = List.hd (String.split_on_char '\n' s) in
        "raised Failure: " ^ first
    | Invalid_argument s -> "raised Invalid_argument: " ^ s
    | Sys_error s -> "raised Sys_error: " ^ s
  in
  Printf.printf "%-42s %-48s on disk: %s%s\n" what r (disk ()) (others ())
let load base () = FB.info base (FB.find_file base () "m" () AnySuffix)

let () =
  Unix.mkdir root 0o755;
  let base = FB.create [ root ] in
  let i = FB.create_info base "hello" () root "m" in
  attempt "save \"hello\"" (fun () -> FB.save base () i AnySuffix; "saved");
  attempt "find_file" (load base);
  FB.set_info base i "bad";
  attempt "save a value output_value refuses" (fun () -> FB.save base () i AnySuffix; "saved");
  attempt "find_file after the failed save" (load base);
  FB.set_info base i "again";
  attempt "save \"again\"" (fun () -> FB.save base () i AnySuffix; "saved");
  attempt "find_file" (load base);
  Array.iter (fun f -> Sys.remove (Filename.concat root f)) (Sys.readdir root);
  Unix.rmdir root
