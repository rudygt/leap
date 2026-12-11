#!/usr/bin/env python3
"""Instrument Aeneas's `simplify_array_slice_update` for the census REPRODUCE.md §5 requires at each re-pin.

Usage: census-array-slice-update.py PureMicroPassesGeneral.ml

The patch is print-only. At each firing of the pass (`try_simplify`), it prints to stderr the function and the head
of every monadic `let` between the `index_mut` and the backward call: the binds the rewrite moves the bounds check
or the write across. Build Aeneas at the pinned revision with `AENEAS_VERSION` set to it, run translate.sh with
`AENEAS` pointing at the build, and collect the `[census]` lines.
"""
import sys

p = sys.argv[1]; s = open(p).read()
old = """    (* Update *)
    let back_call, updated, next = update FVarId.Set.empty e2 in"""
new = """    (* Census: the monadic binds between [index_mut] and the backward call, which the rewrite may move the bounds
       check or the write across. *)
    let rec census (e : texpr) (acc : string list) : string list option =
      match e.e with
      | Let (m, _, bound, next') -> (
          match is_call_to_back bound with
          | Some _ -> Some (List.rev acc)
          | None ->
              let head, _ = destruct_apps bound in
              census next' (if m then texpr_to_string ctx head :: acc else acc))
      | App (_, arg) -> (
          match is_call_to_back arg with Some _ -> Some (List.rev acc) | None -> None)
      | _ -> None
    in
    (match census e2 [] with
    | Some binds ->
        prerr_endline
          ("[census] " ^ PrintPure.name_to_string (trans_ctx_to_pure_fmt_env ctx.trans_ctx) def.item_meta.name ^ " binds="
          ^ string_of_int (List.length binds) ^ " [" ^ String.concat " ; " binds ^ "]")
    | None -> ());
    (* Update *)
    let back_call, updated, next = update FVarId.Set.empty e2 in"""
assert s.count(old) == 1, "anchor"
open(p, "w").write(s.replace(old, new))
