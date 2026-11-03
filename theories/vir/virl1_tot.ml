(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5 foundation: the
 * fix-defined functions are TOTAL functions on BTerm.  Until they are typed,
 * no statement about their results ("tc e = inl t in BTerm + unit") is a
 * proposition, so every later lemma rests on this module.
 *)
extends Virl1_typing

open Basic_tactics

(* The guard's positive control: the atom that used to be stuck is now ill-formed (inr). *)
interactive_rw aeval_prim_nil :
   ('p in Operator) -->
   aeval{a_prim{'p; args_nil}} <--> inr{it}

interactive bterm0_bterm :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 't in BTerm }

interactive vdec_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{'t} in int }

interactive vencn_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vencn{'n} in BTerm{0} }

interactive venc_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- venc{'i} in BTerm{0} }

interactive vbool_wf {| intro [] |} :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- vbool{'b} in BTerm{0} }

interactive is_num_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_num{'v} in bool }

interactive is_true_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_true{'v} in bool }

interactive is_false_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_false{'v} in bool }

interactive venc_bterm {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- venc{'i} in BTerm }

interactive vbool_bterm {| intro [] |} :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- vbool{'b} in BTerm }

interactive interp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- interp{'p; 'v1; 'v2} in BTerm + unit }

(* aeval recurses into a great-grandchild (an argument of the argument list's tail),
   so its totality is proved for a term, its children and its grandchildren at once. *)
define unfold_kids : kids{'t} <--> dest_bterm{'t; l, r. nil; d, op, st. 'st}

interactive kids_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- kids{'t} in list{BTerm} }

interactive_rw kids_var :
   ('l in nat) --> ('r in nat) -->
   kids{var{'l; 'r}} <--> nil

interactive_rw kids_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) -->
   compatible_shapes{'d; shape{'op}; 'st} -->
   kids{mk_bterm{'d; 'op; 'st}} <--> 'st

interactive aeval_wf3 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval{'t} in BTerm + unit &
      all_list{kids{'t}; c. aeval{'c} in BTerm + unit} &
      all_list{kids{'t}; c. all_list{kids{'c}; g. aeval{'g} in BTerm + unit}} }

(* Not an intro rule here: autoT would use it inside aeval_wf3's own proof. *)
interactive aeval_wf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval{'t} in BTerm + unit }
