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
