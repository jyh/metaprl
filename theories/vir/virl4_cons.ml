(*
 * O95 VIR L4, the MetaPRL arm: CE (F9, read in DECLARATIONS F16 and its amendment): on a term of L2Run (L2's own
 * configuration language: no par, lock operation or lockv anywhere), L4's step is L2's step with the lock table carried,
 * its fault is L2's fault, and tc4 is tc2.
 *)
extends Virl4_rules

open Basic_tactics

(* The L4-only operators. *)
define unfold_is_l4op : is_l4op{'op} <-->
   bor{is_same_op{'op; par_op}; bor{is_same_op{'op; lockv_op}; is_lockop{'op}}}

interactive is_l4op_wf {| intro [] |} :
   [wf] sequent { <H> >- 'op in Operator } -->
   sequent { <H> >- is_l4op{'op} in bool }

(* No operator of L2Run is an L4-only one. *)
interactive l2run_not_l4 :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_l4op{'op} = bfalse in bool }

(* aeval4 differs from aeval2 at a lockv head only. *)
interactive aeval4_l2 :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- aeval4{'t} ~ aeval2{'t} }
