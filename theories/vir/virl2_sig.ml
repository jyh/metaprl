(*
 * O95 VIR L2, the MetaPRL arm: the signature Sigma2 of OBJECT-L2 s1 and the
 * two L2 languages (declarations: DECLARATIONS-L2-METAPRL.md D0).
 *
 * Sigma2 is a NEW signature value over L1's (B, P, O) parameterisation; no
 * virl1_* definition is edited.
 *    B2 = int, bool, unit, cap        (cap is the one linear base type)
 *    P2 = P1                          (no pure operator takes or returns cap)
 *    O2 = alloc, load, store, free    (the region operations)
 * An L2 operation is L1's effect binder e_eff{ty; o; args; x. e} with o in O2.
 * The constants () and the runtime capability <p> (one child, an L1 numeral
 * for p) are operators OUTSIDE sig_ops{sig2}:
 *    L2Src = Lang{SubOp{sig_ops{sig2} @ [unit_val]}}            source programs
 *    L2Run = Lang{SubOp{sig_ops{sig2} @ [unit_val; capv]}}      configurations
 * and L1Lang{sig1} <= L1Lang{sig2} <= L2Src <= L2Run.
 *)
extends Virl1_sig
extends Itt_list_set

open Basic_tactics

(* The two new base types. *)
declare l2_unit
declare l2_cap

(* The region operations (operator codes of O2). *)
declare l2_alloc
declare l2_load
declare l2_store
declare l2_free

(* The constant () and the runtime capability <p>. *)
declare l2_unit_val
declare l2_capv{'p}

define unfold_unit_op : unit_op <--> operator[(l2_unit):op]
define unfold_cap_op : cap_op <--> operator[(l2_cap):op]
define unfold_alloc_op : alloc_op <--> operator[(l2_alloc):op]
define unfold_load_op : load_op <--> operator[(l2_load):op]
define unfold_store_op : store_op <--> operator[(l2_store):op]
define unfold_free_op : free_op <--> operator[(l2_free):op]
define unfold_unit_val_op : unit_val_op <--> operator[(l2_unit_val):op]
define unfold_capv_op : capv_op <--> operator[(l2_capv{it}):op]

(* Sigma2.  P is written out as sig1's (P2 = P1). *)
define unfold_sig2 : sig2 <-->
   ((int_op :: bool_op :: unit_op :: cap_op :: nil),
    ((add_op :: sub_op :: mul_op :: lt_op :: le_op :: eq_op :: and_op :: or_op :: not_op :: nil),
     (alloc_op :: load_op :: store_op :: free_op :: nil)))

(* The source language (no runtime capability) and the configurations' language. *)
define unfold_l2src_ops : l2src_ops <--> append{sig_ops{sig2}; unit_val_op :: nil}
(* = append{sig_ops{sig2}; unit_val_op :: capv_op :: nil} (D0's form) by append_assoc; written on l2src_ops so the
   inclusion L2Src <= L2Run is one append. *)
define unfold_l2run_ops : l2run_ops <--> append{l2src_ops; capv_op :: nil}
define unfold_L2Src : L2Src <--> Lang{SubOp{l2src_ops}}
define unfold_L2Run : L2Run <--> Lang{SubOp{l2run_ops}}

dform sig2_df : sig2 = `"Sigma2"
dform l2src_df : L2Src = `"L2Src"
dform l2run_df : L2Run = `"L2Run"

interactive unit_op_wf {| intro [] |} : sequent { <H> >- unit_op in Operator }
interactive cap_op_wf {| intro [] |} : sequent { <H> >- cap_op in Operator }
interactive alloc_op_wf {| intro [] |} : sequent { <H> >- alloc_op in Operator }
interactive load_op_wf {| intro [] |} : sequent { <H> >- load_op in Operator }
interactive store_op_wf {| intro [] |} : sequent { <H> >- store_op in Operator }
interactive free_op_wf {| intro [] |} : sequent { <H> >- free_op in Operator }
interactive unit_val_op_wf {| intro [] |} : sequent { <H> >- unit_val_op in Operator }
interactive capv_op_wf {| intro [] |} : sequent { <H> >- capv_op in Operator }

interactive sig2_wf {| intro [] |} :
   sequent { <H> >- sig2 in Sig }

interactive l2src_ops_wf {| intro [] |} :
   sequent { <H> >- l2src_ops in list{Operator} }

interactive l2run_ops_wf {| intro [] |} :
   sequent { <H> >- l2run_ops in list{Operator} }

interactive l2src_wf {| intro [] |} :
   sequent { <H> >- L2Src Type }

interactive l2run_wf {| intro [] |} :
   sequent { <H> >- L2Run Type }

(* The inclusions.  Each is a sub-list of operators, so the languages nest (lang_monotone). *)
interactive lang_sig1_sig2 :
   sequent { <H> >- L1Lang{sig1} subtype L1Lang{sig2} }

interactive lang_sig2_src :
   sequent { <H> >- L1Lang{sig2} subtype L2Src }

interactive lang_src_run :
   sequent { <H> >- L2Src subtype L2Run }
