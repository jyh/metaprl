(*
 * O95 VIR L4, the MetaPRL arm: the signature Sigma4 of OBJECT-L4 (inputs
 * section 2) and the two L4 languages (declarations: DECLARATIONS-L4-METAPRL.md
 * F0, F1).
 *
 * Sigma4 is a NEW signature value; no virl1_*, virl2_* or virl3_* definition is
 * edited.
 *    B4 = B2 @ [lock]                  (lock is NON-linear; cap stays linear)
 *    P4 = P1
 *    O4 = O2 @ [newlock; acquire; release]
 * newlock, acquire and release are L1's effect binder e_eff{ty; o; args; x. e}
 * with o in O4 (no new expression former for them).  par is a new expression
 * former, and it BINDS (F1, L4-E1): par{t1; t2; e1; e2; x1, x2. e}, the two
 * binder types carried as let carries one.  It and the runtime lock
 * <l> (one child, an L1 numeral) are operators OUTSIDE sig_ops{sig4}.  The
 * languages are written as APPENDS on L2's lists, so each inclusion is one
 * append; as SETS of operators they are F1's:
 *    l4src_ops = l2src_ops @ [lock; newlock; acquire; release; par]
 *              = sig_ops{sig4} @ [unit_val; par] as sets          sources
 *    l4run_ops = l4src_ops @ [capv; lockv]                       configurations
 * and L2Src <= L4Src <= L4Run.  L2Run <= L4Run (capv is on the right of
 * l2run_ops) is owed where CE needs it, not here.
 *)
extends Virl2_sig

open Basic_tactics

(* The new base type. *)
declare l4_lock

(* The lock operations (operator codes of O4 beyond O2). *)
declare l4_newlock
declare l4_acquire
declare l4_release

(* The runtime lock <l>, and par. *)
declare l4_lockv{'l}
declare l4_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e}

define unfold_lock_op : lock_op <--> operator[(l4_lock):op]
define unfold_newlock_op : newlock_op <--> operator[(l4_newlock):op]
define unfold_acquire_op : acquire_op <--> operator[(l4_acquire):op]
define unfold_release_op : release_op <--> operator[(l4_release):op]
define unfold_lockv_op : lockv_op <--> operator[(l4_lockv{it}):op]
define unfold_par_op : par_op <--> operator[(l4_par{it; it; it; it; x1, x2. it}):op]

(* Sigma4.  P is written out as sig1's (P4 = P1). *)
define unfold_sig4 : sig4 <-->
   ((int_op :: bool_op :: unit_op :: cap_op :: lock_op :: nil),
    ((add_op :: sub_op :: mul_op :: lt_op :: le_op :: eq_op :: and_op :: or_op :: not_op :: nil),
     (alloc_op :: load_op :: store_op :: free_op :: newlock_op :: acquire_op :: release_op :: nil)))

define unfold_l4src_ops : l4src_ops <--> append{l2src_ops; lock_op :: newlock_op :: acquire_op :: release_op :: par_op :: nil}
define unfold_l4run_ops : l4run_ops <--> append{l4src_ops; capv_op :: lockv_op :: nil}
define unfold_L4Src : L4Src <--> Lang{SubOp{l4src_ops}}
define unfold_L4Run : L4Run <--> Lang{SubOp{l4run_ops}}

dform sig4_df : sig4 = `"Sigma4"
dform l4src_df : L4Src = `"L4Src"
dform l4run_df : L4Run = `"L4Run"

interactive lock_op_wf {| intro [] |} : sequent { <H> >- lock_op in Operator }
interactive newlock_op_wf {| intro [] |} : sequent { <H> >- newlock_op in Operator }
interactive acquire_op_wf {| intro [] |} : sequent { <H> >- acquire_op in Operator }
interactive release_op_wf {| intro [] |} : sequent { <H> >- release_op in Operator }
interactive lockv_op_wf {| intro [] |} : sequent { <H> >- lockv_op in Operator }
interactive par_op_wf {| intro [] |} : sequent { <H> >- par_op in Operator }

interactive sig4_wf {| intro [] |} :
   sequent { <H> >- sig4 in Sig }

interactive l4src_ops_wf {| intro [] |} :
   sequent { <H> >- l4src_ops in list{Operator} }

interactive l4run_ops_wf {| intro [] |} :
   sequent { <H> >- l4run_ops in list{Operator} }

interactive l4src_wf {| intro [] |} :
   sequent { <H> >- L4Src Type }

interactive l4run_wf {| intro [] |} :
   sequent { <H> >- L4Run Type }

(* The inclusions, each one append (lang_monotone with mem_append_left). *)
interactive lang_src2_src4 :
   sequent { <H> >- L2Src subtype L4Src }

interactive lang_src4_run4 :
   sequent { <H> >- L4Src subtype L4Run }
