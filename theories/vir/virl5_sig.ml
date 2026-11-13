(*
 * O95 VIR L5, the MetaPRL arm: the syntax of L1' (DECLARATIONS-L5-METAPRL.md G1 + amendment A1).
 *
 * New formers, all OUTSIDE sig_ops (no new effect operation; the region operations stay L2's):
 *    ty_arrow5{t1; k; t2}            the annotated arrow, k an L1 numeral (the COUNT of lent capabilities)
 *    l5_lam1{t1; t2; x, d1. e}       l5_lam2{t1; t2; x, d1, d2. e}       abstractions lending k = 1, 2
 *    l5_fix1{t1; t2; f, x, d1. e}    l5_fix2{t1; t2; f, x, d1, d2. e}    recursive ones
 *    e_retl{a; ds}                   the lending return, ds an argument list of capability variables
 *    e_call1{t2; f; a; c1; x, c1'. e}   e_call2{t2; f; a; c1; c2; x, c1', c2'. e}   the call binders
 *    l5src_ops = l2src_ops @ [arrow5; lam1; lam2; fix1; fix2; retl; call1; call2]      sources
 *    l5run_ops = l5src_ops @ [capv]                                                    configurations
 * and L2Src <= L5Src <= L5Run.  No virl1_* .. virl4_* definition is edited (LV1).
 *)
extends Virl2_sig
extends Virl1_syntax

open Basic_tactics

declare l5_arrow5{'t1; 'k; 't2}
declare l5_lam1{'t1; 't2; x, d1. 'e}
declare l5_lam2{'t1; 't2; x, d1, d2. 'e}
declare l5_fix1{'t1; 't2; f, x, d1. 'e}
declare l5_fix2{'t1; 't2; f, x, d1, d2. 'e}
declare l5_retl{'a; 'ds}
declare l5_call1{'t2; 'f; 'a; 'c1; x, c1. 'e}
declare l5_call2{'t2; 'f; 'a; 'c1; 'c2; x, c1, c2. 'e}
(* The lending return's type (A3): internal, not in l5src_ops. *)
declare l5_lent{'t; 'k}

define unfold_arrow5_op : arrow5_op <--> operator[(l5_arrow5{it; it; it}):op]
define unfold_lam1_op : lam1_op <--> operator[(l5_lam1{it; it; x, d1. it}):op]
define unfold_lam2_op : lam2_op <--> operator[(l5_lam2{it; it; x, d1, d2. it}):op]
define unfold_fix1_op : fix1_op <--> operator[(l5_fix1{it; it; f, x, d1. it}):op]
define unfold_fix2_op : fix2_op <--> operator[(l5_fix2{it; it; f, x, d1, d2. it}):op]
define unfold_retl_op : retl_op <--> operator[(l5_retl{it; it}):op]
define unfold_call1_op : call1_op <--> operator[(l5_call1{it; it; it; it; x, c1. it}):op]
define unfold_call2_op : call2_op <--> operator[(l5_call2{it; it; it; it; it; x, c1, c2. it}):op]
define unfold_lent_op : lent_op <--> operator[(l5_lent{it; it}):op]

(* The terms, as BTerms (L1's and L4's mk_term/bind form). *)
define unfold_ty_arrow5 : ty_arrow5{'t1; 'k; 't2} <--> mk_term{arrow5_op; 't1 :: 'k :: 't2 :: nil}
define unfold_ty_lent : ty_lent{'t; 'k} <--> mk_term{lent_op; 't :: 'k :: nil}
define unfold_e_lam1 : e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]} <-->
   mk_term{lam1_op; 't1 :: 't2 :: bind{x. bind{d1. 'e['x; 'd1]}} :: nil}
define unfold_e_lam2 : e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]} <-->
   mk_term{lam2_op; 't1 :: 't2 :: bind{x. bind{d1. bind{d2. 'e['x; 'd1; 'd2]}}} :: nil}
define unfold_e_fix1 : e_fix1{'t1; 't2; f, x, d1. 'e['f; 'x; 'd1]} <-->
   mk_term{fix1_op; 't1 :: 't2 :: bind{f. bind{x. bind{d1. 'e['f; 'x; 'd1]}}} :: nil}
define unfold_e_fix2 : e_fix2{'t1; 't2; f, x, d1, d2. 'e['f; 'x; 'd1; 'd2]} <-->
   mk_term{fix2_op; 't1 :: 't2 :: bind{f. bind{x. bind{d1. bind{d2. 'e['f; 'x; 'd1; 'd2]}}}} :: nil}
define unfold_e_retl : e_retl{'a; 'ds} <--> mk_term{retl_op; 'a :: 'ds :: nil}
define unfold_e_call1 : e_call1{'t2; 'f; 'a; 'c1; x, y1. 'e['x; 'y1]} <-->
   mk_term{call1_op; 't2 :: 'f :: 'a :: 'c1 :: bind{x. bind{y1. 'e['x; 'y1]}} :: nil}
define unfold_e_call2 : e_call2{'t2; 'f; 'a; 'c1; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]} <-->
   mk_term{call2_op; 't2 :: 'f :: 'a :: 'c1 :: 'c2 :: bind{x. bind{y1. bind{y2. 'e['x; 'y1; 'y2]}}} :: nil}

define unfold_l5new_ops : l5new_ops <-->
   (arrow5_op :: lam1_op :: lam2_op :: fix1_op :: fix2_op :: retl_op :: call1_op :: call2_op :: nil)
define unfold_l5src_ops : l5src_ops <--> append{l2src_ops; l5new_ops}
define unfold_l5run_ops : l5run_ops <--> append{l5src_ops; capv_op :: nil}
define unfold_L5Src : L5Src <--> Lang{SubOp{l5src_ops}}
define unfold_L5Run : L5Run <--> Lang{SubOp{l5run_ops}}

dform l5src_df : L5Src = `"L5Src"
dform l5run_df : L5Run = `"L5Run"

interactive arrow5_op_wf {| intro [] |} : sequent { <H> >- arrow5_op in Operator }
interactive lam1_op_wf {| intro [] |} : sequent { <H> >- lam1_op in Operator }
interactive lam2_op_wf {| intro [] |} : sequent { <H> >- lam2_op in Operator }
interactive fix1_op_wf {| intro [] |} : sequent { <H> >- fix1_op in Operator }
interactive fix2_op_wf {| intro [] |} : sequent { <H> >- fix2_op in Operator }
interactive retl_op_wf {| intro [] |} : sequent { <H> >- retl_op in Operator }
interactive call1_op_wf {| intro [] |} : sequent { <H> >- call1_op in Operator }
interactive call2_op_wf {| intro [] |} : sequent { <H> >- call2_op in Operator }
interactive lent_op_wf {| intro [] |} : sequent { <H> >- lent_op in Operator }

interactive l5new_ops_wf {| intro [] |} :
   sequent { <H> >- l5new_ops in list{Operator} }

interactive l5src_ops_wf {| intro [] |} :
   sequent { <H> >- l5src_ops in list{Operator} }

interactive l5run_ops_wf {| intro [] |} :
   sequent { <H> >- l5run_ops in list{Operator} }

interactive l5src_wf {| intro [] |} :
   sequent { <H> >- L5Src Type }

interactive l5run_wf {| intro [] |} :
   sequent { <H> >- L5Run Type }

(* The inclusions, each one append. *)
interactive lang_src2_src5 :
   sequent { <H> >- L2Src subtype L5Src }

interactive lang_src5_run5 :
   sequent { <H> >- L5Src subtype L5Run }
