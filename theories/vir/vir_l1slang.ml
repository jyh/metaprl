(*
 * O95 VIR SLang (amend-20), the MetaPRL arm, L1 STAGE: OBJECT-L1's sorted signature ssig1, and L1SLang{s} = SLang{ssig1; 2; s}.
 * Every sort literal of the arm lives in this module (SL3). The table and departures D-S5..D-S7: tools l2/slang/DESIGN.md.
 * SORT MAP (nat, D-S2):
 *   0 type · 1 numeral · 2 atom (= the variable sort vs: wfs{0} accepts a variable) · 3 expression · 4 effect operator
 *   5 unary pure operator · 6 binary pure operator · 7 argument list of length 0 · 8 of length 1 · 9 of length 2
 *   10 argument list of any length
 * Entries are picked BY OPERATOR (never through isNum / is_tyterm / wfs). Sort 4 has no entry: sig_o{sig1} is nil.
 *)
extends Vir_slang
extends Virl1_induct

open Basic_tactics

doc terms

define unfold_ssig1 : ssig1 <-->
   (int_op, (0, nil)) ::
   (bool_op, (0, nil)) ::
   (arrow_op, (0, ((0, 0) :: (0, 0) :: nil))) ::
   (num_z_op, (1, nil)) ::
   (num_b0_op, (1, ((0, 1) :: nil))) ::
   (num_b1_op, (1, ((0, 1) :: nil))) ::
   (num_neg_op, (1, ((0, 1) :: nil))) ::
   (num_z_op, (2, nil)) ::
   (num_b0_op, (2, ((0, 1) :: nil))) ::
   (num_b1_op, (2, ((0, 1) :: nil))) ::
   (num_neg_op, (2, ((0, 1) :: nil))) ::
   (true_op, (2, nil)) ::
   (false_op, (2, nil)) ::
   (prim_op, (2, ((0, 5) :: (0, 8) :: nil))) ::
   (prim_op, (2, ((0, 6) :: (0, 9) :: nil))) ::
   (lam_op, (2, ((0, 0) :: (1, 3) :: nil))) ::
   (fix_op, (2, ((0, 0) :: (0, 0) :: (2, 3) :: nil))) ::
   (not_op, (5, nil)) ::
   (add_op, (6, nil)) ::
   (sub_op, (6, nil)) ::
   (mul_op, (6, nil)) ::
   (lt_op, (6, nil)) ::
   (le_op, (6, nil)) ::
   (eq_op, (6, nil)) ::
   (and_op, (6, nil)) ::
   (or_op, (6, nil)) ::
   (nil_op, (7, nil)) ::
   (cons_op, (8, ((0, 2) :: (0, 7) :: nil))) ::
   (cons_op, (9, ((0, 2) :: (0, 8) :: nil))) ::
   (nil_op, (10, nil)) ::
   (cons_op, (10, ((0, 2) :: (0, 10) :: nil))) ::
   (ret_op, (3, ((0, 2) :: nil))) ::
   (let_op, (3, ((0, 0) :: (0, 3) :: (1, 3) :: nil))) ::
   (eff_op, (3, ((0, 0) :: (0, 4) :: (0, 10) :: (1, 3) :: nil))) ::
   (app_op, (3, ((0, 2) :: (0, 2) :: nil))) ::
   (if_op, (3, ((0, 2) :: (0, 3) :: (0, 3) :: nil))) :: nil


define unfold_L1SLang : L1SLang{'s} <--> SLang{ssig1; 2; 's}

doc rules

interactive ssig1_wf {| intro [] |} :
   sequent { <H> >- ssig1 in SSig }

interactive l1slang_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- L1SLang{'s} Type }

(* ssig_wf over a list, entry by entry. *)
interactive ssig_wf_nil {| intro [] |} :
   sequent { <H> >- ssig_wf{nil} }

interactive ssig_wf_cons {| intro [] |} :
   [wf] sequent { <H> >- 'h in SEntry } -->
   [wf] sequent { <H> >- 't in SSig } -->
   sequent { <H> >- sdepths{sshape{'h}} = shape{sop{'h}} in list{int} } -->
   sequent { <H> >- ssig_wf{'t} } -->
   sequent { <H> >- ssig_wf{'h :: 't} }

interactive ssig1_ok {| intro [] |} :
   sequent { <H> >- ssig_wf{ssig1} }

(* Act 4b: L1SLang{s} is a subtype of L1Lang{sig1} (SL6's first half; names no recogniser), by induction on the
   APPROXIMATION. Generic helpers first: a node's children list into Lang at the shape's depths. *)
interactive skids_kidl_all 'sop :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   [wf] sequent { <H> >- 'sop subtype Operator } -->
   sequent { <H> >- all a: nat. ('X['a] subtype Lang{'sop}) } -->
   sequent { <H> >- all kids: SKids{s. 'X['s]; 'sh; 'd}.
      (kidl{'kids; 'sh} in list{Lang{'sop}} & compatible_shapes{'d; sdepths{'sh}; kidl{'kids; 'sh}}) }

interactive ssig_ops_nil :
   [wf] sequent { <H> >- 'ops in list{Operator} } -->
   sequent { <H> >- all e: listmem_set{nil; SEntry}. sop{'e} in SubOp{'ops} }

interactive ssig_ops_cons :
   [wf] sequent { <H> >- 'h in SEntry } -->
   [wf] sequent { <H> >- 't in SSig } -->
   [wf] sequent { <H> >- 'ops in list{Operator} } -->
   sequent { <H> >- sop{'h} in SubOp{'ops} } -->
   sequent { <H> >- all e: listmem_set{'t; SEntry}. sop{'e} in SubOp{'ops} } -->
   sequent { <H> >- all e: listmem_set{'h :: 't; SEntry}. sop{'e} in SubOp{'ops} }

(* Every entry's operator is one of L1's operators. *)
interactive ssig1_ops :
   sequent { <H> >- all e: listmem_set{ssig1; SEntry}. sop{'e} in SubOp{sig_ops{sig1}} }

interactive sbt1_lang_all :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- all s: nat. (SBT{ssig1; 2; 'n; 's} subtype L1Lang{sig1}) }

interactive l1slang_lang {| intro [] |} :
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- L1SLang{'s} subtype L1Lang{sig1} }

(* Act 4c: splitting a property over the entries of a concrete signature, one entry at a time (the property is typed over
   the WHOLE list L, so the substitution at an entry is in listmem_set{L; SEntry}). *)
interactive lmset_split bind{x. 'Q['x]} 'L 'h 't :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H> >- 'h in listmem_set{'L; SEntry} } -->
   [wf] sequent { <H> >- 't in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- squash{'Q['h]} } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 't; SEntry} => squash{'Q['x]}) } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 'h :: 't; SEntry} => squash{'Q['x]}) }

interactive lmset_nil bind{x. 'Q['x]} 'L :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; nil; SEntry} => squash{'Q['x]}) }

interactive lmset_all bind{x. 'Q['x]} 'L :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 'L; SEntry} => squash{'Q['x]}) } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. squash{'Q['x]} }
