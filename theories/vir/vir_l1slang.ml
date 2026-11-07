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
interactive lmset_split :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H> >- 'h in listmem_set{'L; SEntry} } -->
   [wf] sequent { <H> >- 't in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- squash{'Q['h]} } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 't; SEntry} => squash{'Q['x]}) } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 'h :: 't; SEntry} => squash{'Q['x]}) }

interactive lmset_nil :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; nil; SEntry} => squash{'Q['x]}) }

interactive lmset_all bind{x. 'Q['x]} 'L :
   [wf] sequent { <H> >- 'L in list{SEntry} } -->
   [wf] sequent { <H>; x: listmem_set{'L; SEntry} >- 'Q['x] Type } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. (mem{'x; 'L; SEntry} => squash{'Q['x]}) } -->
   sequent { <H> >- all x: listmem_set{'L; SEntry}. squash{'Q['x]} }

(* The atoms of an argument list (a LIST VIEW, not a recogniser): Virl1_induct's argl, whose term that module does not
   export, restated here with the same body (D-S9). *)
define unfold_l1args : l1args{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. nil; d, o, s.
      ifthenelse{is_same_op{'o; cons_op}; hd{'s} :: 'q hd{tl{'s}}; nil}}}} 't

interactive_rw l1args_var :
   ('l in nat) --> ('r in nat) -->
   l1args{var{'l; 'r}} <--> nil

interactive_rw l1args_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l1args{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; cons_op}; hd{'st} :: l1args{hd{tl{'st}}}; nil}

interactive l1args_lang 'H :
   sequent { <H>; t: L1Lang{sig1}; <J['t]> >- l1args{'t} in list{L1Lang{sig1}} }

interactive l1args_wf {| intro [] |} :
   [wf] sequent { <H> >- 'u in L1Lang{sig1} } -->
   sequent { <H> >- l1args{'u} in list{L1Lang{sig1}} }

interactive l1s_alllist_wf {| intro [] |} :
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pa['t] Type } -->
   [wf] sequent { <H> >- 'u in L1Lang{sig1} } -->
   sequent { <H> >- all_list{l1args{'u}; x. 'Pa['x]} Type }

interactive l1slang_mem_lang {| intro [intro_typeinf <<'t>>] |} L1SLang{'s} :
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'s} } -->
   sequent { <H> >- 't in L1Lang{sig1} }

interactive l1lang_in_bterm {| intro [intro_typeinf <<'t>>] |} L1Lang{sig1} :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- 't in BTerm }

(* A child of a node, as SKids gives it: a member of a sort at a known depth (wf helpers for autoT). *)
interactive slang_dset_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- {k: SLang{'ssig; 'vs; 's} | bdepth{'k} = 'x in int} Type }

interactive l1s_dset_lang {| intro [intro_typeinf <<'u>>] |} {k: SLang{ssig1; 2; 's} | bdepth{'k} = 'x in int} :
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'u in {k: SLang{ssig1; 2; 's} | bdepth{'k} = 'x in int} } -->
   sequent { <H> >- 'u in L1Lang{sig1} }

interactive l1s_dset_l1s {| intro [intro_typeinf <<'u>>] |} {k: SLang{ssig1; 2; 's} | bdepth{'k} = 'x in int} :
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'u in {k: SLang{ssig1; 2; 's} | bdepth{'k} = 'x in int} } -->
   sequent { <H> >- 'u in L1SLang{'s} }

interactive l1slang_bdepth_wf {| intro [intro_typeinf <<'t>>] |} L1SLang{'s} :
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'s} } -->
   sequent { <H> >- bdepth{'t} in int }

(* The L1 rule's derived motive (D-S7) is a type on L1Lang, and a node built from an entry over L1SLang children is in L1Lang. *)
interactive l1s_motive_wf bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} :
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'u in L1Lang{sig1} } -->
   sequent { <H> >- ifthenelse{beq_int{'a; 0}; 'Pt['u]; ifthenelse{beq_int{'a; 2}; 'Pa['u]; ifthenelse{beq_int{'a; 3}; 'Pe['u]; ifthenelse{lt_bool{6; 'a}; all_list{l1args{'u}; x. 'Pa['x]}; "true"}}}} Type }

interactive l1s_node_lang :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'x in listmem_set{ssig1; SEntry} } -->
   [wf] sequent { <H> >- 'kids in SKids{s. SLang{ssig1; 2; 's}; sshape{'x}; 'd} } -->
   sequent { <H> >- mk_bterm{'d; sop{'x}; kidl{'kids; sshape{'x}}} in L1Lang{sig1} }

(* Act 4d: THE L1 RULE (VIR_SLANG_ROOT = l1s_induction). amend-19's three motives Pt / Pa / Pe, typed over L1Lang{sig1}
   exactly as l1_induction's are; one premise per form, each child typed by its SORT (L1SLang{k}) with its binding depth;
   prim at arity 1 and 2 (D-S7); no recogniser in any premise. The conclusion is SQUASHED, as slang_induction's is (D-S8). *)
interactive l1s_induction :
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Lang{sig1} >- 'Pe['t] Type } -->
   [T1int] sequent { <H>; d: nat >- 'Pt[mk_bterm{'d; int_op; nil}] } -->
   [T1bool] sequent { <H>; d: nat >- 'Pt[mk_bterm{'d; bool_op; nil}] } -->
   [T2] sequent { <H>; d: nat; t1: L1SLang{0}; t2: L1SLang{0}; bdepth{'t1} = 'd in int; bdepth{'t2} = 'd in int; 'Pt['t1]; 'Pt['t2] >- 'Pt[mk_bterm{'d; arrow_op; 't1 :: 't2 :: nil}] } -->
   [A1] sequent { <H>; l: nat; r: nat >- 'Pa[var{'l; 'r}] } -->
   [A2z] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; num_z_op; nil}] } -->
   [A2b0] sequent { <H>; d: nat; k: L1SLang{1}; bdepth{'k} = 'd in int >- 'Pa[mk_bterm{'d; num_b0_op; 'k :: nil}] } -->
   [A2b1] sequent { <H>; d: nat; k: L1SLang{1}; bdepth{'k} = 'd in int >- 'Pa[mk_bterm{'d; num_b1_op; 'k :: nil}] } -->
   [A2neg] sequent { <H>; d: nat; k: L1SLang{1}; bdepth{'k} = 'd in int >- 'Pa[mk_bterm{'d; num_neg_op; 'k :: nil}] } -->
   [A2t] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; true_op; nil}] } -->
   [A2f] sequent { <H>; d: nat >- 'Pa[mk_bterm{'d; false_op; nil}] } -->
   [A3u] sequent { <H>; d: nat; p: L1SLang{5}; args: L1SLang{8}; bdepth{'p} = 'd in int; bdepth{'args} = 'd in int; all_list{l1args{'args}; a. 'Pa['a]} >- 'Pa[mk_bterm{'d; prim_op; 'p :: 'args :: nil}] } -->
   [A3b] sequent { <H>; d: nat; p: L1SLang{6}; args: L1SLang{9}; bdepth{'p} = 'd in int; bdepth{'args} = 'd in int; all_list{l1args{'args}; a. 'Pa['a]} >- 'Pa[mk_bterm{'d; prim_op; 'p :: 'args :: nil}] } -->
   [A4] sequent { <H>; d: nat; ty: L1SLang{0}; e: L1SLang{3}; bdepth{'ty} = 'd in int; bdepth{'e} = 'd +@ 1 in int; 'Pt['ty]; 'Pe['e] >- 'Pa[mk_bterm{'d; lam_op; 'ty :: 'e :: nil}] } -->
   [A5] sequent { <H>; d: nat; ty1: L1SLang{0}; ty2: L1SLang{0}; e: L1SLang{3}; bdepth{'ty1} = 'd in int; bdepth{'ty2} = 'd in int; bdepth{'e} = 'd +@ 2 in int; 'Pt['ty1]; 'Pt['ty2]; 'Pe['e] >- 'Pa[mk_bterm{'d; fix_op; 'ty1 :: 'ty2 :: 'e :: nil}] } -->
   [E1] sequent { <H>; d: nat; a: L1SLang{2}; bdepth{'a} = 'd in int; 'Pa['a] >- 'Pe[mk_bterm{'d; ret_op; 'a :: nil}] } -->
   [E2] sequent { <H>; d: nat; ty: L1SLang{0}; e1: L1SLang{3}; e2: L1SLang{3}; bdepth{'ty} = 'd in int; bdepth{'e1} = 'd in int; bdepth{'e2} = 'd +@ 1 in int; 'Pt['ty]; 'Pe['e1]; 'Pe['e2] >- 'Pe[mk_bterm{'d; let_op; 'ty :: 'e1 :: 'e2 :: nil}] } -->
   [E3] sequent { <H>; d: nat; ty: L1SLang{0}; o: L1SLang{4}; args: L1SLang{10}; e: L1SLang{3}; bdepth{'ty} = 'd in int; bdepth{'o} = 'd in int; bdepth{'args} = 'd in int; bdepth{'e} = 'd +@ 1 in int; 'Pt['ty]; all_list{l1args{'args}; a. 'Pa['a]}; 'Pe['e] >- 'Pe[mk_bterm{'d; eff_op; 'ty :: 'o :: 'args :: 'e :: nil}] } -->
   [E4] sequent { <H>; d: nat; a1: L1SLang{2}; a2: L1SLang{2}; bdepth{'a1} = 'd in int; bdepth{'a2} = 'd in int; 'Pa['a1]; 'Pa['a2] >- 'Pe[mk_bterm{'d; app_op; 'a1 :: 'a2 :: nil}] } -->
   [E5] sequent { <H>; d: nat; a: L1SLang{2}; e1: L1SLang{3}; e2: L1SLang{3}; bdepth{'a} = 'd in int; bdepth{'e1} = 'd in int; bdepth{'e2} = 'd in int; 'Pa['a]; 'Pe['e1]; 'Pe['e2] >- 'Pe[mk_bterm{'d; if_op; 'a :: 'e1 :: 'e2 :: nil}] } -->
   sequent { <H> >- (all t: L1SLang{0}. squash{'Pt['t]}) & ((all t: L1SLang{2}. squash{'Pa['t]}) & (all t: L1SLang{3}. squash{'Pe['t]})) }
