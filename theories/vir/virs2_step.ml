(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2 (row 717, optional): L1Exp IS CLOSED UNDER A STEP.
 * s2_preservation/s2_progress name a successor e1; here e1 is shown to be a surface expression again, so a run of
 * l1steps stays inside L1Exp.  Values first (every value aeval gives of an atom is an atom), then the let node's
 * sorted body (an SLang inversion at one entry), then the closure by l1_surface_induction.
 *)
extends Virs2_intro

open Basic_tactics

doc rules

(* The numerals and booleans, as sorted terms. *)
interactive s2_false_atom : sequent { <H> >- a_false in L1Atom }

interactive s2_num_z_num : sequent { <H> >- num_z in L1Num }

interactive s2_num_b0_num :
   [wf] sequent { <H> >- 'n in L1Num } -->
   sequent { <H> >- num_b0{'n} in L1Num }

interactive s2_num_b1_num :
   [wf] sequent { <H> >- 'n in L1Num } -->
   sequent { <H> >- num_b1{'n} in L1Num }

interactive s2_num_b0_atom :
   [wf] sequent { <H> >- 'n in L1Num } -->
   sequent { <H> >- num_b0{'n} in L1Atom }

interactive s2_num_b1_atom :
   [wf] sequent { <H> >- 'n in L1Num } -->
   sequent { <H> >- num_b1{'n} in L1Atom }

interactive s2_num_neg_atom :
   [wf] sequent { <H> >- 'n in L1Num } -->
   sequent { <H> >- num_neg{'n} in L1Atom }

interactive s2_vencn_num :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vencn{'n} in L1Num }

interactive s2_vencn_atom :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vencn{'n} in L1Atom }

interactive s2_venc_atom :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- venc{'i} in L1Atom }

interactive s2_vbool_atom :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- vbool{'b} in L1Atom }

(* An inl of an atom is an atom. *)
interactive s2_inl_atom 'H :
   [wf] sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J['w]> >- 'X in BTerm{0} } -->
   [main] sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J['w]> >- 'X in L1Atom } -->
   sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J['w]> >- 'v in L1Atom }

(* The primitive operators return atoms. *)
interactive s2_interp_atom 'p 'v1 'v2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- interp{'p; 'v1; 'v2} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Atom }

(* EVERY VALUE OF AN ATOM IS AN ATOM. *)
interactive s2_aeval_all :
   sequent { <H> >- all a: L1Atom. squash{all v: BTerm{0}. (aeval{'a} = inl{'v} in BTerm{0} + unit => exst u: L1Atom. 'u = 'v in BTerm{0})} }

interactive s2_aeval_atom 'a :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- aeval{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Atom }

(* THE LET NODE'S SORTED BODY (an SLang inversion at one entry; none existed in the arm). *)
interactive s2_let_entry :
   sequent { <H> >- all e: listmem_set{ssig1; SEntry}. squash{("assert"{is_same_op{sop{'e}; let_op}} =>
      sshape{'e} = ((0, 0) :: (0, 3) :: (1, 3) :: nil) in list{nat * nat})} }

interactive s2_sbt_bterm 'n 's :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in SBT{ssig1; 2; 'n; 's} } -->
   sequent { <H> >- 't in BTerm }

interactive s2_let_kid_sbt :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- mk_bterm{0; let_op; 't1 :: 'e1 :: 'b :: nil} in BTerm } -->
   sequent { <H> >- all n: nat. all y: SBT{ssig1; 2; 'n; 3}.
      squash{('y = mk_bterm{0; let_op; 't1 :: 'e1 :: 'b :: nil} in BTerm => exst u: L1SLang{3}. 'u = 'b in BTerm)} }

interactive s2_let_kid 't1 'e1 'y :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'y in L1SLang{3} } -->
   sequent { <H> >- 'y = mk_bterm{0; let_op; 't1 :: 'e1 :: 'b :: nil} in BTerm } -->
   sequent { <H> >- 'b in L1SLang{3} }

interactive s2_let_body_sort 't1 'e1 :
   [wf] sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp } -->
   sequent { <H> >- bind{x. 'e2 'x} in L1SLang{3} }

(* THE LET NODE, CONSTRUCTED: a sorted body and new parts give a surface let again. *)
interactive s2_let_exp :
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- bind{x. 'e2 'x} in L1SLang{3} } -->
   [wf] sequent { <H> >- bdepth{bind{x. 'e2 'x}} = 1 in int } -->
   sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp }

(* A step under the let's head keeps it a surface let. *)
interactive s2_let_swap 'e0 :
   [wf] sequent { <H> >- e_let{'t1; 'e0; x. 'e2 'x} in L1Exp } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp }

(* THE CLOSURE: a step of a surface expression is a surface expression. *)
interactive s2_retval0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- retval{'e} in BTerm{0} + unit }

(* Applying an atom to an atom gives a surface expression (only lam and fix apply). *)
interactive s2_appval_all :
   sequent { <H> >- all a: L1Atom. squash{all v: L1Atom. all e1: BTerm{0}.
      (app_val{'a; 'v} = inl{'e1} in BTerm{0} + unit => exst u: L1Exp. 'u = 'e1 in BTerm{0})} }

interactive s2_appval_exp 'f 'v :
   [wf] sequent { <H> >- 'f in L1Atom } -->
   [wf] sequent { <H> >- 'v in L1Atom } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- app_val{'f; 'v} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- 'e1 in L1Exp }

(* EVERY STEP OF A SURFACE EXPRESSION IS A SURFACE EXPRESSION (and a returned value is an atom). *)
interactive s2_step_all :
   sequent { <H> >- all e: L1Exp. squash{(all e1: BTerm{0}. (l1step{'e} = inl{'e1} in BTerm{0} + unit => exst u: L1Exp. 'u = 'e1 in BTerm{0})) &
      (all v: BTerm{0}. (retval{'e} = inl{'v} in BTerm{0} + unit => exst u: L1Atom. 'u = 'v in BTerm{0}))} }

interactive s2_step_exp 'e :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- 'e1 in L1Exp }
