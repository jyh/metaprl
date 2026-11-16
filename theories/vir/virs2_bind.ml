(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: the BINDER rules of the surface judgement, in HOAS form (D-SU9).
 * The checker enters a binder with an a_tvar token, which is not an L1Atom, so no rule here names a token: a binder's
 * body is typed for every atom of the binder's type (all x: L1Atom. atyp{x; ty} => ...).  INVERSION comes from
 * virl1_tsub's subst_lemma; the body's facts (a BTerm of depth 1, tyok) come out of the node's sorted membership.
 *)
extends Virs2_rules

open Basic_tactics

doc rules

(* The let's body, out of the node. *)
interactive s2_let_body 't1 'e1 :
   [wf] sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp } -->
   sequent { <H> >- bind{x. 'e2 'x} in BTerm & (bdepth{bind{x. 'e2 'x}} = 1 in int & tyok{bind{x. 'e2 'x}} = btrue in bool) }

(* A conditional whose false arm is inr equals inl only through its true arm. *)
interactive ite_inl_inv :
   [wf] sequent { <H> >- 'b in bool } -->
   [wf] sequent { <H> >- 'X in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- ifthenelse{'b; 'X; inr{it}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- 'b = btrue in bool & 'X = inl{'R} in BTerm{0} + unit }

(* LET, INVERSION: a typed let types its bound expression at the declared type, and its body at every atom of that type. *)
interactive r_let_inv_e1 't2 'e2 :
   [wf] sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   sequent { <H> >- styp{e_let{'t1; 'e1; x. 'e2 'x}; 't2} } -->
   sequent { <H> >- styp{'e1; 't1} }

(* The body at one atom (x a rule variable, so no tactic names an introduced binder). *)
interactive r_let_body_at 't1 'e1 :
   [wf] sequent { <H> >- e_let{'t1; 'e1; y. 'e2 'y} in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'x in L1Atom } -->
   sequent { <H> >- styp{e_let{'t1; 'e1; y. 'e2 'y}; 't2} } -->
   sequent { <H> >- atyp{'x; 't1} } -->
   sequent { <H> >- styp{'e2 'x; 't2} }

interactive r_let_inv_body 'e1 :
   [wf] sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e2 in L1Atom -> L1Exp } -->
   sequent { <H> >- styp{e_let{'t1; 'e1; x. 'e2 'x}; 't2} } -->
   sequent { <H> >- all x: L1Atom. (atyp{'x; 't1} => styp{'e2 'x; 't2}) }
