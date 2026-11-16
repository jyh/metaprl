(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: the lam binder rule in HOAS form, INVERSION (D-SU9).  A lambda typed at
 * ty_arrow{t1; t2} types its body at t2 for every atom of type t1 (virl1_tsub subst_lemma).
 *)
extends Virs2_bind

open Basic_tactics

doc rules

interactive s2_atom_tyok :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   sequent { <H> >- tyok{'a} = btrue in bool }

(* ty_arrow is injective in its result, as the checker reads it. *)
interactive s2_arrow_inj 't1 :
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- inl{ty_arrow{'t1; 't}} = inl{ty_arrow{'t1; 't2}} in BTerm{0} + unit } -->
   sequent { <H> >- 't = 't2 in BTerm{0} }

(* The lambda's body, out of the node. *)
interactive s2_lam_body 't1 :
   [wf] sequent { <H> >- a_lam{'t1; x. 'e 'x} in L1Atom } -->
   sequent { <H> >- bind{x. 'e 'x} in BTerm & (bdepth{bind{x. 'e 'x}} = 1 in int & tyok{bind{x. 'e 'x}} = btrue in bool) }

(* LAM, INVERSION, at one atom (x a rule variable). *)
interactive r_lam_body_at 't1 :
   [wf] sequent { <H> >- a_lam{'t1; y. 'e 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'x in L1Atom } -->
   sequent { <H> >- atyp{a_lam{'t1; y. 'e 'y}; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- atyp{'x; 't1} } -->
   sequent { <H> >- styp{'e 'x; 't2} }

interactive r_lam_inv 't1 :
   [wf] sequent { <H> >- a_lam{'t1; y. 'e 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e in L1Atom -> L1Exp } -->
   sequent { <H> >- atyp{a_lam{'t1; y. 'e 'y}; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- all x: L1Atom. (atyp{'x; 't1} => styp{'e 'x; 't2}) }
