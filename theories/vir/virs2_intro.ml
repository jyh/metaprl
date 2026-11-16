(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: the binder INTRODUCTION rules of the surface judgement, in HOAS form.
 * A binder's body is typed for every atom of the binder's type (all x: L1Atom. atyp{x; ty} => ...), so introduction
 * instantiates that premise at one atom of the type (every L1 type has one: s2_inhab) and carries the body's type
 * back to the checker's token by the converse token lemma (virs2_rsub).  No rule here names a token.
 *)
extends Virs2_rsub

open Basic_tactics

doc rules

(* A closed node of the signature, from its entry and kids. *)
interactive s2_node_l1c :
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [wf] sequent { <H> >- 'kids in SKids{s. L1SLang{'s}; sshape{'e}; 0} } -->
   sequent { <H> >- mk_bterm{0; sop{'e}; kidl{'kids; sshape{'e}}} in L1C{ssort{'e}} }

(* The witnesses' sorts. *)
interactive s2_num_z_atom : sequent { <H> >- num_z in L1Atom }

interactive s2_true_atom : sequent { <H> >- a_true in L1Atom }

interactive s2_ret_exp :
   [wf] sequent { <H> >- 'w in L1Atom } -->
   sequent { <H> >- e_ret{'w} in L1Exp }

interactive s2_lamk_atom :
   [wf] sequent { <H> >- 't in L1Ty } -->
   [wf] sequent { <H> >- 'w in L1Atom } -->
   sequent { <H> >- a_lam{'t; x. e_ret{'w}} in L1Atom }

(* The witnesses meet the checker as tokens do outside atom mode, and type as wanted. *)
interactive ratom_num_z : sequent { <H> >- ratom{num_z} }

interactive ratom_true : sequent { <H> >- ratom{a_true} }

interactive ratom_lamk :
   [wf] sequent { <H> >- 't in L1Ty } -->
   [wf] sequent { <H> >- 'w in L1Atom } -->
   sequent { <H> >- ratom{a_lam{'t; x. e_ret{'w}}} }

interactive atyp_lamk :
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'w in L1Atom } -->
   sequent { <H> >- atyp{'w; 't2} } -->
   sequent { <H> >- atyp{a_lam{'t1; x. e_ret{'w}}; ty_arrow{'t1; 't2}} }

(* The base cases: zero and true. *)
interactive s2_inhab_int : sequent { <H> >- exst a0: L1Atom. (atyp{'a0; ty_int} & ratom{'a0}) }

interactive s2_inhab_bool : sequent { <H> >- exst a0: L1Atom. (atyp{'a0; ty_bool} & ratom{'a0}) }

(* The arrow case: a constant function returning an atom of the codomain. *)
interactive s2_inhab_arrow :
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   sequent { <H> >- exst a0: L1Atom. (atyp{'a0; 't2} & ratom{'a0}) } -->
   sequent { <H> >- exst a0: L1Atom. (atyp{'a0; ty_arrow{'t1; 't2}} & ratom{'a0}) }

(* EVERY L1 TYPE HAS AN ATOM (one that meets the checker as a token does outside atom mode). *)
interactive s2_inhab_all :
   sequent { <H> >- all t: L1Ty. squash{exst a0: L1Atom. (atyp{'a0; 't} & ratom{'a0})} }

(* LET, INTRODUCTION. *)
interactive r_let_intro :
   [wf] sequent { <H> >- e_let{'t1; 'e1; x. 'e2 'x} in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e2 in L1Atom -> L1Exp } -->
   sequent { <H> >- styp{'e1; 't1} } -->
   sequent { <H> >- all x: L1Atom. (atyp{'x; 't1} => styp{'e2 'x; 't2}) } -->
   sequent { <H> >- styp{e_let{'t1; 'e1; x. 'e2 'x}; 't2} }

(* LAM, INTRODUCTION. *)
interactive r_lam_intro :
   [wf] sequent { <H> >- a_lam{'t1; y. 'e 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e in L1Atom -> L1Exp } -->
   sequent { <H> >- all x: L1Atom. (atyp{'x; 't1} => styp{'e 'x; 't2}) } -->
   sequent { <H> >- atyp{a_lam{'t1; y. 'e 'y}; ty_arrow{'t1; 't2}} }

(* FIX, INTRODUCTION. *)
interactive r_fix_intro :
   [wf] sequent { <H> >- a_fix{'t1; 't2; g, y. 'e 'g 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e in L1Atom -> L1Atom -> L1Exp } -->
   sequent { <H> >- all f: L1Atom. all x: L1Atom. (atyp{'f; ty_arrow{'t1; 't2}} => (atyp{'x; 't1} => styp{'e 'f 'x; 't2})) } -->
   sequent { <H> >- atyp{a_fix{'t1; 't2; g, y. 'e 'g 'y}; ty_arrow{'t1; 't2}} }
