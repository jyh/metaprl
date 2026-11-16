(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: THE PER-FORM RULES of the surface judgement styp (virs2_safe), D-SU8.
 * Each rule is stated on surface forms only (no mk_bterm, bdepth, BTerm, L1Lang or tyok): the typing rule of every
 * non-binder form (ret, app, if; numerals, booleans, the nine pure operators), the NEGATIVE rule of e_eff (the checker
 * types no effect), and the inversions.  atyp{a; tau} is the atom-mode judgement.
 *)
extends Virs2_safe

open Basic_tactics

doc terms

(* The atom judgement: the checker in atom mode. *)
define unfold_atyp : atyp{'a; 'tau} <--> (tc{bfalse; 'a} = inl{'tau} in BTerm{0} + unit)

(* ty_eq is reflexive on a type: the motive of its induction. *)
define unfold_tem : tem{'a; 't} <--> ifthenelse{beq_int{'a; 0}; ty_eq{'t; 't} = btrue in bool; "true"}

doc rules

interactive tem_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tem{'a; 't} Type }

interactive s2_tyeq_all :
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{tem{'a; 't}} }

interactive s2_ty_refl :
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- ty_eq{'tau; 'tau} = btrue in bool }

interactive s2_atom_bterm :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   sequent { <H> >- 'a in BTerm{0} }

interactive atyp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- atyp{'a; 'tau} Type }

(* THE TYPING RULES. *)
interactive r_ret :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- atyp{'a; 'tau} } -->
   sequent { <H> >- styp{e_ret{'a}; 'tau} }

interactive r_app 't1 :
   [wf] sequent { <H> >- 'f in L1Atom } -->
   [wf] sequent { <H> >- 'v in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   sequent { <H> >- atyp{'f; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- atyp{'v; 't1} } -->
   sequent { <H> >- styp{e_app{'f; 'v}; 't2} }

interactive r_if :
   [wf] sequent { <H> >- 'b in L1Atom } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 'e2 in L1Exp } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- atyp{'b; ty_bool} } -->
   sequent { <H> >- styp{'e1; 'tau} } -->
   sequent { <H> >- styp{'e2; 'tau} } -->
   sequent { <H> >- styp{e_if{'b; 'e1; 'e2}; 'tau} }

interactive r_num_z : sequent { <H> >- atyp{num_z; ty_int} }
interactive r_num_b0 : sequent { <H> >- atyp{num_b0{'n}; ty_int} }
interactive r_num_b1 : sequent { <H> >- atyp{num_b1{'n}; ty_int} }
interactive r_num_neg : sequent { <H> >- atyp{num_neg{'n}; ty_int} }
interactive r_true : sequent { <H> >- atyp{a_true; ty_bool} }
interactive r_false : sequent { <H> >- atyp{a_false; ty_bool} }

interactive r_not :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_bool} } -->
   sequent { <H> >- atyp{a_prim1{not_op; 'a1}; ty_bool} }

interactive r_add :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{add_op; 'a1; 'a2}; ty_int} }

interactive r_sub :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{sub_op; 'a1; 'a2}; ty_int} }

interactive r_mul :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{mul_op; 'a1; 'a2}; ty_int} }

interactive r_lt :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{lt_op; 'a1; 'a2}; ty_bool} }

interactive r_le :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{le_op; 'a1; 'a2}; ty_bool} }

interactive r_eq :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_int} } -->
   sequent { <H> >- atyp{'a2; ty_int} } -->
   sequent { <H> >- atyp{a_prim2{eq_op; 'a1; 'a2}; ty_bool} }

interactive r_and :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_bool} } -->
   sequent { <H> >- atyp{'a2; ty_bool} } -->
   sequent { <H> >- atyp{a_prim2{and_op; 'a1; 'a2}; ty_bool} }

interactive r_or :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- atyp{'a1; ty_bool} } -->
   sequent { <H> >- atyp{'a2; ty_bool} } -->
   sequent { <H> >- atyp{a_prim2{or_op; 'a1; 'a2}; ty_bool} }

(* THE NEGATIVE RULE for e_eff: no effect is typed.  It holds VACUOUSLY: an effect's operator is in L1Eff, and L1Eff is
   empty (ssig1 has no sort-4 entry, SURFACE-E2/E3), so no e_eff is a surface expression.  Declared D-SU8. *)
interactive r_eff_none :
   [wf] sequent { <H> >- 'o in L1Eff } -->
   sequent { <H> >- "not"{styp{e_eff{'ty; 'o; 'args; x. 'e 'x}; 'tau}} }

(* INVERSION of the non-binder expression forms. *)
interactive r_ret_inv :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- styp{e_ret{'a}; 'tau} } -->
   sequent { <H> >- atyp{'a; 'tau} }
