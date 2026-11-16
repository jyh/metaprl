(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §3: THE PROBE — one M-style rewrite, on surface syntax, PROVED.
 * The atom-let inlining  e_let{ty; e_ret{a}; x. e2 x}  =  e2 a  as an equality of meanings (den, virl1_den), with no
 * mk_bterm or bdepth in the statement.  This is the 2003 compiler's LetAtom{a; v. e} inlining, as an `interactive`
 * theorem instead of a `prim_rw`.
 * Form (a) of erratum SURFACE-E3 (the Captain's choice at the build): the atom is a VALUE, aeval{a} = inl{a}.  den's
 * let case substitutes the value of e1 (virl1_den.ml:29-30), so for a non-value atom the equation is form (b), not
 * this one.  The proof is computation: den_let, den_ret, the premise as a squiggle (BTerm + unit is sqsimple), the
 * force of a closed term (wdt_val), and reduce_subst.
 *)
extends Virs1_induct
extends Virl1_dent

open Basic_tactics

doc rules

(* A value atom's evaluation, as a squiggle. *)
interactive s3_aeval_sq :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   sequent { <H> >- aeval{'a} = inl{'a} in BTerm + unit } -->
   sequent { <H> >- aeval{'a} ~ inl{'a} }

(* THE PROBE (OBJECT-SURFACE-L1 §3, form (a)). *)
interactive s3_let_atom :
   [wf] sequent { <H> >- 'ty in L1Ty } -->
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 'e2 in L1Atom -> L1Exp } -->
   sequent { <H> >- aeval{'a} = inl{'a} in BTerm + unit } -->
   sequent { <H> >- den{e_let{'ty; e_ret{'a}; x. 'e2 'x}} = den{'e2 'a} in bar{BTerm{0}} }
