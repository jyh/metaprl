(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: the fix binder rule in HOAS form, INVERSION (D-SU9).  A fix typed at
 * ty_arrow{t1; t2} types its body at t2 for every atom f of the arrow type and every atom x of type t1
 * (virl1_tsub subst_lemma2).
 *)
extends Virs2_lam

open Basic_tactics

doc rules

interactive atyp_wf_arrow {| intro [] |} :
   [wf] sequent { <H> >- 'a in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   sequent { <H> >- atyp{'a; ty_arrow{'t1; 't2}} Type }

interactive s2_fix_body 't1 't2 :
   [wf] sequent { <H> >- a_fix{'t1; 't2; f, x. 'e 'f 'x} in L1Atom } -->
   sequent { <H> >- bind{f. bind{x. 'e 'f 'x}} in BTerm & (bdepth{bind{f. bind{x. 'e 'f 'x}}} = 2 in int & tyok{bind{f. bind{x. 'e 'f 'x}}} = btrue in bool) }

interactive r_fix_body_at 't1 :
   [wf] sequent { <H> >- a_fix{'t1; 't2; g, y. 'e 'g 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'f in L1Atom } -->
   [wf] sequent { <H> >- 'x in L1Atom } -->
   sequent { <H> >- atyp{a_fix{'t1; 't2; g, y. 'e 'g 'y}; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- atyp{'f; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- atyp{'x; 't1} } -->
   sequent { <H> >- styp{'e 'f 'x; 't2} }

interactive r_fix_inv 't1 :
   [wf] sequent { <H> >- a_fix{'t1; 't2; g, y. 'e 'g 'y} in L1Atom } -->
   [wf] sequent { <H> >- 't1 in L1Ty } -->
   [wf] sequent { <H> >- 't2 in L1Ty } -->
   [wf] sequent { <H> >- 'e in L1Atom -> L1Atom -> L1Exp } -->
   sequent { <H> >- atyp{a_fix{'t1; 't2; g, y. 'e 'g 'y}; ty_arrow{'t1; 't2}} } -->
   sequent { <H> >- all f: L1Atom. all x: L1Atom. (atyp{'f; ty_arrow{'t1; 't2}} => (atyp{'x; 't1} => styp{'e 'f 'x; 't2})) }
