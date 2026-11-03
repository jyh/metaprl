(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5 foundation, part 4:
 * the checker tc is total on closed terms.  tc recurses on subst{body;
 * a_tvar{ty}}, not on a subterm, so the induction is Tait-style: on a term t
 * with ALL its outer binders instantiated by typed tokens.  This file starts
 * with the substitution facts that motive needs (none are in the library).
 *)
extends Virl1_tot3

open Basic_tactics

(* map fusion, as a squiggle equality. *)
interactive map_map_sq :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- map{x. 'f['x]; map{y. 'g['y]; 'l}} ~ map{y. 'f['g['y]]; 'l} }

(* Pushing a list substitution through a node. *)
interactive substl_mk_aux :
   [wf] sequent { <H> >- 's in list } -->
   sequent { <H> >- all k: nat. all st: list.
      substl{mk_bterm{length{'s} +@ 'k; 'op; 'st}; 's} ~ mk_bterm{'k; 'op; map{x. substl{'x; 's}; 'st}} }

(* A variable picks its token. *)
interactive substl_var_aux :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   sequent { <H> >- all s: list. (length{'s} = 'l +@ 'r +@ 1 in int =>
      substl{var{'l; 'r}; 's} ~ nth{'s; 'l}) }

(* Instantiating every outer binder with closed terms gives a closed term. *)
interactive substl_closed_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (bdepth{'x} = length{'s} in int => substl{'x; 's} in BTerm{0}) }
