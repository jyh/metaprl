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

(* Tokens. *)
interactive tvar0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   sequent { <H> >- a_tvar{'y} in BTerm{0} }

interactive tvars0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- map{y. a_tvar{'y}; 'l} in list{BTerm{0}} }

(* A node's children, by position. *)
interactive hd_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- hd{'st} ~ nth{'st; 0} }

interactive hd_tl_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 2 <= length{'st} } -->
   sequent { <H> >- hd{tl{'st}} ~ nth{'st; 1} }

interactive hd_tl_tl_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 3 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{'st}}} ~ nth{'st; 2} }

interactive op_len 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- length{shape{'op}} = length{'st} in int }

interactive op_kids 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- length{shape{'X}} = length{'st} in int }

(* Type equality is a boolean on all terms (it recurses on the two arrow components). *)
interactive ty_eq_aux :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- all t2: BTerm. ty_eq{'t1; 't2} in bool }

(* A conditional on a conjunction tests its first conjunct first. *)
interactive_rw ite_band :
   ('a in bool) -->
   ifthenelse{band{'a; 'b}; 'x; 'y} <--> ifthenelse{'a; ifthenelse{'b; 'x; 'y}; 'y}

interactive ty_eq_wf {| intro [] |} :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- ty_eq{'t1; 't2} in bool }

interactive pty_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- pty{'p; 't1; 't2} in BTerm + unit }

interactive pty1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- pty1{'p; 't1} in BTerm + unit }

interactive tc_arrow_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow{'tfun; 'targ} in BTerm + unit }
