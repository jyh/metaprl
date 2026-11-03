(*
 * O95 VIR L1, the MetaPRL arm: OBJECT-L1 section 5 (progress, preservation, safety) for closed
 * well-typed programs.  The invariant a step carries: e in L1Lang{sig1}, bdepth e = 0, tyok e.
 * The checker compares types with ty_eq (a boolean), so the cases need "ty_eq true means equal":
 * ty_eq_sound (virl1_subst) wants is_tyterm on its first argument, which in every case here is a
 * checker RESULT.  ty_eq_tyterm supplies it: ty_eq succeeds only on a type term.
 *)
extends Virl1_lsub

open Basic_tactics

interactive_rw ty_eq_var :
   ('l in nat) --> ('r in nat) --> ty_eq{var{'l; 'r}; 't2} <--> bfalse

(* An arrow node has (at least) its two children. *)
interactive arrow_kids 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- 2 <= length{'st} }

interactive arrow_hd_wf 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- hd{'st} in BTerm }

interactive arrow_hd2_wf 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- hd{tl{'st}} in BTerm }

interactive ty_eq_tyterm 'b :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- ty_eq{'a; 'b} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool }

(* ty_eq true on closed terms is equality, whichever side is a checker result. *)
interactive ty_eq_eq :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- ty_eq{'a; 'b} = btrue in bool } -->
   sequent { <H> >- 'a = 'b in BTerm{0} }
