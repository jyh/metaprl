(*
 * O95 VIR L1, the MetaPRL arm: L1Lang{sig1} is closed under instantiating outer binders by closed
 * members.  Group D's step invariant (e in L1Lang, closed, tyok) needs it: atom_sound takes L1Lang.
 * Lang's own induction (lang_elim) gives, for each child, that it stays in the language under extra
 * outer binders (WEAKENING, wkL); BTerm alone has no rule for bind{x. t}.
 *)
extends Virl1_ktyok

open Basic_tactics

interactive btermn_bterm 'n :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- 't in BTerm{'n} } -->
   sequent { <H> >- 't in BTerm }

(* Depth arithmetic over variables (omega over bdepth atoms spawns well-formedness goals). *)
interactive add_eq3 'e :
   [wf] sequent { <H> >- 'd in int } -->
   [wf] sequent { <H> >- 'h in int } -->
   [wf] sequent { <H> >- 'e in int } -->
   [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- 'f in int } -->
   sequent { <H> >- 'd +@ 'h = 'e in int } -->
   sequent { <H> >- 'e +@ 'm = 'f in int } -->
   sequent { <H> >- ('d +@ 'm) +@ 'h = 'f in int }

(* A rule premise, never a motive antecedent: a membership is a type only when it holds. *)
interactive compat_bindn 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- all_list{'st; c. bind{'m; 'c} in BTerm{bdepth{'c} +@ 'm}} } -->
   sequent { <H> >- compatible_shapes{'d +@ 'm; 'sh; map{y. bind{'m; 'y}; 'st}} }

(* Weakening: a member under extra outer binders is a member, of the depth those binders add. *)
define unfold_wkL : wkL{'t} <--> all m: nat. (bind{'m; 't} in L1Lang{sig1} & bind{'m; 't} in BTerm{bdepth{'t} +@ 'm})

interactive wkL_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- wkL{var{'l; 'r}} }

interactive wkL_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. wkL{'c}} } -->
   sequent { <H> >- wkL{mk_bterm{'d; 'op; 'st}} }

interactive wkL_all :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- wkL{'t} }

(* Closure: instantiating any prefix of a member's outer binders by closed members. *)
define unfold_fwdL : fwdL{'c} <--> all k: nat. all s: list{L1Lang{sig1}}. (all_list{'s; x. bdepth{'x} = 0 in int} =>
   (length{'s} +@ 'k = bdepth{'c} in int => substl{'c; 's} in L1Lang{sig1}))

interactive lang0_list :
   [wf] sequent { <H> >- 's in list{L1Lang{sig1}} } -->
   sequent { <H> >- all_list{'s; x. bdepth{'x} = 0 in int} } -->
   sequent { <H> >- 's in list{BTerm{0}} }

interactive fwdL_use2 'k 'j 'd :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   [wf] sequent { <H> >- 'd in int } -->
   [wf] sequent { <H> >- 's in list{L1Lang{sig1}} } -->
   sequent { <H> >- fwdL{'c} } -->
   sequent { <H> >- all_list{'s; x. bdepth{'x} = 0 in int} } -->
   sequent { <H> >- length{'s} +@ 'k = 'd in int } -->
   sequent { <H> >- 'd +@ 'j = bdepth{'c} in int } -->
   sequent { <H> >- substl{'c; 's} in L1Lang{sig1} }

interactive fwdL_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- fwdL{var{'l; 'r}} }

interactive fwdL_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. fwdL{'c}} } -->
   sequent { <H> >- fwdL{mk_bterm{'d; 'op; 'st}} }

interactive lang_substl :
   [wf] sequent { <H> >- 'c in L1Lang{sig1} } -->
   sequent { <H> >- fwdL{'c} }

(* The two instances a step makes. *)
interactive lang_subst1 :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 'v in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e} = 1 in int } -->
   sequent { <H> >- subst{'e; 'v} in L1Lang{sig1} }

interactive lang_subst2 :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 'f in L1Lang{sig1} } -->
   sequent { <H> >- 'v in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e} = 2 in int } -->
   sequent { <H> >- subst{subst{'e; 'f}; 'v} in L1Lang{sig1} }
