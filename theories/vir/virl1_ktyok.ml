(*
 * O95 VIR L1, the MetaPRL arm: the five programs pass the type-position check
 * (tyok, virl1_subst), by computation.  OBJECT-L1 section 2's grammar has no
 * variables in types; this is that fact for K1-K5, an addition to step 2's
 * well-formedness that the substitution lemma (virl1_tsub) needs.
 *)
extends Virl1_tsub

open Basic_tactics

(* A conjunction, and a guarded check, keep an implication between their parts. *)
interactive band_imp :
   [wf] sequent { <H> >- 'a1 in bool } -->
   [wf] sequent { <H> >- 'a2 in bool } -->
   [wf] sequent { <H> >- 'b1 in bool } -->
   [wf] sequent { <H> >- 'b2 in bool } -->
   sequent { <H> >- 'a1 = btrue in bool => 'a2 = btrue in bool } -->
   sequent { <H> >- 'b1 = btrue in bool => 'b2 = btrue in bool } -->
   sequent { <H> >- band{'a1; 'b1} = btrue in bool => band{'a2; 'b2} = btrue in bool }

(* A token stands where a variable stood, and the checks below treat the two alike: none of them
   holds of a variable or of a token at a checked position.  So each holds of a term when it holds
   of the term's token instance. *)
define unfold_revT : revT{'c} <--> all tau: list{BTerm{0}}. (length{'tau} = bdepth{'c} in int => (is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool))

define unfold_revK : revK{'c} <--> all tau: list{BTerm{0}}. (length{'tau} = bdepth{'c} in int => (tyok{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => tyok{'c} = btrue in bool))

interactive revT_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revT{'c} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool }

interactive revK_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revK{'c} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- tyok{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => tyok{'c} = btrue in bool }

interactive revT_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- revT{var{'l; 'r}} }

interactive revT_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. revT{'c}} } -->
   sequent { <H> >- revT{mk_bterm{'d; 'op; 'st}} }

interactive is_tyterm_rev :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- revT{'c} }

interactive is_node_rev :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- all tau: list{BTerm{0}}. (length{'tau} = bdepth{'c} in int => (is_node{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_node{'c} = btrue in bool)) }

interactive is_tyterm_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool }

interactive is_node_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- is_node{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_node{'c} = btrue in bool }

interactive typos_rev 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- 'd = length{'tau} in int } -->
   sequent { <H> >- typos{'op; map{x. substl{'x; map{y. a_tvar{'y}; 'tau}}; 'st}} = btrue in bool => typos{'op; 'st} = btrue in bool }

interactive revK_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- revK{var{'l; 'r}} }

interactive revK_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. revK{'c}} } -->
   sequent { <H> >- revK{mk_bterm{'d; 'op; 'st}} }

interactive tyok_rev :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- revK{'c} }

(* The forms the computation of tyok on a program meets: a body under one or two binders. *)
interactive tyok_bind1 'ty :
   [wf] sequent { <H> >- bind{x. 'e['x]} in BTerm } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- bdepth{bind{x. 'e['x]}} = 1 in int } -->
   sequent { <H> >- tyok{'e[a_tvar{'ty}]} = btrue in bool } -->
   sequent { <H> >- tyok{bind{x. 'e['x]}} = btrue in bool }

interactive tyok_bind2 'ty1 'ty2 :
   [wf] sequent { <H> >- bind{x. bind{y. 'e['x; 'y]}} in BTerm } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- bdepth{bind{x. bind{y. 'e['x; 'y]}}} = 2 in int } -->
   sequent { <H> >- tyok{'e[a_tvar{'ty1}; a_tvar{'ty2}]} = btrue in bool } -->
   sequent { <H> >- tyok{bind{x. bind{y. 'e['x; 'y]}}} = btrue in bool }

interactive tyok_k2 :
   sequent { <H> >- tyok{k2} = btrue in bool }
