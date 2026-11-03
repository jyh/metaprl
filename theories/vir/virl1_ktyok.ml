(*
 * O95 VIR L1, the MetaPRL arm: the five programs pass the type-position check
 * (tyok, virl1_subst), by computation.  OBJECT-L1 section 2's grammar has no
 * variables in types; this is that fact for K1-K5, an addition to step 2's
 * well-formedness that the substitution lemma (virl1_tsub) needs.
 *)
extends Virl1_tsub

open Basic_tactics

(* Index arithmetic inside a variable. *)
interactive var_arith 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'b in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- 'a = 'b in int } -->
   sequent { <H> >- var{'a; 'r} ~ var{'b; 'r} }

interactive bind_arith :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'b in nat } -->
   sequent { <H> >- 'a = 'b in int } -->
   sequent { <H> >- bind{'a; 't} ~ bind{'b; 't} }

interactive subst_var_pos :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- 'l >= 1 } -->
   sequent { <H> >- subst{var{'l; 'r}; 'u} ~ var{'l -@ 1; 'r} }

(* Instantiating fewer outer binders than a variable's depth: it keeps a variable, or becomes the
   entry under the binders that remain (substl_var_aux is the full case). *)
interactive substl_var_lo :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- all s: list. (length{'s} <= 'l => substl{var{'l; 'r}; 's} ~ var{'l -@ length{'s}; 'r}) }

interactive substl_var_hi :
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   sequent { <H> >- all s: list. ('l < length{'s} => (length{'s} <= 'l +@ 'r +@ 1 =>
      substl{var{'l; 'r}; 's} ~ bind{('l +@ 'r +@ 1) -@ length{'s}; nth{'s; 'l}})) }

(* Instantiating some of the outer binders by closed terms. *)
interactive substl_part_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => substl{'x; 's} in BTerm{bdepth{'x} -@ length{'s}}) }

interactive substl_tokp_wf :
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- substl{'x; map{y. a_tvar{'y}; 'tau}} in BTerm }

interactive substl_tokp_wf2 'k :
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'x} in int } -->
   sequent { <H> >- substl{'x; map{y. a_tvar{'y}; 'tau}} in BTerm }

(* A token under outer binders is neither a type term nor a node. *)
interactive_rw is_tyterm_bindn_tok :
   ('n in nat) -->
   is_tyterm{bind{'n; a_tvar{'ty}}} <--> bfalse

interactive_rw is_node_bindn_tok :
   ('n in nat) -->
   is_node{bind{'n; a_tvar{'ty}}} <--> bfalse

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

(* PARTIAL instantiation: the first |tau| outer binders take tokens, k stay.  A node's binder
   children are instantiated this way (|tau| = the node's depth, k = the child's shape), so the
   induction for tyok needs these motives; the full forms above are their k = 0 case. *)
define unfold_revTp : revTp{'c} <--> all k: nat. all tau: list{BTerm{0}}. (length{'tau} +@ 'k = bdepth{'c} in int => (is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool))

define unfold_revNp : revNp{'c} <--> all k: nat. all tau: list{BTerm{0}}. (length{'tau} +@ 'k = bdepth{'c} in int => (is_node{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_node{'c} = btrue in bool))

define unfold_revKp : revKp{'c} <--> all k: nat. all tau: list{BTerm{0}}. (length{'tau} +@ 'k = bdepth{'c} in int => (tyok{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => tyok{'c} = btrue in bool))

interactive revTp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- revTp{var{'l; 'r}} }

interactive revTp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. revTp{'c}} } -->
   sequent { <H> >- revTp{mk_bterm{'d; 'op; 'st}} }

interactive is_tyterm_revp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- revTp{'c} }

interactive is_node_revp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- revNp{'c} }

interactive is_tyterm_usep 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool }

interactive is_node_usep 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_node{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_node{'c} = btrue in bool }

interactive typos_revp 'd 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'd = length{'tau} +@ 'k in int } -->
   sequent { <H> >- typos{'op; map{x. substl{'x; map{y. a_tvar{'y}; 'tau}}; 'st}} = btrue in bool => typos{'op; 'st} = btrue in bool }

interactive revKp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- revKp{var{'l; 'r}} }

interactive revKp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. revKp{'c}} } -->
   sequent { <H> >- revKp{mk_bterm{'d; 'op; 'st}} }

interactive tyok_revp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- revKp{'c} }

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
