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

(* A node instantiated at a prefix of its binders (substl_mk_aux and substl_shapes_aux at depth k). *)
interactive substl_nodep 'k :
   [wf] sequent { <H> >- 's in list } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 'd = length{'s} +@ 'k in int } -->
   sequent { <H> >- substl{mk_bterm{'d; 'op; 'st}; 's} ~ mk_bterm{'k; 'op; map{x. substl{'x; 's}; 'st}} }

interactive substl_node_listp 'd 'op 'k :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'd = length{'s} +@ 'k in int } -->
   sequent { <H> >- map{x. substl{'x; 's}; 'st} in list{BTerm} }

interactive substl_node_shapesp 'd 'k :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'd = length{'s} +@ 'k in int } -->
   sequent { <H> >- compatible_shapes{'k; shape{'op}; map{x. substl{'x; 's}; 'st}} }

(* tyok of a node from its parts (tyok_mk read backwards; tyok_typos and tyok_kid0..2 read it forwards). *)
interactive tyok_mk_intro 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- typos{'op; 'st} = btrue in bool } -->
   sequent { <H> >- 1 <= length{'st} => tyok{hd{'st}} = btrue in bool } -->
   sequent { <H> >- 2 <= length{'st} => tyok{hd{tl{'st}}} = btrue in bool } -->
   sequent { <H> >- 3 <= length{'st} => tyok{hd{tl{tl{'st}}}} = btrue in bool } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool }

(* List entries by index. *)
interactive nth_bterm_wf :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{'st; 'i} in BTerm }

interactive nth_nat_wf :
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- 'i < length{'sh} } -->
   sequent { <H> >- nth{'sh; 'i} in nat }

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

interactive revTp_use 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revTp{'c} } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_tyterm{'c} = btrue in bool }

interactive revNp_use 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revNp{'c} } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_node{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => is_node{'c} = btrue in bool }

interactive revKp_use 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revKp{'c} } -->
   sequent { <H> >- length{'tau} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- tyok{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => tyok{'c} = btrue in bool }

(* revKp_use with its depth arithmetic split at d, so no caller runs omega over BTerm atoms. *)
interactive revKp_use2 'k 'j 'd :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   [wf] sequent { <H> >- 'd in int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- revKp{'c} } -->
   sequent { <H> >- length{'tau} +@ 'k = 'd in int } -->
   sequent { <H> >- 'd +@ 'j = bdepth{'c} in int } -->
   sequent { <H> >- tyok{substl{'c; map{y. a_tvar{'y}; 'tau}}} = btrue in bool => tyok{'c} = btrue in bool }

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

interactive revNp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- revNp{var{'l; 'r}} }

interactive revNp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- revNp{mk_bterm{'d; 'op; 'st}} }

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

(* tyok by node, for the programs (one unrolling of tyok at a closed constructor). *)
interactive tyok_app_intro :
   [wf] sequent { <H> >- 'a1 in BTerm } -->
   [wf] sequent { <H> >- 'a2 in BTerm } -->
   sequent { <H> >- tyok{'a1} = btrue in bool } -->
   sequent { <H> >- tyok{'a2} = btrue in bool } -->
   sequent { <H> >- tyok{e_app{'a1; 'a2}} = btrue in bool }

interactive tyok_fix_intro :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   [wf] sequent { <H> >- bind{f. bind{x. 'e['f; 'x]}} in BTerm } -->
   sequent { <H> >- is_tyterm{'t1} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'t2} = btrue in bool } -->
   sequent { <H> >- tyok{'t1} = btrue in bool } -->
   sequent { <H> >- tyok{'t2} = btrue in bool } -->
   sequent { <H> >- tyok{bind{f. bind{x. 'e['f; 'x]}}} = btrue in bool } -->
   sequent { <H> >- tyok{a_fix{'t1; 't2; f, x. 'e['f; 'x]}} = btrue in bool }

interactive tyok_tok_intro :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm{'t} = btrue in bool } -->
   sequent { <H> >- tyok{'t} = btrue in bool } -->
   sequent { <H> >- tyok{a_tvar{'t}} = btrue in bool }

interactive is_tyterm_int :
   sequent { <H> >- is_tyterm{ty_int} = btrue in bool }

interactive tyok_int :
   sequent { <H> >- tyok{ty_int} = btrue in bool }

interactive tyok_lit0 :
   sequent { <H> >- tyok{lit0} = btrue in bool }

interactive tyok_let_intro :
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- bind{x. 'e2['x]} in BTerm } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- tyok{'ty} = btrue in bool } -->
   sequent { <H> >- tyok{'e1} = btrue in bool } -->
   sequent { <H> >- tyok{bind{x. 'e2['x]}} = btrue in bool } -->
   sequent { <H> >- tyok{e_let{'ty; 'e1; x. 'e2['x]}} = btrue in bool }

interactive tyok_ret_intro :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tyok{'a} = btrue in bool } -->
   sequent { <H> >- tyok{e_ret{'a}} = btrue in bool }

interactive tyok_lam_intro :
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- bind{x. 'e['x]} in BTerm } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- tyok{'ty} = btrue in bool } -->
   sequent { <H> >- tyok{bind{x. 'e['x]}} = btrue in bool } -->
   sequent { <H> >- tyok{a_lam{'ty; x. 'e['x]}} = btrue in bool }

interactive tyok_if_intro :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- tyok{'a} = btrue in bool } -->
   sequent { <H> >- tyok{'e1} = btrue in bool } -->
   sequent { <H> >- tyok{'e2} = btrue in bool } -->
   sequent { <H> >- tyok{e_if{'a; 'e1; 'e2}} = btrue in bool }

interactive tyok_prim_intro :
   [wf] sequent { <H> >- mk_term{'p; nil} in BTerm } -->
   [wf] sequent { <H> >- 'args in BTerm } -->
   sequent { <H> >- is_node{mk_term{'p; nil}} = btrue in bool } -->
   sequent { <H> >- tyok{mk_term{'p; nil}} = btrue in bool } -->
   sequent { <H> >- tyok{'args} = btrue in bool } -->
   sequent { <H> >- tyok{a_prim{'p; 'args}} = btrue in bool }

interactive tyok_acons_intro :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'r in BTerm } -->
   sequent { <H> >- tyok{'a} = btrue in bool } -->
   sequent { <H> >- tyok{'r} = btrue in bool } -->
   sequent { <H> >- tyok{args_cons{'a; 'r}} = btrue in bool }

interactive tyok_anil :
   sequent { <H> >- tyok{args_nil} = btrue in bool }

interactive tyok_b0_intro :
   [wf] sequent { <H> >- 'n in BTerm } -->
   sequent { <H> >- tyok{'n} = btrue in bool } -->
   sequent { <H> >- tyok{num_b0{'n}} = btrue in bool }

interactive tyok_b1_intro :
   [wf] sequent { <H> >- 'n in BTerm } -->
   sequent { <H> >- tyok{'n} = btrue in bool } -->
   sequent { <H> >- tyok{num_b1{'n}} = btrue in bool }

interactive tyok_numz :
   sequent { <H> >- tyok{num_z} = btrue in bool }

interactive tyok_arrow_intro :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- tyok{'t1} = btrue in bool } -->
   sequent { <H> >- tyok{'t2} = btrue in bool } -->
   sequent { <H> >- tyok{ty_arrow{'t1; 't2}} = btrue in bool }

interactive is_tyterm_arrow_intro :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- is_tyterm{'t1} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'t2} = btrue in bool } -->
   sequent { <H> >- is_tyterm{ty_arrow{'t1; 't2}} = btrue in bool }

interactive tyok_k2 :
   sequent { <H> >- tyok{k2} = btrue in bool }

interactive tyok_k1 :
   sequent { <H> >- tyok{k1} = btrue in bool }

interactive tyok_k3 :
   sequent { <H> >- tyok{k3} = btrue in bool }

interactive tyok_k4 :
   sequent { <H> >- tyok{k4} = btrue in bool }

interactive tyok_k5 :
   sequent { <H> >- tyok{k5} = btrue in bool }

(* FORWARD: tyok of an instance (preservation in group D steps into subst{e; v}).  A variable that an
   instance reaches becomes a closed entry under the binders that remain, so tyok needs WEAKENING
   (tyok_bindn_closed). *)
interactive bindn_mk_aux :
   sequent { <H> >- all m: nat. all dd: nat. all ll: list. bind{'m; mk_bterm{'dd; 'op; 'll}} ~ mk_bterm{'dd +@ 'm; 'op; map{y. bind{'m; 'y}; 'll}} }

(* Weakening for a closed term, from the reverse lemma: substl of bind{m; s} by any m tokens is s. *)
interactive tyok_bindn_closed :
   [wf] sequent { <H> >- 's in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- tyok{'s} = btrue in bool } -->
   sequent { <H> >- tyok{bind{'m; 's}} = btrue in bool }

interactive substl_p_wf :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} <= bdepth{'x} } -->
   sequent { <H> >- substl{'x; 's} in BTerm }

interactive substl_p_wf2 'k :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- length{'s} +@ 'k = bdepth{'x} in int } -->
   sequent { <H> >- substl{'x; 's} in BTerm }

define unfold_fwdTp : fwdTp{'c} <--> all k: nat. all s: list{BTerm{0}}. (length{'s} +@ 'k = bdepth{'c} in int => (is_tyterm{'c} = btrue in bool => is_tyterm{substl{'c; 's}} = btrue in bool))
define unfold_fwdNp : fwdNp{'c} <--> all k: nat. all s: list{BTerm{0}}. (length{'s} +@ 'k = bdepth{'c} in int => (is_node{'c} = btrue in bool => is_node{substl{'c; 's}} = btrue in bool))
define unfold_fwdKp : fwdKp{'c} <--> all k: nat. all s: list{BTerm{0}}. (length{'s} +@ 'k = bdepth{'c} in int => (all_list{'s; x. tyok{'x} = btrue in bool} => (tyok{'c} = btrue in bool => tyok{substl{'c; 's}} = btrue in bool)))

interactive fwdTp_use 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- fwdTp{'c} } -->
   sequent { <H> >- length{'s} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{'c} = btrue in bool => is_tyterm{substl{'c; 's}} = btrue in bool }

interactive fwdNp_use 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- fwdNp{'c} } -->
   sequent { <H> >- length{'s} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_node{'c} = btrue in bool => is_node{substl{'c; 's}} = btrue in bool }

interactive fwdTp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- fwdTp{var{'l; 'r}} }

interactive fwdTp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. fwdTp{'c}} } -->
   sequent { <H> >- fwdTp{mk_bterm{'d; 'op; 'st}} }

interactive fwdNp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- fwdNp{var{'l; 'r}} }

interactive fwdNp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- fwdNp{mk_bterm{'d; 'op; 'st}} }

interactive is_tyterm_fwdp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- fwdTp{'c} }

interactive is_node_fwdp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- fwdNp{'c} }

interactive is_tyterm_fwdu 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- length{'s} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_tyterm{'c} = btrue in bool => is_tyterm{substl{'c; 's}} = btrue in bool }

interactive is_node_fwdu 'k :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- length{'s} +@ 'k = bdepth{'c} in int } -->
   sequent { <H> >- is_node{'c} = btrue in bool => is_node{substl{'c; 's}} = btrue in bool }

interactive typos_fwdp 'd 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'd = length{'s} +@ 'k in int } -->
   sequent { <H> >- typos{'op; 'st} = btrue in bool => typos{'op; map{x. substl{'x; 's}; 'st}} = btrue in bool }

interactive fwdKp_use2 'k 'j 'd :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'j in nat } -->
   [wf] sequent { <H> >- 'd in int } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- fwdKp{'c} } -->
   sequent { <H> >- length{'s} +@ 'k = 'd in int } -->
   sequent { <H> >- 'd +@ 'j = bdepth{'c} in int } -->
   sequent { <H> >- all_list{'s; x. tyok{'x} = btrue in bool} } -->
   sequent { <H> >- tyok{'c} = btrue in bool => tyok{substl{'c; 's}} = btrue in bool }

interactive fwdKp_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- fwdKp{var{'l; 'r}} }

interactive fwdKp_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. fwdKp{'c}} } -->
   sequent { <H> >- fwdKp{mk_bterm{'d; 'op; 'st}} }

interactive tyok_fwdp :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- fwdKp{'c} }

(* The two instances a step makes. *)
interactive tyok_subst1 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 1 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tyok{'v} = btrue in bool } -->
   sequent { <H> >- tyok{subst{'e; 'v}} = btrue in bool }

interactive tyok_subst2 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 2 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tyok{'f} = btrue in bool } -->
   sequent { <H> >- tyok{'v} = btrue in bool } -->
   sequent { <H> >- tyok{subst{subst{'e; 'f}; 'v}} = btrue in bool }
