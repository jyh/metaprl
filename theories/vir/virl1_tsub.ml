(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 section 4, plan group C: token
 * replacement, the checker's form of the substitution lemma.
 *
 * A binder is entered by a typed token, so Gamma |- e : ty is tc on e with
 * tokens for its outer binders.  The lemma: replacing those tokens by closed
 * terms the checker types the same (in atom mode) keeps every inl result of
 * tc.  It holds on terms whose type positions hold type terms (tyok,
 * virl1_subst), and is proved Tait-style over the token list, as A4 was.
 *
 * Uniqueness of typing is free (tc is a function).  Weakening is free (there is
 * no Gamma: a binder is a token).  Neither is stated as a lemma.
 *)
extends Virl1_subst

open Basic_tactics

(* s replaces the tokens of tau: each entry is typed, in atom mode, as its token. *)
define unfold_agree : agree{'s; 'tau} <-->
   (length{'s} = length{'tau} in int) &
   all i: nat. ('i < length{'s} => ('i < length{'tau} =>
      tc{bfalse; nth{'s; 'i}} = inl{nth{'tau; 'i}} in BTerm{0} + unit))

(* The motive: on a tyok term, every inl result with tokens is the result with s. *)
define unfold_subP : subP{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (agree{'s; 'tau} => all m: bool. all R: BTerm{0}.
         (tc{'m; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit =>
            tc{'m; substl{'t; 's}} = inl{'R} in BTerm{0} + unit))))

(* The prim branch's two bodies (virl1_atom's tcRest and tcArgs), the same way. *)
define unfold_subRest : subRest{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (agree{'s; 'tau} => all p: Operator. all t1: BTerm{0}. all R: BTerm{0}.
         (tcRest{'p; 't1; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit =>
            tcRest{'p; 't1; substl{'t; 's}} = inl{'R} in BTerm{0} + unit))))

define unfold_subArgs : subArgs{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (agree{'s; 'tau} => all p: Operator. all R: BTerm{0}.
         (tcArgs{'p; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit =>
            tcArgs{'p; substl{'t; 's}} = inl{'R} in BTerm{0} + unit))))

interactive agree_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- agree{'s; 'tau} Type }

(* A token in expression mode, and as the prim branch's argument or rest node. *)
interactive_rw tc_tok_e :
   ('ty in BTerm{0}) -->
   tc{btrue; a_tvar{'ty}} <--> inr{it}

interactive_rw tcRest_tok :
   ('ty in BTerm{0}) -->
   tcRest{'p; 't1; a_tvar{'ty}} <--> inr{it}

interactive_rw tcArgs_tok :
   ('ty in BTerm{0}) -->
   tcArgs{'p; a_tvar{'ty}} <--> inr{it}

(* Extending both lists by a binder's token keeps them in agreement. *)
interactive agree_snoc :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- agree{append{'s; cons{a_tvar{'ty}; nil}}; append{'tau; cons{'ty; nil}}} }

(* A variable: its token types as the entry of s that replaces it. *)
interactive subP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- subP{var{'l; 'r}} }

interactive subRest_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- subRest{var{'l; 'r}} }

interactive subArgs_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- subArgs{var{'l; 'r}} }

(* Congruences for the checker's two connectives. *)
interactive dec_cong :
   [wf] sequent { <H> >- 'x1 in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} + unit } -->
   [wf] sequent { <H>; t: BTerm{0} >- 'F['t] in BTerm{0} + unit } -->
   [wf] sequent { <H>; t: BTerm{0} >- 'G['t] in BTerm{0} + unit } -->
   sequent { <H> >- all a: BTerm{0}. ('x1 = inl{'a} in BTerm{0} + unit => 'x2 = inl{'a} in BTerm{0} + unit) } -->
   sequent { <H> >- all t: BTerm{0}. all R: BTerm{0}. ('F['t] = inl{'R} in BTerm{0} + unit => 'G['t] = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{'x1; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit =>
      decide{'x2; t. 'G['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit) }

interactive ite_cong :
   [wf] sequent { <H> >- 'b in bool } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} + unit } -->
   sequent { <H> >- all R: BTerm{0}. ('x1 = inl{'R} in BTerm{0} + unit => 'x2 = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (ifthenelse{'b; 'x1; inr{it}} = inl{'R} in BTerm{0} + unit =>
      ifthenelse{'b; 'x2; inr{it}} = inl{'R} in BTerm{0} + unit) }

(* The checker on a node in expression mode, one unrolling. *)
interactive_rw tc_expr_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   tc{btrue; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; ret_op}; tc{bfalse; hd{'st}};
   ifthenelse{is_same_op{'op; let_op};
      decide{tc{btrue; hd{tl{'st}}}; t1.
         ifthenelse{ty_eq{'t1; hd{'st}}; tc{btrue; subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}}; inr{it}}; x. inr{it}};
   ifthenelse{is_same_op{'op; app_op};
      decide{tc{bfalse; hd{'st}}; tfun. decide{tc{bfalse; hd{tl{'st}}}; targ.
         tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}};
   ifthenelse{is_same_op{'op; if_op};
      decide{tc{bfalse; hd{'st}}; tb. decide{tc{btrue; hd{tl{'st}}}; t1. decide{tc{btrue; hd{tl{tl{'st}}}}; t2.
         ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}};
         x. inr{it}}; x. inr{it}}; x. inr{it}};
   inr{it}}}}}

(* A tyok node: its type positions, and each of its first three children. *)
interactive tyok_typos 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- typos{'op; 'st} = btrue in bool }

interactive tyok_kid0 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- tyok{hd{'st}} = btrue in bool }

interactive tyok_kid1 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- 2 <= length{'st} } -->
   sequent { <H> >- tyok{hd{tl{'st}}} = btrue in bool }

interactive tyok_kid2 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- 3 <= length{'st} } -->
   sequent { <H> >- tyok{hd{tl{tl{'st}}}} = btrue in bool }

(* Closed instances. *)
interactive substl0_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = length{'s} in int } -->
   sequent { <H> >- substl{'x; 's} in BTerm{0} }

interactive subst1_0_wf :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'u in BTerm{0} } -->
   sequent { <H> >- bdepth{'x} = length{'s} +@ 1 in int } -->
   sequent { <H> >- subst{substl{'x; 's}; 'u} in BTerm{0} }

interactive subst2_0_wf :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'u1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'u2 in BTerm{0} } -->
   sequent { <H> >- bdepth{'x} = length{'s} +@ 2 in int } -->
   sequent { <H> >- subst{subst{substl{'x; 's}; 'u1}; 'u2} in BTerm{0} }

(* The motives, used at a child (no binder, one binder, two binders). *)
interactive subP_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- subP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => tc{'m; substl{'c; 's}} = inl{'R} in BTerm{0} + unit) }

interactive subP_use1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- subP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit => tc{'m; subst{substl{'c; 's}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit) }

interactive subP_use2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- subP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; subst{subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit => tc{'m; subst{subst{substl{'c; 's}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit) }

interactive subRest_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- subRest{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tcRest{'p; 't1; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => tcRest{'p; 't1; substl{'c; 's}} = inl{'R} in BTerm{0} + unit) }

interactive subArgs_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- subArgs{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- agree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tcArgs{'p; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => tcArgs{'p; substl{'c; 's}} = inl{'R} in BTerm{0} + unit) }

(* The checker's branches, over closed children: each keeps inl results. *)
interactive sub_app_case :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{0} } -->
   sequent { <H> >- all R: BTerm{0}. (tc{bfalse; 'a1} = inl{'R} in BTerm{0} + unit => tc{bfalse; 'b1} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (tc{bfalse; 'a2} = inl{'R} in BTerm{0} + unit => tc{bfalse; 'b2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{tc{bfalse; 'a1}; tfun. decide{tc{bfalse; 'a2}; targ. tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit => decide{tc{bfalse; 'b1}; tfun. decide{tc{bfalse; 'b2}; targ. tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit) }

interactive sub_if_case :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'f1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'f2 in BTerm{0} } -->
   sequent { <H> >- all R: BTerm{0}. (tc{bfalse; 'a} = inl{'R} in BTerm{0} + unit => tc{bfalse; 'b} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'e1} = inl{'R} in BTerm{0} + unit => tc{btrue; 'f1} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'e2} = inl{'R} in BTerm{0} + unit => tc{btrue; 'f2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{tc{bfalse; 'a}; tb. decide{tc{btrue; 'e1}; t1. decide{tc{btrue; 'e2}; t2. ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit => decide{tc{bfalse; 'b}; tb. decide{tc{btrue; 'f1}; t1. decide{tc{btrue; 'f2}; t2. ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit) }

interactive sub_let_case :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'e1} = inl{'R} in BTerm{0} + unit => tc{btrue; 'e2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'x1} = inl{'R} in BTerm{0} + unit => tc{btrue; 'x2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{tc{btrue; 'e1}; t1. ifthenelse{ty_eq{'t1; 'ty}; tc{btrue; 'x1}; inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit => decide{tc{btrue; 'e2}; t1. ifthenelse{ty_eq{'t1; 'ty}; tc{btrue; 'x2}; inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit) }

interactive sub_lam_case :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'x1} = inl{'R} in BTerm{0} + unit => tc{btrue; 'x2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{tc{btrue; 'x1}; t2. inl{ty_arrow{'ty; 't2}}; x. inr{it}} = inl{'R} in BTerm{0} + unit => decide{tc{btrue; 'x2}; t2. inl{ty_arrow{'ty; 't2}}; x. inr{it}} = inl{'R} in BTerm{0} + unit) }

interactive sub_fix_case :
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} } -->
   sequent { <H> >- all R: BTerm{0}. (tc{btrue; 'x1} = inl{'R} in BTerm{0} + unit => tc{btrue; 'x2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (decide{tc{btrue; 'x1}; t2. ifthenelse{ty_eq{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit => decide{tc{btrue; 'x2}; t2. ifthenelse{ty_eq{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}} = inl{'R} in BTerm{0} + unit) }

(* Instantiating all outer binders of a node by closed terms: a closed node, same operator. *)
interactive substl_node :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'd = length{'s} in int } -->
   sequent { <H> >- substl{mk_bterm{'d; 'op; 'st}; 's} ~ mk_bterm{0; 'op; map{x. substl{'x; 's}; 'st}} }

interactive substl_node_list 'd 'op :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'd = length{'s} in int } -->
   sequent { <H> >- map{x. substl{'x; 's}; 'st} in list{BTerm} }

interactive substl_node_shapes 'd :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'd = length{'s} in int } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; map{x. substl{'x; 's}; 'st}} }

interactive_rw dest_substl_mk :
   ('s in list{BTerm{0}}) --> ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) -->
   compatible_shapes{'d; shape{'op}; 'st} --> ('d = length{'s} in int) -->
   dest_bterm{substl{mk_bterm{'d; 'op; 'st}; 's}; l, r. 'A['l; 'r]; d1, o, s1. 'B['d1; 'o; 's1]} <-->
      'B[0; 'op; map{x. substl{'x; 's}; 'st}]

(* A variable is not a node. *)
interactive_rw is_node_var :
   ('l in nat) --> ('r in nat) -->
   is_node{var{'l; 'r}} <--> bfalse

(* The prim branch: its operator child is a node, so both instances are the same operator. *)
interactive sub_prim_case :
   [wf] sequent { <H> >- 'c0 in BTerm } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- is_node{'c0} = btrue in bool } -->
   sequent { <H> >- bdepth{'c0} = length{'tau} in int } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all p: Operator. all R: BTerm{0}. (tcArgs{'p; 'a1} = inl{'R} in BTerm{0} + unit => tcArgs{'p; 'a2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (dest_bterm{substl{'c0; map{y. a_tvar{'y}; 'tau}}; l1, r1. inr{it}; d1, p, st1. tcArgs{'p; 'a1}} = inl{'R} in BTerm{0} + unit => dest_bterm{substl{'c0; 's}; l1, r1. inr{it}; d1, p, st1. tcArgs{'p; 'a2}} = inl{'R} in BTerm{0} + unit) }

(* The two prim bodies on a node, and the checker on a node. *)
interactive subRest_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. subP{'c}} } -->
   sequent { <H> >- subRest{mk_bterm{'d; 'op; 'st}} }

interactive subArgs_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. subP{'c}} } -->
   sequent { <H> >- all_list{'st; c. subRest{'c}} } -->
   sequent { <H> >- subArgs{mk_bterm{'d; 'op; 'st}} }

interactive subP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. subP{'c}} } -->
   sequent { <H> >- all_list{'st; c. subArgs{'c}} } -->
   sequent { <H> >- subP{mk_bterm{'d; 'op; 'st}} }

(* The induction. *)
interactive sub_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- subP{'t} & subRest{'t} & subArgs{'t} }

(* OBJECT-L1 section 4, the substitution lemma in the checker's form: in a tyok body of one
   binder, a closed term the checker types (atom mode) at the binder's type may replace the
   binder's token, and every inl result of tc is kept.  The fix form replaces two tokens. *)
interactive subst_lemma 'ty :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 1 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{'e; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{'e; 'v}} = inl{'R} in BTerm{0} + unit }

interactive subst_lemma2 'ty1 'ty2 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 2 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'f} = inl{'ty1} in BTerm{0} + unit } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'ty2} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{subst{'e; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{subst{'e; 'f}; 'v}} = inl{'R} in BTerm{0} + unit }
