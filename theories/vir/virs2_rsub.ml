(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: the CONVERSE of virl1_tsub's token replacement, for the binder
 * INTRODUCTION rules.  virl1_tsub proves: a closed term typed (atom mode) as a binder's token may replace the token,
 * and every inl result of tc is kept.  Here the other way: the token may replace such a term, provided the term
 * behaves as a token does everywhere else the checker can meet it (expression mode and the prim branch's two bodies
 * give inr: ratom).  The case lemmas of virl1_tsub are direction-free and are reused; the motives, their uses, the
 * prim case, the node cases and the induction are mirrored; the variable case is new.
 *)
extends Virs2_fix

open Basic_tactics

doc terms

(* v meets the checker as a token does outside atom mode. *)
define unfold_ratom : ratom{'v} <-->
   ((tc{btrue; 'v} = inr{it} in BTerm{0} + unit) &
    ((all p: Operator. all t1: BTerm{0}. tcRest{'p; 't1; 'v} = inr{it} in BTerm{0} + unit) &
     (all p: Operator. tcArgs{'p; 'v} = inr{it} in BTerm{0} + unit)))

define unfold_ragree : ragree{'s; 'tau} <-->
   (agree{'s; 'tau} & all i: nat. ('i < length{'s} => ratom{nth{'s; 'i}}))

(* The motives, sides exchanged: every inl result with s is the result with the tokens. *)
define unfold_rsubP : rsubP{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (ragree{'s; 'tau} => all m: bool. all R: BTerm{0}.
         (tc{'m; substl{'t; 's}} = inl{'R} in BTerm{0} + unit =>
            tc{'m; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit))))

define unfold_rsubRest : rsubRest{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (ragree{'s; 'tau} => all p: Operator. all t1: BTerm{0}. all R: BTerm{0}.
         (tcRest{'p; 't1; substl{'t; 's}} = inl{'R} in BTerm{0} + unit =>
            tcRest{'p; 't1; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit))))

define unfold_rsubArgs : rsubArgs{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}. all s: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (ragree{'s; 'tau} => all p: Operator. all R: BTerm{0}.
         (tcArgs{'p; substl{'t; 's}} = inl{'R} in BTerm{0} + unit =>
            tcArgs{'p; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit))))

doc rules

interactive ratom_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- ratom{'v} Type }

interactive ragree_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- ragree{'s; 'tau} Type }

(* A token is an ratom. *)
interactive ratom_tok :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- ratom{a_tvar{'ty}} }

interactive ragree_snoc :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- ragree{append{'s; cons{a_tvar{'ty}; nil}}; append{'tau; cons{'ty; nil}}} }

(* THE VARIABLE CASE, the new reasoning: an ratom typed ty in atom mode has every inl result its token has. *)
interactive rvar_core 'v :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- ratom{'v} } -->
   sequent { <H> >- tc{'m; 'v} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; a_tvar{'ty}} = inl{'R} in BTerm{0} + unit }

interactive rrest_core 'v 'p 't1 :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'X in BTerm{0} + unit } -->
   sequent { <H> >- ratom{'v} } -->
   sequent { <H> >- tcRest{'p; 't1; 'v} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- 'X = inl{'R} in BTerm{0} + unit }

interactive rargs_core 'v 'p :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'X in BTerm{0} + unit } -->
   sequent { <H> >- ratom{'v} } -->
   sequent { <H> >- tcArgs{'p; 'v} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- 'X = inl{'R} in BTerm{0} + unit }

interactive rsubP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubP{var{'l; 'r}} }

interactive rsubRest_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubRest{var{'l; 'r}} }

interactive rsubArgs_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubArgs{var{'l; 'r}} }

(* The motives, used at a child. *)
interactive rsubP_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- rsubP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; substl{'c; 's}} = inl{'R} in BTerm{0} + unit => tc{'m; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit) }

interactive rsubP_use1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- rsubP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; subst{substl{'c; 's}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit => tc{'m; subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit) }

interactive rsubP_use2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- rsubP{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- all R: BTerm{0}. (tc{'m; subst{subst{substl{'c; 's}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit => tc{'m; subst{subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit) }

interactive rsubRest_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- rsubRest{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tcRest{'p; 't1; substl{'c; 's}} = inl{'R} in BTerm{0} + unit => tcRest{'p; 't1; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit) }

interactive rsubArgs_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- rsubArgs{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- ragree{'s; 'tau} } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all R: BTerm{0}. (tcArgs{'p; substl{'c; 's}} = inl{'R} in BTerm{0} + unit => tcArgs{'p; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit) }

(* The prim branch, sides exchanged. *)
interactive rsub_prim_case :
   [wf] sequent { <H> >- 'c0 in BTerm } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- is_node{'c0} = btrue in bool } -->
   sequent { <H> >- bdepth{'c0} = length{'tau} in int } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all p: Operator. all R: BTerm{0}. (tcArgs{'p; 'a1} = inl{'R} in BTerm{0} + unit => tcArgs{'p; 'a2} = inl{'R} in BTerm{0} + unit) } -->
   sequent { <H> >- all R: BTerm{0}. (dest_bterm{substl{'c0; 's}; l1, r1. inr{it}; d1, p, st1. tcArgs{'p; 'a1}} = inl{'R} in BTerm{0} + unit => dest_bterm{substl{'c0; map{y. a_tvar{'y}; 'tau}}; l1, r1. inr{it}; d1, p, st1. tcArgs{'p; 'a2}} = inl{'R} in BTerm{0} + unit) }

interactive rsubRest_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'c}} } -->
   sequent { <H> >- rsubRest{mk_bterm{'d; 'op; 'st}} }

interactive rsubArgs_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubRest{'c}} } -->
   sequent { <H> >- rsubArgs{mk_bterm{'d; 'op; 'st}} }

interactive rsubP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubArgs{'c}} } -->
   sequent { <H> >- rsubP{mk_bterm{'d; 'op; 'st}} }

interactive rsub_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- rsubP{'t} & rsubRest{'t} & rsubArgs{'t} }

(* THE CONVERSE TOKEN LEMMA: in a tyok body of one binder, the binder's token may replace a closed ratom the
   checker types (atom mode) at the binder's type, and every inl result of tc is kept.  The fix form, two. *)
interactive rsubst_lemma 'ty 'v :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 1 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- ratom{'v} } -->
   sequent { <H> >- tc{'m; subst{'e; 'v}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{'e; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit }

interactive rsubst_lemma2 'ty1 'ty2 'f 'v :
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
   sequent { <H> >- ratom{'f} } -->
   sequent { <H> >- ratom{'v} } -->
   sequent { <H> >- tc{'m; subst{subst{'e; 'f}; 'v}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc{'m; subst{subst{'e; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit }
