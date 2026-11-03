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
