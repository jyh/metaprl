(*
 * O95 VIR L2, the MetaPRL arm: ADEQUACY of L1's meaning den (the halting direction), proved HERE (no virl1_* edit)
 * because CONS clause 3 direction (ii) needs it.  LOCAL UNCOUNTED DRAFT.
 *
 * If den{e} halts at v, e reaches a terminal e1 with retval{e1} = inl{v}.  By fixpoint induction (fix_intro) at
 * adqT1, whose codomain at e is the subset of BTerm{0} results that e reaches: adm{adqT1} by adm_fun, adm_bar and
 * adm_bterm_sub (Itt_bar_bset).  ⚠️ So Itt_bar_bset ENTERS L2's trusted base with this file (pre-announced
 * 2026-11-04 01:3x; vir: counted BESIDE Y1).  The let clause goes through bar_wdt (L1's let forces its bound
 * value with ONE weak_dest_terms, den_seq), where virl2_adeq's went through bar_spread.
 *)
extends Virl2_cons
extends Itt_bar_bset

open Basic_tactics

(* r is the result e reaches: an L1 run of e ends at a terminal e1 that returns r. *)
(* e reaches e1: an L1 run of e ends at e1 (virl2_step's reach, at L1). *)
define unfold_reach1 : reach1{'e; 'e1} <--> (exst n: nat. l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit)

interactive reach1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e1} in univ[1:l] }

define unfold_adq1 : adq1{'e; 'r} <-->
   (exst e1: BTerm{0}. (reach1{'e; 'e1} & is_terminal{'e1} = btrue in bool & retval{'e1} = inl{'r} in BTerm{0} + unit))

(* The value a closed term returns is typed (retv0_wf's argument, for L1's retval). *)
interactive retval0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- retval{'e} in BTerm{0} + unit }

define unfold_adqS1 : adqS1{'e} <--> {r: BTerm{0} | adq1{'e; 'r}}
define unfold_adqT1 : adqT1 <--> (e: BTerm{0} -> bar{adqS1{'e}})

interactive adq1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{0} } -->
   sequent { <H> >- "type"{adq1{'e; 'r}} }

interactive adqS1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "type"{adqS1{'e}} }

interactive adm_adqS1 {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- adm{adqS1{'e}} }

interactive adqT1_wf {| intro [] |} : sequent { <H> >- "type"{adqT1} }

interactive adm_adqT1 {| intro [] |} : sequent { <H> >- adm{adqT1} }

interactive adq1_bot :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1bot in bar{adqS1{'e}} }

(* THE L1 RUN KIT (virl2_adeq's, at L1: a configuration is a closed term, l1iter / l1step / is_terminal / retval). *)

interactive adq1_app 'E :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- 'E 'e in bar{adqS1{'e}} }

interactive reach1_refl :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e} }

interactive iter1_front 'e :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- l1iter{'n +@ 1; 'e} = l1iter{'n; 'e1} in BTerm{0} + unit }

interactive reach1_step 'e1 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- reach1{'e1; 'd} } -->
   sequent { <H> >- reach1{'e; 'd} }

interactive iter1_add :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- l1iter{'n +@ 'm; 'e} = l1iter{'m; 'e1} in BTerm{0} + unit }

interactive reach1_trans 'e1 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e1} } -->
   sequent { <H> >- reach1{'e1; 'e2} } -->
   sequent { <H> >- reach1{'e; 'e2} }

interactive reach1_snoc 'e1 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e1} } -->
   sequent { <H> >- is_terminal{'e1} = bfalse in bool } -->
   sequent { <H> >- l1step{'e1} = inl{'e2} in BTerm{0} + unit } -->
   sequent { <H> >- reach1{'e; 'e2} }

interactive iter1_term :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- l1iter{'k; 'e1} = inl{'e1} in BTerm{0} + unit }

interactive inl_inj1 :
   sequent { <H> >- inl{'a} = inl{'b} in BTerm{0} + unit } -->
   sequent { <H> >- 'a = 'b in BTerm{0} }

interactive det1_aux 'e 'n 'n1 :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n1 in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- l1iter{'n1; 'e} = inl{'e2} in BTerm{0} + unit } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- 'n <= 'n1 } -->
   sequent { <H> >- 'e1 = 'e2 in BTerm{0} }

interactive reach1_det 'e :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e1} } -->
   sequent { <H> >- reach1{'e; 'e2} } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- is_terminal{'e2} = btrue in bool } -->
   sequent { <H> >- 'e1 = 'e2 in BTerm{0} }

(* A result of a term e reaches is a result of e; then its partial form (one step, and many). *)
interactive adq1_rstep 'e1 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{0} } -->
   sequent { <H> >- reach1{'e; 'e1} } -->
   sequent { <H> >- adq1{'e1; 'r} } -->
   sequent { <H> >- adq1{'e; 'r} }

interactive adq1_reach 'e1 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't in bar{adqS1{'e1}} } -->
   sequent { <H> >- reach1{'e; 'e1} } -->
   sequent { <H> >- 't in bar{adqS1{'e}} }

(* A boolean the case split asserted, as an equality (for rewriting a step equation). *)
interactive asrt_true1 :
   sequent { <H> >- "assert"{'t} } -->
   sequent { <H> >- 't = btrue in bool }

interactive asrt_false1 :
   [wf] sequent { <H> >- 't in bool } -->
   sequent { <H> >- "assert"{bnot{'t}} } -->
   sequent { <H> >- 't = bfalse in bool }

(* The clauses at a closed node of their operator, into the results that node reaches (virl2_adeq's adqn_*, at L1). *)
interactive adq1n_ret 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v. 'v; x. l1bot} in bar{adqS1{mk_bterm{0; ret_op; 'st}}} }

interactive adq1n_if 'st :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v.
      ifthenelse{is_true{'v}; 'E hd{tl{'st}}; ifthenelse{is_false{'v}; 'E hd{tl{tl{'st}}}; l1bot}}; x. l1bot} in bar{adqS1{mk_bterm{0; if_op; 'st}}} }

(* THE CONTINUATION CLAUSE: E at the term e steps to.  The app clause IS one (app_k), with no wf of a substitution owed. *)
interactive adq1k 'e :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool } -->
   sequent { <H> >- decide{l1step{'e}; e1. 'E 'e1; x. l1bot} in bar{adqS1{'e}} }

interactive app_k 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v.
            dest_bterm{'f; l2, r2. l1bot; d2, op2, st2.
               ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'v};
               ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'f}; 'v};
               l1bot}}};
            x. l1bot}; x. l1bot} ~ decide{l1step{mk_bterm{0; app_op; 'st}}; e1. 'E 'e1; x. l1bot} }

interactive adq1n_app 'st :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v.
            dest_bterm{'f; l2, r2. l1bot; d2, op2, st2.
               ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'v};
               ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'f}; 'v};
               l1bot}}};
            x. l1bot}; x. l1bot} in bar{adqS1{mk_bterm{0; app_op; 'st}}} }

(* THE LET CLAUSE'S STEPS AT L1 (virl2_adeq's letm_cong / letm_term, with no store). *)
interactive_rw letm_cong1 :
   ('e1 in BTerm) --> (is_terminal{'e1} = bfalse in bool) -->
   l1step{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} <-->
   decide{l1step{'e1}; e. inl{mk_term{let_op; 'ty :: 'e :: 'b :: nil}}; x. inr{it}}

interactive_rw letm_term1 :
   ('e1 in BTerm) --> (is_terminal{'e1} = btrue in bool) -->
   l1step{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} <-->
   decide{retval{'e1}; v. inl{subst{'b; 'v}}; x. inr{it}}

(* A run of the bound term lifts to a run of the let (virl2_adeq's let_lift, at L1). *)
interactive let1_lift_aux :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- all k: nat. all c0: BTerm{0}. (l1iter{'k; 'e1} = inl{'c0} in BTerm{0} + unit =>
      reach1{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}; mk_term{let_op; 'ty :: 'c0 :: 'b :: nil}}) }

interactive let1_lift 'n :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- l1iter{'n; 'e1} = inl{'e2} in BTerm{0} + unit } -->
   sequent { <H> >- reach1{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}; mk_term{let_op; 'ty :: 'e2 :: 'b :: nil}} }

(* A result r of the bound term: the body at r is a partial result of the let (the bound run lifted, then one step). *)
interactive let1_res :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'r in BTerm{0} } -->
   sequent { <H> >- adq1{'e1; 'r} } -->
   sequent { <H> >- 'E subst{'b; 'r} in bar{adqS1{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} }

(* THE LET CLAUSE: L1's let forces E(e1) by ONE weak_dest_terms (bar_wdt). *)
interactive adq1n_let 'st :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- weak_dest_terms{'E hd{tl{'st}}; 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}; y. 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}}
      in bar{adqS1{mk_bterm{0; let_op; 'st}}} }

(* Phi maps a partial member of adqT1 to a partial result of every closed term (the dispatch over l1phi's clauses). *)
interactive adq1_phi :
   [wf] sequent { <H> >- 'E in bar{adqT1} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1phi{'E; 'e} in bar{adqS1{'e}} }

(* THE FIXPOINT INDUCTION: den's fix is a partial member of adqT1. *)
interactive den_fix_adq1 : sequent { <H> >- fix{E. lambda{e. l1phi{'E; 'e}}} in bar{adqT1} }

(* L1 ADEQUACY, the halting direction: if den{e} halts, e's L1 run reaches a terminal that returns den{e}. *)
interactive den_adequate :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- halts{den{'e}} } -->
   sequent { <H> >- squash{adq1{'e; den{'e}}} }

(* THE BRIDGE: at a closed terminal L1 term, L2's retv returns what L1's retval returns (a2sq at its one child). *)
interactive retv_of_retval :
   [wf] sequent { <H> >- 'e1 in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e1} = 0 in int } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- retval{'e1} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- retv{'e1} = inl{'v} in BTerm + unit }

(* CONS CLAUSE 3, DIRECTION (ii): if den{e} halts, den2 at (e, s) equals the pair (den{e}, s) in bar.  Stated as ONE bar equality:
 * no rule here takes a halting member across an equality in bar{BTerm{0} * Store} (bar_halts wants a valuetype, and Store has
 * none), so co-halting is the equality's, not a separate halts{den2} conjunct (the REPRESENTATION DEVIATION, DECLARATIONS-L2). *)
interactive cons3_ii 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- halts{den{'e}} } -->
   sequent { <H> >- den2{'e; 's} = (den{'e}, 's) in bar{BTerm{0} * Store} }
