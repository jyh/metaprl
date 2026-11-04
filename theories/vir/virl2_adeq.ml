(*
 * O95 VIR L2, the MetaPRL arm: ADEQUACY of den2 (OBJECT-L2 s6, DECLARATIONS D4), the halting direction,
 * LOCAL UNCOUNTED DRAFT (it rests on itt_bar_res's adm_res_set, posted 2026-11-04 00:4x before it was written,
 * which a non-author pass has not read).
 *
 * If den2c{c} halts, c reaches a terminal configuration (ret a, s') with aeval2 a = v and den2c{c} = (v, s').
 * By fixpoint induction (fix_intro) at the type adqT, whose codomain at c is the subset of results that c
 * reaches: adm{adqT} by adm_fun, adm_bar and adm_res_set.  The let clause uses the NON-dependent bar_spread:
 * the value and the store each carry a run of the first configuration to a terminal, and by determinism
 * (l2iter stops at a terminal) the two runs end at the same terminal.
 *)
extends Virl2_den
extends Virl2_rules
extends Itt_bar_res

open Basic_tactics

(* r is the result c reaches: a run of c ends at a terminal c1 whose value is fst r and whose store is snd r
 * (the triple's own notion of a terminal value, retv). *)
define unfold_adq : adq{'c; 'r} <-->
   (exst c1: BTerm{0} * Store. (reach{'c; 'c1} & is_terminal{fst{'c1}} = btrue in bool &
      retv{fst{'c1}} = inl{fst{'r}} in BTerm + unit & snd{'c1} = snd{'r} in Store))

(* The results c reaches, and the fixpoint-induction type: a partial meaning whose every halting result is reached. *)
define unfold_adqS : adqS{'c} <--> {r: BTerm{0} * Store | adq{'c; 'r}}
define unfold_adqT : adqT <--> (c: (BTerm{0} * Store) -> bar{adqS{'c}})

interactive adq_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'r in BTerm{0} * Store } -->
   sequent { <H> >- "type"{adq{'c; 'r}} }

interactive adqS_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- "type"{adqS{'c}} }

interactive adm_adqS {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- adm{adqS{'c}} }

interactive adqT_wf {| intro [] |} : sequent { <H> >- "type"{adqT} }

interactive adm_adqT {| intro [] |} : sequent { <H> >- adm{adqT} }

(* Divergence is in every adqS (fix_id_bar at an admissible type). *)
interactive adq_bot :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l1bot in bar{adqS{'c}} }

(* A partial member of adqT, applied. *)
interactive adq_app 'E :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- 'E 'c in bar{adqS{'c}} }

(* A run of the configuration c steps to, one step longer, is a run of c (iter_front, read forwards). *)
interactive reach_step 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach{'c1; 'd} } -->
   sequent { <H> >- reach{'c; 'd} }

(* A result of the configuration c steps to is a result of c: the predicate, then its partial form. *)
interactive adq_step 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'r in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- adq{'c1; 'r} } -->
   sequent { <H> >- adq{'c; 'r} }

interactive adq_front 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 't in bar{adqS{'c1}} } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 't in bar{adqS{'c}} }

(* THE CONTINUATION CLAUSE (app, if, eff): E at the configuration c steps to. *)
interactive adqk 'c :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- 'r ~ l2step{'c} } -->
   sequent { <H> >- den2k{'E; 'r} in bar{adqS{'c}} }

(* RUNS COMPOSE (for the let clause): a run continues from where it stopped; reach is transitive, extends by a step
 * at its end, and two runs of one configuration to terminals end at the same terminal. *)
interactive iter_add :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n +@ 'm; 'c} = l2iter{'m; 'c1} in (BTerm{0} * Store) + unit }

interactive reach_trans 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- reach{'c1; 'c2} } -->
   sequent { <H> >- reach{'c; 'c2} }

interactive reach_snoc 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- is_terminal{fst{'c1}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c1} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach{'c; 'c2} }

interactive iter_term_c :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l2iter{'k; 'c1} = inl{'c1} in (BTerm{0} * Store) + unit }

interactive det_aux 'c 'n 'n1 :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'n1 in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n1; 'c} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- 'n <= 'n1 } -->
   sequent { <H> >- 'c1 = 'c2 in BTerm{0} * Store }

interactive reach_det 'c :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- reach{'c; 'c2} } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- is_terminal{fst{'c2}} = btrue in bool } -->
   sequent { <H> >- 'c1 = 'c2 in BTerm{0} * Store }

(* A result of a configuration c reaches is a result of c, and then its partial form (adq_step / adq_front, many steps). *)
interactive adq_rstep 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'r in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- adq{'c1; 'r} } -->
   sequent { <H> >- adq{'c; 'r} }

interactive adq_reach 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 't in bar{adqS{'c1}} } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- 't in bar{adqS{'c}} }

(* A list of length one, and the children of a ret node; what a closed ret node returns. *)
interactive len1_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 1 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; nil} }

interactive ret_len :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- 'st ~ cons{hd{'st}; nil} }

interactive retv_ret :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- retv{mk_bterm{0; ret_op; 'st}} ~ aeval2{hd{'st}} }

(* Every configuration reaches itself (the zero-step run). *)
interactive reach_refl :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c} }

(* A closed node is a closed term. *)
interactive node0_wf :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; 'op; 'st} in BTerm{0} }

(* THE LET CLAUSE'S RUNS.  A let node is its three children (let_eta); a let whose bound term is not terminal steps by
 * the bound term's step, one whose bound term is terminal steps to the body at retv (step2_let_cong / step2_let_term,
 * restated for a body that is any term, not only a bind); so a run of the bound term lifts to a run of the let. *)
interactive len3_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 3 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; cons{hd{tl{'l}}; cons{hd{tl{tl{'l}}}; nil}}} }

interactive let_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; let_op; 'st} ~ mk_term{let_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: nil} }

interactive_rw letm_cong :
   ('e1 in BTerm) --> (is_terminal{'e1} = bfalse in bool) -->
   l2step{(mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}, 's)} <-->
   decide{l2step{('e1, 's)}; c1. inl{(mk_term{let_op; 'ty :: fst{'c1} :: 'b :: nil}, snd{'c1})}; x. inr{it}}

interactive_rw letm_term :
   ('e1 in BTerm) --> (is_terminal{'e1} = btrue in bool) -->
   l2step{(mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}, 's)} <-->
   decide{retv{'e1}; v. inl{(subst{'b; 'v}, 's)}; x. inr{it}}

interactive let_lift 'n :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; ('e1, 's)} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach{(mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}, 's); (mk_term{let_op; 'ty :: fst{'c} :: 'b :: nil}, snd{'c})} }

(* The clauses at a closed node of their operator, into the results that node reaches (phi2n_*'s shape). *)
interactive adqn_ret 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- decide{aeval2{hd{'st}}; v. ('v, 's); x. l1bot} in bar{adqS{(mk_bterm{0; ret_op; 'st}, 's)}} }

interactive adqn_let 'st :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- spread{'E (hd{tl{'st}}, 's); v, s1. 'E (subst{hd{tl{tl{'st}}}; 'v}, 's1)} in bar{adqS{(mk_bterm{0; let_op; 'st}, 's)}} }

interactive adqn_app 'st :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- den2k{'E; decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
      decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}} in bar{adqS{(mk_bterm{0; app_op; 'st}, 's)}} }

interactive adqn_if 'st :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- den2k{'E; decide{aeval2{hd{'st}}; v.
      ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 's)}; ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 's)}; inr{it}}}; x. inr{it}}} in bar{adqS{(mk_bterm{0; if_op; 'st}, 's)}} }

interactive adqn_eff 'st :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- dest_bterm{hd{tl{'st}}; l2, r2. l1bot; d2, o, st2.
      den2k{'E; decide{argev{hd{tl{tl{'st}}}}; vs.
         decide{effop{'o; 'vs; 's}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}}} in bar{adqS{(mk_bterm{0; eff_op; 'st}, 's)}} }

(* Phi2 maps a partial member of adqT to a partial result of every closed configuration (phi2_wf's dispatch). *)
interactive adq_phi :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2phi{'E; ('e, 's)} in bar{adqS{('e, 's)}} }

(* THE FIXPOINT INDUCTION: den2's fix is a partial member of adqT. *)
interactive den2_fix_adq : sequent { <H> >- fix{E. lambda{c. den2phi{'E; 'c}}} in bar{adqT} }

(* ADEQUACY, the halting direction. *)
interactive den2_adequate :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- halts{den2c{'c}} } -->
   sequent { <H> >- squash{adq{'c; den2c{'c}}} }
