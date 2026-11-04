(*
 * O95 VIR L2, the MetaPRL arm: the meaning (OBJECT-L2 s6, DECLARATIONS D4), LOCAL UNCOUNTED DRAFT
 * (it rests on itt_bar_list's two prims, which a non-author pass has not read).
 *
 * den2{e; s} in bar{BTerm{0} * Store}: ONE least fixed point of Phi2, by L1's mechanism (the bar type's fix),
 * store-passing and UNCURRIED: the fixed point is over configurations c = (e, s), so den2{e; s} is D4's
 * den2{e} applied to s (one bar application instead of two). A FAULT denotes the divergent l1bot (fault is not
 * a value). Phi2's clauses:
 *   ret a      the value of a, and the store unchanged;
 *   let        STRICT: E(e1, s) must be a (value, store) pair before e2[v] runs at the new store (bar_spread);
 *   app, if, eff   E at the configuration the step would produce: den2k{E; r} continues E at inl{c1} and is
 *              l1bot at inr (a fault). r is l2step's own clause for the form, literally, so app unrolls a
 *              lambda/fix, if selects, and an O2 operation runs effop on the store and continues with its result.
 * The unfolding equation den2 = Phi2(den2) is computational (fix{f. b[f]} ~ b[fix{f. b[f]}]).
 *)
extends Virl2_tot
extends Virl2_stok
extends Virl1_dent
extends Itt_bar_list

open Basic_tactics

(* E at the configuration r names; a fault (inr) denotes l1bot. *)
define unfold_den2k : den2k{'E; 'r} <--> decide{'r; c1. 'E 'c1; x. l1bot}

define unfold_den2phi : den2phi{'E; 'c} <-->
   spread{'c; e, sg. dest_bterm{'e; l, r. l1bot; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; decide{aeval2{hd{'st}}; v. ('v, 'sg); x. l1bot};
      ifthenelse{is_same_op{'op; let_op}; spread{'E (hd{tl{'st}}, 'sg); v, s1. 'E (subst{hd{tl{tl{'st}}}; 'v}, 's1)};
      ifthenelse{is_same_op{'op; app_op};
         den2k{'E; decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
            decide{app_val{'f; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; if_op};
         den2k{'E; decide{aeval2{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sg)}; ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sg)}; inr{it}}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. l1bot; d2, o, st2.
            den2k{'E; decide{argev{hd{tl{tl{'st}}}}; vs.
               decide{effop{'o; 'vs; 'sg}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
               x. inr{it}}}};
      l1bot}}}}}}}

(* The meaning of a configuration, and of a closed expression at a store. *)
define unfold_den2c : den2c{'c} <--> fix{E. lambda{c. den2phi{'E; 'c}}} 'c
define unfold_den2 : den2{'e; 's} <--> den2c{('e, 's)}

(* THE UNFOLDING EQUATION, at every configuration. *)
interactive_rw den2_unfold : den2c{'c} <--> den2phi{lambda{c. den2c{'c}}; 'c}

(* The store is admissible (adm_heap on each half). *)
interactive adm_store {| intro [] |} : sequent { <H> >- adm{Store} }

(* Helpers: the partial results, application of a partial meaning, and a continuation at a step's result. *)
interactive l2bot_bar : sequent { <H> >- l1bot in bar{BTerm{0} * Store} }

interactive pair_bar :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- ('v, 's) in bar{BTerm{0} * Store} }

interactive bar_appc 'E :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- 'E 'c in bar{BTerm{0} * Store} }

interactive den2k_wf :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'r in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2k{'E; 'r} in bar{BTerm{0} * Store} }

(* The fourth child of a closed node (the body of an O2 operation), as node_kidd2 for the third. *)
interactive hd_tl_tl_tl_nth_sq :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- 4 <= length{'st} } -->
   sequent { <H> >- hd{tl{tl{tl{'st}}}} ~ nth{'st; 3} }

interactive node_kidd3 'd 'op 'X 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 4 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 3} = 'k in int } -->
   sequent { <H> >- hd{tl{tl{tl{'st}}}} in BTerm{'k} }

(* Phi2's clauses, on closed parts (the shape of virl2_tot's l2step_*0). *)
interactive phi2_ret :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{aeval2{'a}; v. ('v, 's); x. l1bot} in bar{BTerm{0} * Store} }

interactive phi2_let :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 0 +@ 1 in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- spread{'E ('e1, 's); v, s1. 'E (subst{'b; 'v}, 's1)} in bar{BTerm{0} * Store} }

interactive phi2_app :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2k{'E; decide{aeval2{'a}; f. decide{aeval2{'b}; v.
      decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}} in bar{BTerm{0} * Store} }

interactive phi2_if :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2k{'E; decide{aeval2{'a}; v.
      ifthenelse{is_true{'v}; inl{('e1, 's)}; ifthenelse{is_false{'v}; inl{('e2, 's)}; inr{it}}}; x. inr{it}}} in bar{BTerm{0} * Store} }

interactive phi2_eff 'k :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 'k +@ 1 in nat } -->
   sequent { <H> >- 'k = 0 in nat } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2k{'E; decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{'e; fst{'rs}}, snd{'rs})}; x. inr{it}};
      x. inr{it}}} in bar{BTerm{0} * Store} }

(* The clauses at a closed node of their operator (the shape of virl1_dent's phi_ret .. phi_if). *)
interactive phi2n_ret 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- decide{aeval2{hd{'st}}; v. ('v, 's); x. l1bot} in bar{BTerm{0} * Store} }

interactive phi2n_let 'st :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- spread{'E (hd{tl{'st}}, 's); v, s1. 'E (subst{hd{tl{tl{'st}}}; 'v}, 's1)} in bar{BTerm{0} * Store} }

interactive phi2n_app 'st :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- den2k{'E; decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
      decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}} in bar{BTerm{0} * Store} }

interactive phi2n_if 'st :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- den2k{'E; decide{aeval2{hd{'st}}; v.
      ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 's)}; ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 's)}; inr{it}}}; x. inr{it}}} in bar{BTerm{0} * Store} }

interactive phi2n_eff 'st :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- dest_bterm{hd{tl{'st}}; l2, r2. l1bot; d2, o, st2.
      den2k{'E; decide{argev{hd{tl{tl{'st}}}}; vs.
         decide{effop{'o; 'vs; 's}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}}} in bar{BTerm{0} * Store} }

(* Phi2 maps a partial meaning to a partial meaning, at every closed configuration. *)
interactive phi2_wf :
   [wf] sequent { <H> >- 'E in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2phi{'E; ('e, 's)} in bar{BTerm{0} * Store} }

(* THE MEANING IS TYPED: a closed expression at a store denotes a partial (closed value, store) pair. *)
interactive den2_fix_wf :
   sequent { <H> >- fix{E. lambda{c. den2phi{'E; 'c}}} in bar{x: (BTerm{0} * Store) -> bar{BTerm{0} * Store}} }

interactive den2_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2{'e; 's} in bar{BTerm{0} * Store} }

(* SOUNDNESS against the small-step semantics: a step preserves the meaning, at every closed configuration (no typing
 * premise).  Helpers first: the meaning of a configuration is typed and respects equality, and a continuation at a step
 * that went to c1 is the meaning of c1. *)
interactive den2c_wf :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- den2c{'c} in bar{BTerm{0} * Store} }

interactive den2c_eq :
   sequent { <H> >- 'c1 = 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- den2c{'c1} = den2c{'c2} in bar{BTerm{0} * Store} }

interactive den2k_sound :
   [wf] sequent { <H> >- 'r in (BTerm{0} * Store) + unit } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- 'r = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2k{lambda{c. den2c{'c}}; 'r} = den2c{'c1} in bar{BTerm{0} * Store} }

(* Case analysis on a bterm, each case as a computational equality (so no case names are needed by a caller). *)
interactive bterm_sq_cases 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; l: nat; r: nat; 't ~ var{'l; 'r} >- 'C } -->
   [main] sequent { <H>; d: nat; op: Operator; st: list{BTerm}; compatible_shapes{'d; shape{'op}; 'st}; 't ~ mk_bterm{'d; 'op; 'st} >- 'C } -->
   sequent { <H> >- 'C }

(* Three facts the let case uses: inl is injective, and the meaning at a ret node and at a stepped let. *)
interactive inl_inj :
   sequent { <H> >- inl{'a} = inl{'b} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'a = 'b in BTerm{0} * Store }

interactive_rw den2c_retn : ('st in list{BTerm}) --> compatible_shapes{0; shape{ret_op}; 'st} -->
   den2c{(mk_bterm{0; ret_op; 'st}, 's)} <--> decide{aeval2{hd{'st}}; v. ('v, 's); x. l1bot}

interactive_rw den2c_letm :
   den2c{(mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}, 's)} <--> spread{den2c{('e1, 's)}; v, s1. den2c{(subst{'b; 'v}, 's1)}}

(* The stepped let is a closed term. *)
interactive letm_wf :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- mk_term{let_op; 'ty :: 'e1 :: 'b :: nil} in BTerm{0} }

(* Case analysis on a step's result, the inl case as a pair. *)
interactive stepc 'x :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; ce: BTerm{0}; cs: Store; 'x = inl{('ce, 'cs)} in (BTerm{0} * Store) + unit >- 'C } -->
   [main] sequent { <H>; 'x = inr{it} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* A step at a closed node of each form preserves the meaning; let carries the bound term's own soundness. *)
interactive sound2_ret 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; ret_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2c{(mk_bterm{0; ret_op; 'st}, 's)} = den2c{'c1} in bar{BTerm{0} * Store} }

interactive sound2_app 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; app_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2c{(mk_bterm{0; app_op; 'st}, 's)} = den2c{'c1} in bar{BTerm{0} * Store} }

interactive sound2_if 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; if_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2c{(mk_bterm{0; if_op; 'st}, 's)} = den2c{'c1} in bar{BTerm{0} * Store} }

interactive sound2_eff 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2c{(mk_bterm{0; eff_op; 'st}, 's)} = den2c{'c1} in bar{BTerm{0} * Store} }

interactive sound2_let 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- all s0: Store. all c0: BTerm{0} * Store. (l2step{(hd{tl{'st}}, 's0)} = inl{'c0} in (BTerm{0} * Store) + unit => den2c{(hd{tl{'st}}, 's0)} = den2c{'c0} in bar{BTerm{0} * Store}) } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2c{(mk_bterm{0; let_op; 'st}, 's)} = den2c{'c1} in bar{BTerm{0} * Store} }


(* THE SOUNDNESS THEOREM: by induction on the closed term (only let recurses, into its bound term). *)
interactive sound2_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. all c1: BTerm{0} * Store.
      (l2step{('t, 's)} = inl{'c1} in (BTerm{0} * Store) + unit => den2c{('t, 's)} = den2c{'c1} in bar{BTerm{0} * Store}) }

interactive den2_sound :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{('e, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- den2{'e; 's} = den2c{'c1} in bar{BTerm{0} * Store} }

(* CONS §7 clause 2's operator facts: an operator of a list that differs from X everywhere differs from X. *)
interactive memop_aux :
   [wf] sequent { <H> >- 'l in list{Operator} } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   sequent { <H> >- all op: Operator. (mem{'op; 'l; Operator} => all_list{'l; y. is_same_op{'y; 'X} = bfalse in bool} =>
      is_same_op{'op; 'X} = bfalse in bool) }

interactive memop_ne 'l :
   [wf] sequent { <H> >- 'l in list{Operator} } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'op in listmem_set{'l; Operator} } -->
   sequent { <H> >- all_list{'l; y. is_same_op{'y; 'X} = bfalse in bool} } -->
   sequent { <H> >- is_same_op{'op; 'X} = bfalse in bool }

(* No L1 operator is an L2 value former or an O2 operation (computed over sig_ops{sig1}). *)
interactive sig1_ne_unit : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; unit_val_op} = bfalse in bool} }
interactive sig1_ne_capv : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; capv_op} = bfalse in bool} }
interactive sig1_ne_alloc : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; alloc_op} = bfalse in bool} }
interactive sig1_ne_load : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; load_op} = bfalse in bool} }
interactive sig1_ne_store : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; store_op} = bfalse in bool} }
interactive sig1_ne_free : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; free_op} = bfalse in bool} }

(* On a node of an L1 operator, L2's atom evaluator is L1's. *)
interactive_rw aeval2_l1n : ('d in nat) --> ('op in SubOp{sig_ops{sig1}}) --> ('st in list{BTerm}) -->
   compatible_shapes{'d; shape{'op}; 'st} --> aeval2{mk_bterm{'d; 'op; 'st}} <--> aeval{mk_bterm{'d; 'op; 'st}}
interactive_rw aeval2_var : ('l in nat) --> ('r in nat) --> aeval2{var{'l; 'r}} <--> aeval{var{'l; 'r}}

(* CONS §7 clause 2 (OBJECT-L1 §8): on a closed L1 program, L2's step is L1's step at an unchanged store.
   An L1Lang node's operator is in the signature (node_lang's twin, for the operator). *)
interactive node_op 'nd 'nst :
   [wf] sequent { <H> >- 'nd in nat } -->
   [wf] sequent { <H> >- 'nop in Operator } -->
   [wf] sequent { <H> >- 'nst in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'nd; shape{'nop}; 'nst} } -->
   sequent { <H> >- mk_bterm{'nd; 'nop; 'nst} in L1Lang{sig1} } -->
   sequent { <H> >- 'nop in SubOp{sig_ops{sig1}} }

(* On every L1 atom (every member of L1Lang{sig1}), L2's atom evaluator is L1's. *)
interactive a2sq :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- aeval2{'t} ~ aeval{'t} }

define unfold_cons2P : cons2P{'e} <-->
   (bdepth{'e} = 0 in int => all s: Store. l2step{('e, 's)} = decide{l1step{'e}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit)

interactive cons2_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- cons2P{var{'l; 'r}} }

(* A child of a closed L1 node is in the language (kid0..kid2 without the typing premise). *)
interactive lkid0 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- hd{'st} in L1Lang{sig1} }

interactive lkid1 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- hd{tl{'st}} in L1Lang{sig1} }

interactive lkid2 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- hd{tl{tl{'st}}} in L1Lang{sig1} }

interactive lkid0g 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- hd{'st} in L1Lang{sig1} }

(* The step at a closed node of each operator of l2step's cascade: L2's step is L1's at an unchanged store
   (let by its bound expression's clause). *)
interactive cons2_app 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; app_op; 'st}, 's)} = decide{l1step{mk_bterm{0; app_op; 'st}}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive cons2_if 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; if_op; 'st}, 's)} = decide{l1step{mk_bterm{0; if_op; 'st}}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive cons2_eff 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'st}, 's)} = decide{l1step{mk_bterm{0; eff_op; 'st}}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive cons2_let 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cons2P{'c}} } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'st}, 's)} = decide{l1step{mk_bterm{0; let_op; 'st}}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive cons2_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. cons2P{'c}} } -->
   sequent { <H> >- cons2P{mk_bterm{'d; 'op; 'st}} }

interactive cons2_all :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- cons2P{'e} }

(* THE CLAUSE: one L2 step of a closed L1 program is its L1 step, the store unchanged (or both are stuck). *)
interactive cons2 :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = decide{l1step{'e}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }
