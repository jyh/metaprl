(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 s6 (plan group E, W6b): the
 * denotation is TYPED.  den{e} in bar{BTerm{0}} for every closed term e, by
 * itt_bar's fix rule (fix_intro) at T = BTerm{0} -> bar{BTerm{0}}, whose side
 * condition is adm{T} (adm_fun, adm_bar, adm_bterm_depth).  The let clause
 * forces E(e1) by weak_dest_terms (bar_wdt); every other clause eliminates
 * only total results (aeval, is_same_op, the node's children).
 * Uses the three partiality prims of itt_bar_strict, which are NOT counted
 * until a non-author refuter pass has read them (posted 2026-11-03 04:3x-04:5x).
 *)
extends Virl1_pres
extends Itt_bar_strict

open Basic_tactics

(* Divergence is a partial closed term. *)
interactive l1bot_bar :
   sequent { <H> >- l1bot in bar{BTerm{0}} }

(* A closed term is a partial closed term (bar_intro, witnessed in bar{BTerm} by valuetype_bterm). *)
interactive bterm0_bar :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 'v in bar{BTerm{0}} }

(* Applying the meaning to a closed term. *)
interactive bar_app0 'E :
   [wf] sequent { <H> >- 'E in bar{x: BTerm{0} -> bar{BTerm{0}}} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 'E 't in bar{BTerm{0}} }

(* A term of depth k is in BTerm{k} (bterm0_of at any depth). *)
interactive bterm_of 'k :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- bdepth{'t} = 'k in int } -->
   sequent { <H> >- 't in BTerm{'k} }

(* A closed node's child at its shape's depth (children 1 and 2; child 0 at depth 0 is node_kid0). *)
interactive node_kidd1 'd 'op 'X 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 'k in int } -->
   sequent { <H> >- hd{tl{'st}} in BTerm{'k} }

interactive node_kidd2 'd 'op 'X 'k :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 'k in int } -->
   sequent { <H> >- hd{tl{tl{'st}}} in BTerm{'k} }

(* union_cases with its own names (two evaluator results in one context). *)
interactive union_cases_b 'x :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   [main] sequent { <H>; eu: BTerm{0}; 'x = inl{'eu} in BTerm{0} + unit >- 'C } -->
   [main] sequent { <H>; ev: unit; 'x = inr{'ev} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

(* Phi's clauses, each on a closed node of its operator, the meaning E a partial function on closed terms. *)
interactive phi_ret 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v. 'v; x. l1bot} in bar{BTerm{0}} }

interactive phi_let 'st :
   [wf] sequent { <H> >- 'E in bar{x: BTerm{0} -> bar{BTerm{0}}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- weak_dest_terms{'E hd{tl{'st}}; 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}; y. 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}} in bar{BTerm{0}} }

interactive phi_if 'st :
   [wf] sequent { <H> >- 'E in bar{x: BTerm{0} -> bar{BTerm{0}}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v. ifthenelse{is_true{'v}; 'E hd{tl{'st}}; ifthenelse{is_false{'v}; 'E hd{tl{tl{'st}}}; l1bot}}; x. l1bot} in bar{BTerm{0}} }

interactive phi_app 'st :
   [wf] sequent { <H> >- 'E in bar{x: BTerm{0} -> bar{BTerm{0}}} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v.
            dest_bterm{'f; l2, r2. l1bot; d2, op2, st2.
               ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'v};
               ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'f}; 'v};
               l1bot}}};
            x. l1bot}; x. l1bot} in bar{BTerm{0}} }

(* Phi maps a partial meaning to a partial meaning, on every closed term. *)
interactive phi_wf :
   [wf] sequent { <H> >- 'E in bar{x: BTerm{0} -> bar{BTerm{0}}} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1phi{'E; 'e} in bar{BTerm{0}} }

(* The least fixed point is a partial function on closed terms (fix_intro; side condition adm, W6b). *)
interactive den_fix_wf :
   sequent { <H> >- fix{E. lambda{e. l1phi{'E; 'e}}} in bar{x: BTerm{0} -> bar{BTerm{0}}} }

(* OBJECT-L1 s6: the meaning of a closed term is a partial closed term. *)
interactive den_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- den{'e} in bar{BTerm{0}} }

(* SOUNDNESS against the small-step semantics (OBJECT-L1 s6): a step preserves the meaning.  The motive is an
   EQUALITY in bar{BTerm{0}} (a type by den_wf), never a ~, which is a type only when it holds; so it rests on
   den_wf and is uncounted with it.  Each case is computation: both sides reduce to the same meaning. *)

(* Forcing a closed term is the identity on the continuation (BTerm is sqsimple, so a closed term is ~ a node). *)
interactive wdt_val :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- weak_dest_terms{'v; 'A; y. 'A} ~ 'A }

(* Equal closed terms have equal meanings (BTerm is sqsimple). *)
interactive eq_den :
   sequent { <H> >- 'a = 'e in BTerm{0} } -->
   sequent { <H> >- den{'a} = den{'e} in bar{BTerm{0}} }

(* A two-way step result, mapped through the meaning. *)
interactive ite2_den :
   [wf] sequent { <H> >- 'b1 in bool } -->
   [wf] sequent { <H> >- 'b2 in bool } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- ifthenelse{'b1; inl{'a1}; ifthenelse{'b2; inl{'a2}; inr{it}}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{'b1; den{'a1}; ifthenelse{'b2; den{'a2}; l1bot}} = den{'e1} in bar{BTerm{0}} }

(* Selecting a branch of the meaning by a boolean the context decides (no quote of the boolean needed). *)
interactive ite_den_true :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{'b} } -->
   sequent { <H> >- 'a1 = 'e1 in BTerm{0} } -->
   sequent { <H> >- ifthenelse{'b; den{'a1}; 'X} = den{'e1} in bar{BTerm{0}} }

interactive ite_den_false :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{bnot{'b}} } -->
   sequent { <H> >- 'X = den{'e1} in bar{BTerm{0}} } -->
   sequent { <H> >- ifthenelse{'b; 'Y; 'X} = den{'e1} in bar{BTerm{0}} }

define unfold_soundP : soundP{'e} <-->
   (bdepth{'e} = 0 in int => (tyok{'e} = btrue in bool => all tau: BTerm{0}. (tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit =>
      all e1: BTerm{0}. (l1step{'e} = inl{'e1} in BTerm{0} + unit => den{'e} = den{'e1} in bar{BTerm{0}}))))

interactive sound_let 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. soundP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; let_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; let_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; let_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- den{mk_bterm{0; let_op; 'st}} = den{'e1} in bar{BTerm{0}} }

interactive sound_app 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. soundP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; app_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; app_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; app_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- den{mk_bterm{0; app_op; 'st}} = den{'e1} in bar{BTerm{0}} }

interactive sound_if 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. soundP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; if_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; if_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; if_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- den{mk_bterm{0; if_op; 'st}} = den{'e1} in bar{BTerm{0}} }

interactive sound_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- soundP{var{'l; 'r}} }

interactive sound_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. soundP{'c}} } -->
   sequent { <H> >- soundP{mk_bterm{'d; 'op; 'st}} }

interactive sound_all :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- soundP{'e} }

(* OBJECT-L1 s6, SOUNDNESS of the small-step semantics against the denotation: a step of a closed typed program
   preserves its meaning. *)
interactive den_sound 'e 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- den{'e} = den{'e1} in bar{BTerm{0}} }
