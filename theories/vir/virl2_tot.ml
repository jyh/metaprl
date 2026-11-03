(*
 * O95 VIR L2, the MetaPRL arm: totality on closed terms, in the style of virl1_tot3/tot4.
 * The triple (D6) quantifies over reach, which is a type only when l2iter, hence l2step, is total on
 * BTerm{0} * Store.  This file builds that up: the L2 constants are closed terms, aeval2 returns a closed value.
 *)
extends Virl2_assert
extends Virl1_tot4

open Basic_tactics

interactive a_unit0_wf {| intro [] |} : sequent { <H> >- a_unit in BTerm{0} }

interactive capv0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- capv{'p} in BTerm{0} }

interactive ty_unit0_wf {| intro [] |} : sequent { <H> >- ty_unit in BTerm{0} }
interactive ty_cap0_wf {| intro [] |} : sequent { <H> >- ty_cap in BTerm{0} }

interactive a_cvar0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- a_cvar{'k} in BTerm{0} }

interactive aeval2_0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- aeval2{'t} in BTerm{0} + unit }

interactive capbase_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- capbase{'c} in int + unit }

(* One O2 operation on closed argument values returns a closed value and a store. *)
interactive effop0_wf :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- effop{'o; 'vs; 's} in (BTerm{0} * Store) + unit }

(* argev recurses on a direct child (the tail of an argument list): one-level induction, as l1step0_aux. *)
interactive argev0_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => argev{'t} in list{BTerm{0}} + unit }

interactive argev0_wf :
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   sequent { <H> >- argev{'al} in list{BTerm{0}} + unit }

(* The step's clauses on closed parts, as lemmas (the shape of virl1_tot3's l1step_app0 / l1step_if0). *)
interactive l2step_app0 :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{aeval2{'a}; f. decide{aeval2{'b}; v.
      decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive l2step_if0 :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{aeval2{'a}; v.
      ifthenelse{is_true{'v}; inl{('e1, 's)}; ifthenelse{is_false{'v}; inl{('e2, 's)}; inr{it}}}; x. inr{it}}
      in (BTerm{0} * Store) + unit }

interactive l2step_ret0 'k :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 'k +@ 1 in nat } -->
   sequent { <H> >- 'k = 0 in nat } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{aeval2{'a}; v. inl{(subst{'e; 'v}, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

interactive l2step_eff0 'k :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 'k +@ 1 in nat } -->
   sequent { <H> >- 'k = 0 in nat } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{'e; fst{'rs}}, snd{'rs})}; x. inr{it}};
      x. inr{it}} in (BTerm{0} * Store) + unit }

(* l2step recurses on a direct child (the bound expression of a let), with the same store: one-level induction,
   the store quantified inside the motive. *)
interactive l2step0_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. l2step{('t, 's)} in (BTerm{0} * Store) + unit }

interactive l2step0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} in (BTerm{0} * Store) + unit }

(* n steps, a fault, reachability: all well formed on closed configurations. *)
interactive bterm0_univ {| intro [] |} : sequent { <H> >- BTerm{0} in univ[1:l] }

interactive l2step0_wfc :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l2step{'c} in (BTerm{0} * Store) + unit }

interactive is_terminal0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e} in bool }

interactive l2iter0_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c} in (BTerm{0} * Store) + unit }

interactive is_fault0_wf :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_fault{'c} in bool }

interactive reach0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} in univ[1:l] }
