(*
 * O95 VIR L2, the MetaPRL arm: the structural rules of the program logic (a split of virl2_triple; DECLARATIONS D6).
 *
 * The let rule needs the step of a let DECOMPOSED through the congruence: a let whose bound term is not terminal steps
 * by its bound term's step (step2_let_cong), and a let whose bound term is terminal steps to the body at retv
 * (step2_let_term).  Both are stated for ANY term, by case analysis on its outer node (the kit below), so no rule
 * depends on which L2 form the bound term is.
 *)
extends Virl2_triple
extends Virl2_stok

open Basic_tactics

(* The kit (the virl1_atom W3 kit, restated here: this branch predates it). *)
interactive l2_same_op_sq0 :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'op ~ 'X }

interactive l2_bterm_split0 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- (exst ll: nat. exst rr: nat. 't = var{'ll; 'rr} in BTerm) or
      (exst dd: nat. exst oo: Operator. exst ss: list{BTerm}. (compatible_shapes{'dd; shape{'oo}; 'ss} & 't = mk_bterm{'dd; 'oo; 'ss} in BTerm)) }

interactive l2_bterm_cases0 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; cl: nat; cr: nat; 't = var{'cl; 'cr} in BTerm >- 'C } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't = mk_bterm{'cd; 'cop; 'cst} in BTerm >- 'C } -->
   sequent { <H> >- 'C }

interactive l2_bterm_cases0s 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; cl: nat; cr: nat; 't ~ var{'cl; 'cr} >- 'C } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't ~ mk_bterm{'cd; 'cop; 'cst} >- 'C } -->
   sequent { <H> >- 'C }

(* A variable configuration does not step. *)
interactive_rw step2_var : ('l in nat) --> ('r in nat) --> l2step{(var{'l; 'r}, 's)} <--> inr{it}

(* A configuration's result as a squiggle (the union of configurations is sqsimple). *)
interactive cfg_sq :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'x = 'y in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* THE CONGRUENCE: a let whose bound term is not terminal steps by its bound term's step. *)
interactive_rw step2_let_cong :
   ('e1 in BTerm) --> (is_terminal{'e1} = bfalse in bool) -->
   l2step{(e_let{'ty; 'e1; x. 'e2['x]}, 's)} <-->
   decide{l2step{('e1, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

(* A let whose bound term is terminal steps to its body at the value the bound term returns. *)
interactive_rw step2_let_term :
   ('e1 in BTerm) --> (is_terminal{'e1} = btrue in bool) -->
   l2step{(e_let{'ty; 'e1; x. 'e2['x]}, 's)} <-->
   decide{retv{'e1}; v. inl{(subst{bind{x. 'e2['x]}; 'v}, 's)}; x. inr{it}}

(* The run, one step further (the iteration unrolled at n + 1). *)
interactive_rw iter2_succ :
   ('n in nat) -->
   l2iter{'n +@ 1; 'c} <--> decide{l2iter{'n; 'c}; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; l2step{'c1}}; x. inr{it}}

(* Inverting a decide whose right branch is inr: the scrutinee is inl, named, and the left branch is the result. *)
interactive decide_inl_inv 'x 'R bind{a. 'F['a]} :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   [wf] sequent { <H>; a: BTerm{0} * Store >- 'F['a] in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{'x; a. 'F['a]; b. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; a: BTerm{0} * Store; 'x = inl{'a} in (BTerm{0} * Store) + unit;
      'F['a] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* THE DECOMPOSITION: an n-step run of a let is either the lifted n-step run of its bound term, or a run of the bound
 * term to a terminal, the let's step at that terminal, and a run from there. *)
interactive let_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   sequent { <H> >- l2iter{'n; (e_let{'ty; 'e1; x. 'e2['x]}, 's)} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >-
      (exst c1: BTerm{0} * Store. (l2iter{'n; ('e1, 's)} = inl{'c1} in (BTerm{0} * Store) + unit &
         'c = (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1}) in BTerm{0} * Store)) or
      (exst c1: BTerm{0} * Store. exst c2: BTerm{0} * Store. (reach{('e1, 's); 'c1} & is_terminal{fst{'c1}} = btrue in bool &
         l2step{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit & reach{'c2; 'c})) }

(* The post-condition at a terminal is a type. *)
interactive post_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{retv{'e}; w. holds{'Q 'w; 's}; x. void} Type }

(* The triple's two clauses for the runs from ONE configuration c0 at frame sf: triple{P; e; Q} is
 * all sf s s0. P s => s0 = s (+) sf => store_ok s0 => trun{(e, s0); sf; Q}  (triple_elim / triple_intro). *)
define unfold_trun : trun{'c0; 'sf; 'Q} <-->
   ((all c: BTerm{0} * Store. (reach{'c0; 'c} => "not"{is_fault{'c} = btrue in bool})) &
    (all c: BTerm{0} * Store. (reach{'c0; 'c} => is_terminal{fst{'c}} = btrue in bool =>
       exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{retv{fst{'c}}; w. holds{'Q 'w; 's1}; x. void}))))

interactive trun_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- trun{'c0; 'sf; 'Q} Type }

interactive triple_elim 'P 's :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- triple{'P; 'e; 'Q} } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- trun{('e, 's0); 'sf; 'Q} }

interactive triple_intro :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >- trun{('e, 's0); 'sf; 'Q} } -->
   sequent { <H> >- triple{'P; 'e; 'Q} }

(* Case analysis on a list. *)
interactive lcases 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in list{'A} } -->
   [main] sequent { <H>; 'x = nil in list{'A} >- 'C } -->
   [main] sequent { <H>; h: 'A; t: list{'A}; 'x = 'h :: 't in list{'A} >- 'C } -->
   sequent { <H> >- 'C }

(* One O2 operation keeps store_ok (by the operation lemmas of virl2_stok). *)
interactive effop_store_ok 'o 'vs 's :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- effop{'o; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'rs}} }

(* Inverting a decide with an inr right branch, at any left type A. *)
interactive dec_inl 'x 'A bind{a. 'F['a]} 'R :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [wf] sequent { <H>; a: 'A >- 'F['a] in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{'x; a. 'F['a]; b. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit; 'F['a] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* One step keeps store_ok, by induction on the term (the store quantified inside the motive). *)
interactive step_store_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. all c1: BTerm{0} * Store.
      (l2step{('t, 's)} = inl{'c1} in (BTerm{0} * Store) + unit => store_ok{'s} => store_ok{snd{'c1}}) }

(* OWED (stated here so the let rule can be checked against them; each is incomplete until proved). *)
interactive step_store_ok 'c :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- store_ok{snd{'c}} } -->
   sequent { <H> >- store_ok{snd{'c1}} }

interactive iter_store_ok 'n 'c :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- store_ok{snd{'c}} } -->
   sequent { <H> >- store_ok{snd{'c1}} }

interactive reach_store_ok 'c :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- store_ok{snd{'c}} } -->
   sequent { <H> >- store_ok{snd{'c1}} }

interactive retv0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- retv{'e} in BTerm{0} + unit }

(* Case analysis on a member of A + unit. *)
interactive sum_cases 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit >- 'C } -->
   [main] sequent { <H>; 'x = inr{it} in 'A + unit >- 'C } -->
   sequent { <H> >- 'C }

(* The first phase of a let never faults: a lifted configuration of a run of e1 that satisfies trun steps. *)
interactive let_nofault1 'R 'e1 's0 'sf :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'R in BTerm -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   sequent { <H> >- trun{('e1, 's0); 'sf; 'R} } -->
   sequent { <H> >- reach{('e1, 's0); 'c1} } -->
   sequent { <H> >- "not"{is_fault{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})} = btrue in bool} }

(* The second phase: from the let's step at a terminal of e1, the runs satisfy the body's triple at the value. *)
interactive let_phase2 'R 'e1 's0 'c1 'ty bind{x. 'e2['x]} :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   sequent { <H> >- trun{('e1, 's0); 'sf; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple{'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- reach{('e1, 's0); 'c1} } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l2step{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- trun{'c2; 'sf; 'Q} }

(* THE let RULE: {P} e1 {x. R x} and for every closed v {R v} e2[v] {Q} give {P} let x <- e1 in e2 {Q}. *)
interactive triple_let 'R :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm -> Assn } -->
   sequent { <H> >- triple{'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple{'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- triple{'P; e_let{'ty; 'e1; x. 'e2['x]}; 'Q} }

(* THE RULE OF CONSEQUENCE: strengthen the pre-condition, weaken the post-condition. *)
interactive triple_conseq 'P1 'Q1 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'P1 in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'Q1 in BTerm -> Assn } -->
   sequent { <H>; s: Store; holds{'P; 's} >- holds{'P1; 's} } -->
   sequent { <H> >- triple{'P1; 'e; 'Q1} } -->
   sequent { <H>; v: BTerm; s: Store; holds{'Q1 'v; 's} >- holds{'Q 'v; 's} } -->
   sequent { <H> >- triple{'P; 'e; 'Q} }

(* A run from a non-terminal configuration that steps to c' is, one step shorter, a run from c'. *)
interactive iter_front 'c :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n +@ 1; 'c} = l2iter{'n; 'c1} in (BTerm{0} * Store) + unit }

interactive reach_front 'c 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach{'c; 'd} } -->
   sequent { <H> >- 'd = 'c in BTerm{0} * Store or reach{'c1; 'd} }

(* ONE STEP: a non-terminal e that steps, at every store and leaving it unchanged, to e1 has e1's triples. *)
interactive triple_step 'e1 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool } -->
   sequent { <H>; s: Store >- l2step{('e, 's)} = inl{('e1, 's)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- triple{'P; 'e1; 'Q} } -->
   sequent { <H> >- triple{'P; 'e; 'Q} }

(* THE GENERAL STEP: a non-terminal e whose step, from any store P's piece is part of, lands where the run continues
 * correctly at the same frame, has the triple.  The four small axioms are its instances (the step may read or change
 * the store). *)
interactive triple_gstep :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >-
      exst c1: BTerm{0} * Store. (l2step{('e, 's0)} = inl{'c1} in (BTerm{0} * Store) + unit & trun{'c1; 'sf; 'Q}) } -->
   sequent { <H> >- triple{'P; 'e; 'Q} }

(* THE if RULES (the guard is a closed atom, so its value is fixed): the taken branch's triple is the if's. *)
interactive triple_if_t 'v :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- e_if{'a; 'e1; 'e2} in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- is_true{'v} = btrue in bool } -->
   sequent { <H> >- triple{'P; 'e1; 'Q} } -->
   sequent { <H> >- triple{'P; e_if{'a; 'e1; 'e2}; 'Q} }

interactive triple_if_f 'v :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- e_if{'a; 'e1; 'e2} in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- is_true{'v} = bfalse in bool } -->
   sequent { <H> >- is_false{'v} = btrue in bool } -->
   sequent { <H> >- triple{'P; 'e2; 'Q} } -->
   sequent { <H> >- triple{'P; e_if{'a; 'e1; 'e2}; 'Q} }

(* THE app RULE: an application whose function and argument evaluate, and whose beta-step gives e3, has e3's triples. *)
interactive triple_app 'f 'v 'e3 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- e_app{'a1; 'a2} in BTerm{0} } -->
   [wf] sequent { <H> >- 'e3 in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- aeval2{'a1} = inl{'f} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{'a2} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- app_val{'f; 'v} = inl{'e3} in BTerm{0} + unit } -->
   sequent { <H> >- triple{'P; 'e3; 'Q} } -->
   sequent { <H> >- triple{'P; e_app{'a1; 'a2}; 'Q} }

(* THE SMALL AXIOMS (continuation form: an operation is always let-bound by e_eff), each an instance of triple_gstep. *)

(* A key of either side of a disjoint union is the union's, with the same value. *)
interactive ljoin_l 'l1 'l2 :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l1; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'l; 'a} = inl{'v} in int + unit }

interactive ljoin_r 'l1 'l2 :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l2; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'l; 'a} = inl{'v} in int + unit }

(* Inside [0, n), the bounds test is true. *)
interactive range0_t :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 0 <= 'x } -->
   sequent { <H> >- 'x < 'n } -->
   sequent { <H> >- band{le_bool{0; 'x}; lt_bool{'x; 'n}} = btrue in bool }

(* The load step, at a store where the region p is live with length n and the cell p+i holds v. *)
interactive step_load 'n 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'i} = inl{'v} in int + unit } -->
   sequent { <H> >- l2step{(e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{venc{'i}; args_nil}}; x. 'e['x]}, 's)} =
      inl{('e[venc{'v}], 's)} in (BTerm{0} * Store) + unit }

(* THE load AXIOM: with the cell p+i holding v and the region's length n live (0 <= i < n), load returns v and the store
 * is unchanged; the frame R rides along. *)
interactive triple_load 'n 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{venc{'i}; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- triple{star{pto{'p +@ 'i; 'v}; star{rpiece{'p; 'n}; 'R}}; 'e[venc{'v}]; 'Q} } -->
   sequent { <H> >- triple{star{pto{'p +@ 'i; 'v}; star{rpiece{'p; 'n}; 'R}};
      e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{venc{'i}; args_nil}}; x. 'e['x]}; 'Q} }

(* Updating a key the left side holds updates the union there, and leaves the right side alone. *)
interactive ljoin_lset 'w :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l1; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- ljoin{lset{'l; 'a; 'v}; lset{'l1; 'a; 'v}; 'l2} }

interactive pto_lset 'w :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- pto{'a; 'w} 's } -->
   sequent { <H> >- pto{'a; 'v} (lset{st_h{'s}; 'a; 'v}, st_r{'s}) }

(* The store operation, at a live region p of length n with 0 <= i < n. *)
interactive st_store_val 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- st_store{'p; 'i; 'v; 's} = inl{('p, (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s}))} in (int * Store) + unit }

interactive step_store 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- l2step{(e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]}, 's)} =
      inl{('e[capv{'p}], (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s}))} in (BTerm{0} * Store) + unit }

interactive star_intro 's1 's2 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- holds{'P; 's1} } -->
   sequent { <H> >- holds{'Q; 's2} } -->
   sequent { <H> >- holds{star{'P; 'Q}; 's} }

interactive pto_get :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- pto{'a; 'w} 's } -->
   sequent { <H> >- lget{st_h{'s}; 'a} = inl{'w} in int + unit }

interactive rpiece_get :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- rpiece{'p; 'n} 's } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit }

(* THE store AXIOM: the cell p+i (0 <= i < n, region live) is overwritten; the frame R rides along. *)
interactive triple_store 'n 'w :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- triple{star{pto{'p +@ 'i; 'v}; star{rpiece{'p; 'n}; 'R}}; 'e[capv{'p}]; 'Q} } -->
   sequent { <H> >- triple{star{pto{'p +@ 'i; 'w}; star{rpiece{'p; 'n}; 'R}};
      e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]}; 'Q} }

(* The cells assertion, one equation per form, and its footprint: exactly the heap keys [p, p+n), and no regions. *)
interactive_rw cells_zero {| reduce |} : cells{'p; 0} <--> emp
interactive_rw cells_succ : ('n in nat) --> cells{'p; 'n +@ 1} <--> star{aex{int; v. pto{'p +@ (('n +@ 1) -@ 1); 'v}}; cells{'p; 'n}}

interactive cells_dom :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{cells{'p; 'n}; 's} } -->
   sequent { <H> >-
      (all a: int. all w: int. (lget{st_h{'s}; 'a} = inl{'w} in int + unit => ('p <= 'a & 'a < 'p +@ 'n))) &
      (all a: int. ('p <= 'a => 'a < 'p +@ 'n => exst w: int. lget{st_h{'s}; 'a} = inl{'w} in int + unit)) &
      (all q: int. lget{st_r{'s}; 'q} = inr{it} in int + unit) }

(* Disjoint-union lookups: a key on the left is absent on the right; absent from the union is absent from both sides;
 * absent on the left, the union's lookup is the right's. *)
interactive ljoin_disj 'l 'l1 'w :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l1; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- lget{'l2; 'a} = inr{it} in int + unit }

interactive ljoin_none 'l :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l; 'a} = inr{it} in int + unit } -->
   sequent { <H> >- lget{'l1; 'a} = inr{it} in int + unit & lget{'l2; 'a} = inr{it} in int + unit }

interactive ljoin_right 'l1 :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l1; 'a} = inr{it} in int + unit } -->
   sequent { <H> >- lget{'l; 'a} = lget{'l2; 'a} in int + unit }

(* The free step, at a live region p of length n. *)
interactive step_free 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- l2step{(e_eff{'ty; free_op; args_cons{capv{'p}; args_nil}; x. 'e['x]}, 's)} =
      inl{('e[a_unit], (hfree{st_h{'s}; 'p; 'n}, ldel{st_r{'s}; 'p}))} in (BTerm{0} * Store) + unit }

(* THE free AXIOM: the whole region (its cells and its length) is given up; the frame R rides along. *)
interactive triple_free 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; free_op; args_cons{capv{'p}; args_nil}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple{'R; 'e[a_unit]; 'Q} } -->
   sequent { <H> >- triple{star{region{'p; 'n}; 'R}; e_eff{'ty; free_op; args_cons{capv{'p}; args_nil}; x. 'e['x]}; 'Q} }

(* A fresh key consed on is the disjoint union of its singleton and the rest. *)
interactive ljoin_cons1 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in Heap } -->
   sequent { <H> >- lget{'t; 'k} = inr{it} in int + unit } -->
   sequent { <H> >- ljoin{('k, 'w) :: 't; ('k, 'w) :: nil; 't} }

(* The n zero cells at p satisfy cells{p; n} (alloc's new region, heap half). *)
interactive cells_zeros :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- holds{cells{'p; 'n}; (zeros{'p; 'n}, nil)} }

(* Freshness at rend: at or past rend the heap is empty, and rend itself is no region's base. *)
interactive fresh_h :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- rend{st_r{'s}} <= 'a } -->
   sequent { <H> >- lget{st_h{'s}; 'a} = inr{it} in int + unit }

interactive fresh_r :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- lget{st_r{'s}; rend{st_r{'s}}} = inr{it} in int + unit }

(* The alloc step (n > 0): the region of n zero cells at rend. *)
interactive step_alloc :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- 0 < 'n } -->
   sequent { <H> >- l2step{(e_eff{'ty; alloc_op; args_cons{venc{'n}; args_nil}; x. 'e['x]}, 's)} =
      inl{('e[capv{rend{st_r{'s}}}], (append{zeros{rend{st_r{'s}}; 'n}; st_h{'s}}, (rend{st_r{'s}}, 'n) :: st_r{'s}))} in (BTerm{0} * Store) + unit }

(* Union algebra for alloc: a fresh block prepended (append / cons), and unions with an empty side. *)
interactive ljoin_app2 :
   [wf] sequent { <H> >- 'Z in Heap } -->
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- all a: int. all v: int. (lget{'Z; 'a} = inl{'v} in int + unit => lget{'l2; 'a} = inr{it} in int + unit) } -->
   sequent { <H> >- ljoin{append{'Z; 'l}; append{'Z; 'l1}; 'l2} }

interactive ljoin_app :
   [wf] sequent { <H> >- 'Z in Heap } -->
   [wf] sequent { <H> >- 'l in Heap } -->
   sequent { <H> >- all a: int. all v: int. (lget{'Z; 'a} = inl{'v} in int + unit => lget{'l; 'a} = inr{it} in int + unit) } -->
   sequent { <H> >- ljoin{append{'Z; 'l}; 'Z; 'l} }

interactive ljoin_cons2 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l2; 'k} = inr{it} in int + unit } -->
   sequent { <H> >- ljoin{('k, 'w) :: 'l; ('k, 'w) :: 'l1; 'l2} }

interactive ljoin_nil_l :
   [wf] sequent { <H> >- 'l in Heap } -->
   sequent { <H> >- ljoin{'l; nil; 'l} }

interactive ljoin_nil_r :
   [wf] sequent { <H> >- 'l in Heap } -->
   sequent { <H> >- ljoin{'l; 'l; nil} }

interactive rpiece_single :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- holds{rpiece{'p; 'n}; (nil, ('p, 'n) :: nil)} }

interactive zeros_ge 'n 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lget{zeros{'p; 'n}; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- 'p <= 'a }

(* THE alloc AXIOM: n > 0 cells at a fresh base q (past every live region, the frame's included), as region(q, n),
 * starred onto the precondition. *)
interactive triple_alloc :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; alloc_op; args_cons{venc{'n}; args_nil}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- 0 < 'n } -->
   sequent { <H>; q: int >- triple{star{region{'q; 'n}; 'P}; 'e[capv{'q}]; 'Q} } -->
   sequent { <H> >- triple{'P; e_eff{'ty; alloc_op; args_cons{venc{'n}; args_nil}; x. 'e['x]}; 'Q} }

(* THE FRAME RULE (Y3/Y4).  The triple is quantified over every frame sf, so no per-operation locality is needed: a
 * frame R is moved INTO the hypothesis's frame (s1 ⊎ (s2 ⊎ sf)) and back OUT of each terminal's piece
 * ((s1' ⊎ s2) ⊎ sf).  What it needs is the associativity of the disjoint union, in both directions, below. *)

(* Left-nested to right-nested: l0 = (l1 ⊎ l2) ⊎ lf gives l2 ⊎ lf (as append) and l0 = l1 ⊎ (l2 ⊎ lf). *)
interactive ljoin_ra1 'l0 'l 'l1 :
   [wf] sequent { <H> >- 'l0 in Heap } -->
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'lf in Heap } -->
   sequent { <H> >- ljoin{'l0; 'l; 'lf} } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- ljoin{append{'l2; 'lf}; 'l2; 'lf} }

interactive ljoin_ra2 'l :
   [wf] sequent { <H> >- 'l0 in Heap } -->
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'lf in Heap } -->
   sequent { <H> >- ljoin{'l0; 'l; 'lf} } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- ljoin{'l0; 'l1; append{'l2; 'lf}} }

(* Right-nested to left-nested: c = x ⊎ (t1 ⊎ t2) gives x ⊎ t1 (as append) and c = (x ⊎ t1) ⊎ t2. *)
interactive ljoin_la1 'c 't 't2 :
   [wf] sequent { <H> >- 'c in Heap } -->
   [wf] sequent { <H> >- 'x in Heap } -->
   [wf] sequent { <H> >- 't in Heap } -->
   [wf] sequent { <H> >- 't1 in Heap } -->
   [wf] sequent { <H> >- 't2 in Heap } -->
   sequent { <H> >- ljoin{'c; 'x; 't} } -->
   sequent { <H> >- ljoin{'t; 't1; 't2} } -->
   sequent { <H> >- ljoin{append{'x; 't1}; 'x; 't1} }

interactive ljoin_la2 't :
   [wf] sequent { <H> >- 'c in Heap } -->
   [wf] sequent { <H> >- 'x in Heap } -->
   [wf] sequent { <H> >- 't in Heap } -->
   [wf] sequent { <H> >- 't1 in Heap } -->
   [wf] sequent { <H> >- 't2 in Heap } -->
   sequent { <H> >- ljoin{'c; 'x; 't} } -->
   sequent { <H> >- ljoin{'t; 't1; 't2} } -->
   sequent { <H> >- ljoin{'c; append{'x; 't1}; 't2} }

(* The halves of a pair store. *)
interactive_rw st_h_pair {| reduce |} : st_h{('a, 'b)} <--> 'a
interactive_rw st_r_pair {| reduce |} : st_r{('a, 'b)} <--> 'b

(* The same at stores, as the frame rule consumes them. *)
interactive st_union_ra 's :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- exst t: Store. (st_union{'t; 's2; 'sf} & st_union{'s0; 's1; 't}) }

interactive st_union_la 't :
   [wf] sequent { <H> >- 'c in Store } -->
   [wf] sequent { <H> >- 'x in Store } -->
   [wf] sequent { <H> >- 't in Store } -->
   [wf] sequent { <H> >- 't1 in Store } -->
   [wf] sequent { <H> >- 't2 in Store } -->
   sequent { <H> >- st_union{'c; 'x; 't} } -->
   sequent { <H> >- st_union{'t; 't1; 't2} } -->
   sequent { <H> >- exst u: Store. (st_union{'u; 'x; 't1} & st_union{'c; 'u; 't2}) }

interactive triple_frame :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple{'P; 'e; 'Q} } -->
   sequent { <H> >- triple{star{'P; 'R}; 'e; lambda{v. star{'Q 'v; 'R}}} }
