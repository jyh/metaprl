(*
 * O95 VIR L4, the MetaPRL arm: the rules of the triple (F6: par, newlock, acquire, release, frame, let), each a theorem
 * about triple4 as virl4_tri defines it; none is an axiom. First the store algebra the frame rule consumes.
 *)
extends Virl4_tri

open Basic_tactics
open Itt_squiggle

(* Disjoint union is symmetric. *)
interactive union_eta :
   [wf] sequent { <H> >- 'y in int + unit } -->
   sequent { <H> >- decide{'y; v. inl{'v}; x. inr{it}} = 'y in int + unit }

interactive ljoin_comm :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- ljoin{'l; 'l2; 'l1} }

interactive st_union_comm :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- st_union{'s; 's2; 's1} }

(* Elimination forms of the union algebra on the LAST hypotheses (the witness a fresh variable, never a name typed). *)
interactive comm_e :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   [main] sequent { <H>; p: st_union{'s; 's1; 's2}; st_union{'s; 's2; 's1} >- 'C } -->
   sequent { <H>; p: st_union{'s; 's1; 's2} >- 'C }

(* c = x (+) t, t = t1 (+) t2  ==>  c = u (+) t2 with u = x (+) t1. *)
interactive la_e :
   [wf] sequent { <H> >- 'c in Store } -->
   [wf] sequent { <H> >- 'x in Store } -->
   [wf] sequent { <H> >- 't in Store } -->
   [wf] sequent { <H> >- 't1 in Store } -->
   [wf] sequent { <H> >- 't2 in Store } -->
   [main] sequent { <H>; p: st_union{'c; 'x; 't}; q: st_union{'t; 't1; 't2}; u: Store; st_union{'u; 'x; 't1};
      st_union{'c; 'u; 't2} >- 'C } -->
   sequent { <H>; p: st_union{'c; 'x; 't}; q: st_union{'t; 't1; 't2} >- 'C }

(* s0 = s (+) sf, s = s1 (+) s2  ==>  s0 = s1 (+) t with t = s2 (+) sf. *)
interactive ra_e :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [main] sequent { <H>; p: st_union{'s0; 's; 'sf}; q: st_union{'s; 's1; 's2}; t: Store; st_union{'t; 's2; 'sf};
      st_union{'s0; 's1; 't} >- 'C } -->
   sequent { <H>; p: st_union{'s0; 's; 'sf}; q: st_union{'s; 's1; 's2} >- 'C }

(* The frame's two regroupings of s0 = s (+) si (+) sf: into the step (sp = s (+) sR), and back out of it. *)
interactive st3_frame_in 'sp :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   sequent { <H> >- st_union3{'s0; 'sp; 'si; 'sf} } -->
   sequent { <H> >- st_union{'sp; 's; 'sR} } -->
   sequent { <H> >- exst t: Store. (st_union{'t; 'sR; 'sf} & st_union3{'s0; 's; 'si; 't}) }

interactive st3_frame_out 't :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 't in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union3{'s0; 's1; 'si1; 't} } -->
   sequent { <H> >- st_union{'t; 'sR; 'sf} } -->
   sequent { <H> >- exst v: Store. (st_union{'v; 's1; 'sR} & st_union3{'s0; 'v; 'si1; 'sf}) }

interactive frame_in_e :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [main] sequent { <H>; p: st_union3{'s0; 'sp; 'si; 'sf}; q: st_union{'sp; 's; 'sR}; t: Store; st_union{'t; 'sR; 'sf};
      st_union3{'s0; 's; 'si; 't} >- 'C } -->
   sequent { <H>; p: st_union3{'s0; 'sp; 'si; 'sf}; q: st_union{'sp; 's; 'sR} >- 'C }

interactive frame_out_e :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 't in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [main] sequent { <H>; p: st_union3{'s0; 's1; 'si1; 't}; q: st_union{'t; 'sR; 'sf}; v: Store; st_union{'v; 's1; 'sR};
      st_union3{'s0; 'v; 'si1; 'sf} >- 'C } -->
   sequent { <H>; p: st_union3{'s0; 's1; 'si1; 't}; q: st_union{'t; 'sR; 'sf} >- 'C }

(* The terminal clause under a frame: Q at s gives Q * R at s (+) sR. *)
interactive term_frame_e :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H>; a: st_union{'sp; 's; 'sR}; b: holds{'R; 'sR}; d: decide{retv4{'e}; w. holds{'Q 'w; 's}; x. void} >-
      decide{retv4{'e}; w. holds{lambda{v. star{'Q 'v; 'R}} 'w; 'sp}; x. void} }

(* THE FRAME RULE (F6), by induction on the step index: a framed store's safety is the unframed one's with the frame
   moved into the environment's frame at every step and back out at every successor. *)
interactive safe4_frame_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all sR: Store. all sp: Store.
      (st_union{'sp; 's; 'sR} => holds{'R; 'sR} => safe4{'n; 'e; 's; 'J; 'Q} =>
         safe4{'n; 'e; 'sp; 'J; lambda{v. star{'Q 'v; 'R}}}) }

interactive triple4_frame :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- triple4{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- triple4{'J; star{'P; 'R}; 'e; lambda{v. star{'Q 'v; 'R}}} }

(* Instantiate the forall at hypothesis j with fst of the variable bound at hypothesis k. *)
let fst_op = (dest_term << fst{'z} >>).term_op
let instFstT j k = funT (fun p ->
   Itt_logic.instHypT [mk_term fst_op [Refiner.Refiner.Term.mk_bterm [] (mk_var_term (Sequent.nth_binding p k))]] j)
let instVarT j k = funT (fun p -> Itt_logic.instHypT [mk_var_term (Sequent.nth_binding p k)] j)

(* THE let RULE (F15 let, declared before this proof at 3fdea281e).  First the let's step and fault at a GENERAL bound
   term, one level (the step4_let_* / fault4_let_* equations are per head form). *)
interactive_rw fault4_let_gen :
   fault4{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)} <-->
   ifthenelse{is_terminal{'e1}; decide{retv4{'e1}; v. bfalse; x. btrue}; fault4{('e1, 'sk)}}

interactive_rw l4succ_let_gen :
   l4succ{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)} <-->
   dest_bterm{'e1; l1, r1. nil; d1, op1, st1.
      ifthenelse{is_same_op{'op1; ret_op};
         opt2l{decide{aeval4{hd{'st1}}; v. inl{('e2['v], 'sk)}; x. inr{it}}};
         lmap{l4succ{('e1, 'sk)}; c1. (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}}}

(* K1, both cases: a let does not fault when its bound term is terminal at a value, or is not terminal and does not. *)
interactive let_nofault_t 'v :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- "assert"{is_terminal{'e1}} } -->
   sequent { <H> >- retv4{'e1} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- "not"{fault4{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)} = btrue in bool} }

interactive let_nofault_nt :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- "not"{"assert"{is_terminal{'e1}}} } -->
   sequent { <H> >- "not"{fault4{('e1, 'sk)} = btrue in bool} } -->
   sequent { <H> >- "not"{fault4{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)} = btrue in bool} }

(* Case analysis on a member of A + unit (virl2_rules' sum_cases, restated for this module's ML). *)
interactive sumc4 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit >- 'C } -->
   [main] sequent { <H>; 'x = inr{it} in 'A + unit >- 'C } -->
   sequent { <H> >- 'C }

(* A member of lmap over Cfg4, eliminated on the LAST hypothesis: some member c of the list with x = F c. *)
interactive lmap_cfg_e :
   [wf] sequent { <H> >- 'l in list{Cfg4} } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   [wf] sequent { <H>; c: Cfg4 >- 'F['c] in Cfg4 } -->
   [main] sequent { <H>; m: mem{'x; lmap{'l; c. 'F['c]}; Cfg4}; c: Cfg4; mem{'c; 'l; Cfg4}; 'x = 'F['c] in Cfg4 >- 'C } -->
   sequent { <H>; m: mem{'x; lmap{'l; c. 'F['c]}; Cfg4} >- 'C }

(* K2 in conclusion form (the case split let_succ_e below eliminates). *)
interactive let_succ_cases :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   sequent { <H> >- mem{'c; l4succ{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)}; Cfg4} } -->
   sequent { <H> >- ("assert"{is_terminal{'e1}} & exst v: BTerm{0}. (retv4{'e1} = inl{'v} in BTerm{0} + unit &
         'c = ('e2['v], 'sk) in Cfg4)) or
      ("not"{"assert"{is_terminal{'e1}}} & exst c1: Cfg4. (mem{'c1; l4succ{('e1, 'sk)}; Cfg4} &
         'c = (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1}) in Cfg4)) }

(* K2, as an elimination on the LAST hypothesis: a successor of a let is the body at the bound term's value (bound term
   terminal) or the let over a successor of the bound term (not terminal). *)
interactive let_succ_e :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [main] sequent { <H>; p: mem{'c; l4succ{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)}; Cfg4}; "assert"{is_terminal{'e1}};
      v: BTerm{0}; retv4{'e1} = inl{'v} in BTerm{0} + unit; 'c = ('e2['v], 'sk) in Cfg4 >- 'C } -->
   [main] sequent { <H>; p: mem{'c; l4succ{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)}; Cfg4}; "not"{"assert"{is_terminal{'e1}}};
      c1: Cfg4; mem{'c1; l4succ{('e1, 'sk)}; Cfg4}; 'c = (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1}) in Cfg4 >- 'C } -->
   sequent { <H>; p: mem{'c; l4succ{(e_let{'ty; 'e1; x. 'e2['x]}, 'sk)}; Cfg4} >- 'C }

(* Case analysis on whether a closed term is terminal. *)
interactive term_cases 'e :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [main] sequent { <H>; "assert"{is_terminal{'e}} >- 'C } -->
   [main] sequent { <H>; "not"{"assert"{is_terminal{'e}}} >- 'C } -->
   sequent { <H> >- 'C }

(* The let's safety from its bound term's and its body's, by induction on the step index. *)
interactive safe4_let_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   sequent { <H> >- all v: BTerm{0}. all m: nat. all s1: Store. (holds{'R 'v; 's1} => safe4{'m; 'e2['v]; 's1; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all s: Store.
      (safe4{'n; 'e1; 's; 'J; 'R} => safe4{'n; e_let{'ty; 'e1; x. 'e2['x]}; 's; 'J; 'Q}) }

(* THE let RULE: {P} e1 {v. R v} and, for every closed v, {R v} e2[v] {Q} give {P} let x <- e1 in e2 {Q} (one J). *)
interactive triple4_let 'R :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> Assn } -->
   sequent { <H> >- triple4{'J; 'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple4{'J; 'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- triple4{'J; 'P; e_let{'ty; 'e1; x. 'e2['x]}; 'Q} }

(* THE par RULE (F15 par, declared before this proof at 9ddae8cd6).  First safe4's downward closure. *)
interactive safe4_mono_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. (safe4{'n +@ 1; 'e; 's; 'J; 'Q} => safe4{'n; 'e; 's; 'J; 'Q}) }

(* A successor of a par: its join (both sides terminal at values), a step of its left side, or of its right side. *)
interactive par_succ_cases :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   sequent { <H> >- mem{'c; l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)}; Cfg4} } -->
   sequent { <H> >- ("assert"{is_terminal{'e1}} & "assert"{is_terminal{'e2}} & exst v1: BTerm{0}. exst v2: BTerm{0}.
         (retv4{'e1} = inl{'v1} in BTerm{0} + unit & retv4{'e2} = inl{'v2} in BTerm{0} + unit & 'c = ('e['v1; 'v2], 'sk) in Cfg4)) or
      (exst c1: Cfg4. (mem{'c1; l4succ{('e1, 'sk)}; Cfg4} &
         'c = (e_par{'t1; 't2; fst{'c1}; 'e2; x1, x2. 'e['x1; 'x2]}, snd{'c1}) in Cfg4)) or
      (exst c2: Cfg4. (mem{'c2; l4succ{('e2, 'sk)}; Cfg4} &
         'c = (e_par{'t1; 't2; 'e1; fst{'c2}; x1, x2. 'e['x1; 'x2]}, snd{'c2}) in Cfg4)) }

(* The same, as an elimination on the LAST hypothesis (three cases: join, left step, right step). *)
interactive par_succ_e :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   [main] sequent { <H>; p: mem{'c; l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)}; Cfg4}; "assert"{is_terminal{'e1}}; "assert"{is_terminal{'e2}}; v1: BTerm{0}; v2: BTerm{0};
      retv4{'e1} = inl{'v1} in BTerm{0} + unit; retv4{'e2} = inl{'v2} in BTerm{0} + unit; 'c = ('e['v1; 'v2], 'sk) in Cfg4 >- 'C } -->
   [main] sequent { <H>; p: mem{'c; l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)}; Cfg4}; c1: Cfg4; mem{'c1; l4succ{('e1, 'sk)}; Cfg4};
      'c = (e_par{'t1; 't2; fst{'c1}; 'e2; x1, x2. 'e['x1; 'x2]}, snd{'c1}) in Cfg4 >- 'C } -->
   [main] sequent { <H>; p: mem{'c; l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)}; Cfg4}; c2: Cfg4; mem{'c2; l4succ{('e2, 'sk)}; Cfg4};
      'c = (e_par{'t1; 't2; 'e1; fst{'c2}; x1, x2. 'e['x1; 'x2]}, snd{'c2}) in Cfg4 >- 'C } -->
   sequent { <H>; p: mem{'c; l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)}; Cfg4} >- 'C }

(* L2's star_intro, restated for this module's ML (starIntroT below supplies its two stores by hypothesis). *)
interactive star4_intro 's1 's2 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- holds{'P; 's1} } -->
   sequent { <H> >- holds{'Q; 's2} } -->
   sequent { <H> >- holds{star{'P; 'Q}; 's} }

(* Booleans read off propositions (for the fault4 case analysis). *)
interactive tr_true :
   sequent { <H> >- "assert"{'b} } -->
   sequent { <H> >- 'b = btrue in bool }

interactive ntr_false :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "not"{"assert"{'b}} } -->
   sequent { <H> >- 'b = bfalse in bool }

interactive nottrue_false :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "not"{'b = btrue in bool} } -->
   sequent { <H> >- 'b = bfalse in bool }

(* A par does not fault when neither side does and each terminal side is at a value. *)
interactive par_nofault :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   sequent { <H> >- "not"{fault4{('e1, 'sk)} = btrue in bool} } -->
   sequent { <H> >- "not"{fault4{('e2, 'sk)} = btrue in bool} } -->
   sequent { <H> >- all u: "assert"{is_terminal{'e1}}. exst v: BTerm{0}. retv4{'e1} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- all u: "assert"{is_terminal{'e2}}. exst v: BTerm{0}. retv4{'e2} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- "not"{fault4{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)} = btrue in bool} }

(* The par's safety from its sides' and its body's, by induction on the step index (F15 par plan). *)
interactive safe4_par_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> Assn } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   sequent { <H> >- all v1: BTerm{0}. all v2: BTerm{0}. all m: nat. all s: Store.
      (holds{star{'Q1 'v1; 'Q2 'v2}; 's} => safe4{'m; 'e['v1; 'v2]; 's; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all e2: BTerm{0}. all s1: Store. all s2: Store. all s: Store.
      (st_union{'s; 's1; 's2} => safe4{'n; 'e1; 's1; 'J; 'Q1} => safe4{'n; 'e2; 's2; 'J; 'Q2} => safe4{'n; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 's; 'J; 'Q}) }

(* THE par RULE (F6, Q3): {P1} e1 {Q1}, {P2} e2 {Q2} and, for every closed v1 v2, {Q1 v1 * Q2 v2} e[v1; v2] {Q} give
   {P1 * P2} par {Q}; no side condition naming a region. *)
interactive triple4_par 'Q1 'Q2 :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P1 in Assn } -->
   [wf] sequent { <H> >- 'P2 in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> Assn } -->
   sequent { <H> >- triple4{'J; 'P1; 'e1; 'Q1} } -->
   sequent { <H> >- triple4{'J; 'P2; 'e2; 'Q2} } -->
   sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- triple4{'J; star{'Q1 'v1; 'Q2 'v2}; 'e['v1; 'v2]; 'Q} } -->
   sequent { <H> >- triple4{'J; star{'P1; 'P2}; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 'Q} }

(* Case-split the scrutinee of the decide in a membership goal (read off the goal, never retyped), at BTerm{0} + unit,
   by sumc4 (virl2_rules' sum_cases restated here, since that rule is not in this module's ML scope). *)
let decSumT = funT (fun p ->
   let _, d, _ = Itt_equal.dest_equal (Sequent.concl p) in
   let x = (dest_bterm (List.hd (dest_term d).term_terms)).bterm in
   sumc4 x << BTerm{0} >>)

(* A let's membership in BTerm{0} at the bound term read off the goal, from the hypothesis all z: BTerm{0}. let ... in
   BTerm{0} (found by its shape). Leaves the bound term's own membership. *)
let instLetT = funT (fun p ->
   let _, t, _ = Itt_equal.dest_equal (Sequent.concl p) in
   let e1 = match (dest_term t).term_terms with
         [_; b; _] -> (dest_bterm b).bterm
       | _ -> raise (RefineError ("instLetT", StringError "not a let membership")) in
   let op = opname_of_term t in
   let ok i = try
         let h = Sequent.nth_hyp p i in
         Itt_logic.is_all_term h &&
            (let _, _, b = Itt_logic.dest_all h in let _, m, _ = Itt_equal.dest_equal b in Opname.eq (opname_of_term m) op)
      with _ -> false in
   let rec find i = if i > Sequent.hyp_count p then raise (RefineError ("instLetT", StringError "no let hypothesis"))
      else if ok i then i else find (i + 1) in
   Itt_logic.instHypT [e1] (find 1) thenMT nthHypT (-1))

(* Rewrite by c in every hypothesis it applies to (rwHypsT (sweepDnC unfold_Cfg4): a component's membership reads off a
   pair type; the definition's rewrite is not in this module's ML scope, so it is passed in). *)
let rwHypsT c = funT (fun p ->
   let n = Sequent.hyp_count p in
   let is_hyp i = try ignore (Sequent.nth_hyp p i); true with _ -> false in
   let rec go i = if i > n then idT else if is_hyp i then tryT (rw c i) thenT go (i + 1) else go (i + 1) in go 1)

(* term_cases at the variable bound at hypothesis k. *)
let termCasesT k = funT (fun p -> term_cases (mk_var_term (Sequent.nth_binding p k)))

(* sumc4 on retv4 of the variable bound at hypothesis k; let_nofault_t at the value bound at hypothesis k. *)
let retv4_op = (dest_term << retv4{'e} >>).term_op
let retCasesT k = funT (fun p ->
   sumc4 (mk_term retv4_op [mk_bterm [] (mk_var_term (Sequent.nth_binding p k))]) << BTerm{0} >>)
let nofaultTT k = funT (fun p -> let_nofault_t (mk_var_term (Sequent.nth_binding p k)))

(* A par's membership in BTerm{0} at the two sides read off the goal, from the hypothesis
   all z1, z2: BTerm{0}. par ... in BTerm{0} (found by its shape). Leaves the sides' memberships. *)
let instParT = funT (fun p ->
   let _, t, _ = Itt_equal.dest_equal (Sequent.concl p) in
   let a, b = match (dest_term t).term_terms with
         [_; _; a; b; _] -> (dest_bterm a).bterm, (dest_bterm b).bterm
       | _ -> raise (RefineError ("instParT", StringError "not a par membership")) in
   let op = opname_of_term t in
   let ok i = try
         let h = Sequent.nth_hyp p i in
         Itt_logic.is_all_term h &&
            (let _, _, b1 = Itt_logic.dest_all h in let _, _, b2 = Itt_logic.dest_all b1 in
             let _, m, _ = Itt_equal.dest_equal b2 in Opname.eq (opname_of_term m) op)
      with _ -> false in
   let rec find i = if i > Sequent.hyp_count p then raise (RefineError ("instParT", StringError "no par hypothesis"))
      else if ok i then i else find (i + 1) in
   Itt_logic.instHypT [a; b] (find 1) thenMT nthHypT (-1))

(* A second-order body's membership e[a1; ...] in BTerm{0}, from the hypothesis all v1 ... : BTerm{0}. e[v1; ...] in
   BTerm{0}: the arguments read off the goal, the hypothesis found by its arity. *)
let instSoT = funT (fun p ->
   let _, t, _ = Itt_equal.dest_equal (Sequent.concl p) in
   if not (is_so_var_term t) then raise (RefineError ("instSoT", StringError "not a second-order body"));
   let v, _, args = dest_so_var t in
   let rec strip n h = if n = 0 then h else let _, _, b = Itt_logic.dest_all h in strip (n - 1) b in
   let ok i = try
         let h = Sequent.nth_hyp p i in
         let _, m, _ = Itt_equal.dest_equal (strip (List.length args) h) in
         is_so_var_term m && (let w, _, _ = dest_so_var m in Lm_symbol.eq w v)
      with _ -> false in
   let rec find i = if i > Sequent.hyp_count p then raise (RefineError ("instSoT", StringError "no body hypothesis"))
      else if ok i then i else find (i + 1) in
   Itt_logic.instHypT args (find 1) thenMT nthHypT (-1))

(* star4_intro at the stores bound at hypotheses i and j. *)
let starIntroT i j = funT (fun p ->
   star4_intro (mk_var_term (Sequent.nth_binding p i)) (mk_var_term (Sequent.nth_binding p j)))
