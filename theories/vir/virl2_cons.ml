(*
 * O95 VIR L2, the MetaPRL arm: CONS clause 3 (OBJECT-L1 s8.3), DIRECTION (i), LOCAL UNCOUNTED DRAFT.
 * Clause 3 is held as two directions plus agreement (vir ruled (C), 2026-11-04 01:19), with a
 * REPRESENTATION DEVIATION declared in DECLARATIONS-L2: the framework has no rule packaging co-halting
 * into one bar equality between two different fixpoints, and adding one would be a new prim.
 *
 * Direction (i): for a closed typed L1 program e and any store s, if den2{e; s} halts then
 * den{e} = fst{den2{e; s}} in bar{BTerm{0}} and snd{den2{e; s}} = s (the store is untouched).
 * Route: den2_adequate gives a run of (e, s) to a terminal (ret a, s'); an L2 run from an L1
 * configuration is the L1 run with the store fixed (lift_iter, by cons2 at each step, the iterates
 * typed by iter_inv), so s' = s and e reaches ret a in L1; den is constant along a typed L1 run
 * (den_iter, by den_sound); and the meaning of a terminal is its value (den_term).  0 new prims.
 * It rests on what den2_adequate rests on (itt_bar_res's adm_res_set, sixth pass SOUND).
 *)
extends Virl2_adeq

open Basic_tactics

(* The L1 run, one step further. *)
interactive_rw iter1_succ :
   ('n in nat) -->
   l1iter{'n +@ 1; 'e} <--> decide{l1iter{'n; 'e}; e1. ifthenelse{is_terminal{'e1}; inl{'e1}; l1step{'e1}}; x. inr{it}}

(* An L1 evaluator result as a squiggle. *)
interactive sum1_sq :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- 'x = 'y in BTerm{0} + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* One step of the lifted run: L2's iterate step at (e1, s) is L1's at e1, the store unchanged (cons2). *)
interactive lift_step :
   [wf] sequent { <H> >- 'e1 in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e1} = 0 in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- ifthenelse{is_terminal{'e1}; inl{('e1, 's)}; l2step{('e1, 's)}} =
      decide{ifthenelse{is_terminal{'e1}; inl{'e1}; l1step{'e1}}; e2. inl{('e2, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

(* THE RUN LIFT: an n-step L2 run from (e, s), e a closed typed L1 program, is e's n-step L1 run with s fixed. *)
interactive lift_iter 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- all n: nat. l2iter{'n; ('e, 's)} = decide{l1iter{'n; 'e}; e1. inl{('e1, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

(* The meaning is constant along a typed L1 run (den_sound at each step). *)
interactive den_iter 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. (l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit => den{'e} = den{'e1} in bar{BTerm{0}}) }

(* The meaning of a closed terminal L1 term is the value it returns. *)
interactive den_term :
   [wf] sequent { <H> >- 'e1 in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e1} = 0 in int } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- retv{'e1} = inl{'v} in BTerm + unit } -->
   sequent { <H> >- den{'e1} = 'v in bar{BTerm{0}} }

(* CONS CLAUSE 3, DIRECTION (i). *)
interactive cons3_i 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- halts{den2{'e; 's}} } -->
   sequent { <H> >- den{'e} = fst{den2{'e; 's}} in bar{BTerm{0}} & snd{den2{'e; 's}} = 's in Store }

(* DIRECTION (ii), its L2 half: a run of (e, s) to a terminal (ret a, s1) makes den2 the value with s1.
   den2 is constant along an L2 run (den2_sound at each step), and at a terminal it is (retv, store). *)
interactive den2_iter :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- all n: nat. all c1: BTerm{0} * Store. (l2iter{'n; ('e, 's)} = inl{'c1} in (BTerm{0} * Store) + unit =>
      den2c{('e, 's)} = den2c{'c1} in bar{BTerm{0} * Store}) }

interactive den2_term :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- is_terminal{'e1} = btrue in bool } -->
   sequent { <H> >- retv{'e1} = inl{'v} in BTerm + unit } -->
   sequent { <H> >- den2c{('e1, 's1)} = ('v, 's1) in bar{BTerm{0} * Store} }
