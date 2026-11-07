(* O95 VIR tooling line (amend-22 D4): ifault2_wf re-proved by walkT + kidsIHT, to measure the tactic against the hand script. *)
extends Virl2_triple
extends Vir_walk

open Basic_tactics

interactive ifault2_wf_w :
   [wf] sequent { <H> >- 'sg in Store } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ifault2{'t; 'sg} in bool }

(* Demonstrations (tooling line): a hypothesis found by its term, and a squiggle hypothesis used by its term. *)
interactive walk_demo1 :
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- 'a = 1 in int } -->
   sequent { <H> >- 1 = 'a in int }

interactive walk_demo2 :
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 'x ~ 3 } -->
   sequent { <H> >- 'x = 3 in int }
