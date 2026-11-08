(*
 * O95 VIR L4, the MetaPRL arm: totality on closed configurations, in the style of virl2_tot.
 * The triple (F6) and adequacy quantify over reach4, which is a type only when l4reach, hence l4succ, is
 * total on Cfg4 = BTerm{0} * (Store * Locks).  This file builds that up: the lock value is a closed term,
 * aeval4 returns a closed value, one effect returns a closed value and a store and a lock table, the list
 * forms (opt2l, lmap, cmap) keep their element type, and l4succ / fault4 are total by BTerm induction.
 *)
extends Virl4_step
extends Virl2_tot

open Basic_tactics

interactive lockv0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- lockv{'l} in BTerm{0} }

interactive aeval4_0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- aeval4{'t} in BTerm{0} + unit }

interactive lockid_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- lockid{'c} in int + unit }

interactive argev40_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => argev4{'t} in list{BTerm{0}} + unit }

interactive argev40_wf :
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   sequent { <H> >- argev4{'al} in list{BTerm{0}} + unit }

interactive locks_univ {| intro [] |} : sequent { <H> >- Locks in univ[1:l] }
interactive locks_type {| intro [] |} : sequent { <H> >- Locks Type }
interactive lk0_wf {| intro [] |} : sequent { <H> >- lk0 in Locks }

interactive lk_fst_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- fst{'k} in Heap }

interactive lk_snd_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- snd{'k} in Heap }

interactive lk_pair_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in Heap } -->
   [wf] sequent { <H> >- 'b in Heap } -->
   sequent { <H> >- ('a, 'b) in Locks }

interactive heap_cons_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'h in Heap } -->
   sequent { <H> >- ('a, 'b) :: 'h in Heap }

interactive sk_fst_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- fst{'sk} in Store }

interactive sk_snd_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- snd{'sk} in Locks }

interactive is_lockop_wf {| intro [] |} :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- is_lockop{'o} in bool }

interactive lfresh_wf {| intro [] |} :
   [wf] sequent { <H> >- 'b in Heap } -->
   sequent { <H> >- lfresh{'b} in int }

(* One lock operation / one effect on closed argument values returns a closed value, a store and a lock table. *)
interactive lockop0_wf :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- lockop{'o; 'vs; 's; 'k} in (BTerm{0} * (Store * Locks)) + unit }

interactive effstep40_wf :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- effstep4{'o; 'vs; 'sk} in (BTerm{0} * (Store * Locks)) + unit }

interactive blocks4_wf {| intro [] |} :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- blocks4{'o; 'vs; 'k} in bool }

(* The list forms keep their element type. *)
interactive opt2l_wf {| intro [] |} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   sequent { <H> >- opt2l{'x} in list{'A} }

interactive lmap_wf 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'B Type } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in 'B } -->
   sequent { <H> >- lmap{'l; c. 'F['c]} in list{'B} }

interactive cmap_wf 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'B Type } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in list{'B} } -->
   sequent { <H> >- cmap{'l; c. 'F['c]} in list{'B} }

(* The value a closed ret returns, and the join of two closed rets. *)
interactive cfg4_type {| intro [] |} : sequent { <H> >- Cfg4 Type }

interactive retv4_0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H> >- retv4{'e} in BTerm{0} + unit }

interactive subst2_wf :
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   sequent { <H> >- subst{subst{'b; 'v1}; 'v2} in BTerm{0} }

interactive join4_0_wf :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- join4{'e1; 'e2; 'b; 'sk} in list{Cfg4} }
