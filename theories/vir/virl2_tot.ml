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
