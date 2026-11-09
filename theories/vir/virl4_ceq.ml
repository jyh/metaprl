(*
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F16), the MAIN statement: on a closed l2ok term, L4's checker tc4m computes
 * what L2's checker tc2m computes.  ceP is virl2_sems's srcP with tc4m on the left and tc2m on the right; the node case meets
 * ty_eq4 / no_cap4 / tc_arrow4 on a child's result or an annotation, which is lock-free by l2ok_lf (and virl4_cer's cer0_wf).
 *)
extends Virl4_cer

open Basic_tactics

(* An l2ok term is lock-free (l2ok rejects lock_op at every node, and recurses as lockfree does). *)
interactive l2ok_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} in bool }

interactive l2ok_lf_list_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. ("assert"{l2ok{'c}} => "assert"{lockfree{'c}})} =>
      ("assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
       "assert"{list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}) }

interactive l2ok_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{l2ok{'t}} => "assert"{lockfree{'t}} }

interactive l2ok_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} = btrue in bool } -->
   sequent { <H> >- lockfree{'t} = btrue in bool }
