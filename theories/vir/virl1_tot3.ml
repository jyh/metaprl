(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5 foundation, part 3:
 * on CLOSED terms the evaluator returns closed values.  aeval's recursive
 * results only reach interp, whose results (venc, vbool) are closed whatever
 * its arguments, so this needs one unfolding and aeval_wf, not an induction.
 *)
extends Virl1_tot2

open Basic_tactics

interactive interp0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- interp{'p; 'v1; 'v2} in BTerm{0} + unit }

interactive aeval0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- aeval{'t} in BTerm{0} + unit }

(* subst_wf at a stated depth: the form the step function's cases need. *)
interactive subst_wf_eq 'n :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 'n +@ 1 in int } -->
   sequent { <H> >- subst{'e; 't} in BTerm{'n} }

interactive app_val0_wf :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- app_val{'f; 'v} in BTerm{0} + unit }
