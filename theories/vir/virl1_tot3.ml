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

(* A component of a closed node: depth b + k with b = 0. *)
interactive bterm2_shift 'b :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'b in nat } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = 'b +@ 'k in nat } -->
   sequent { <H> >- 'b = 0 in nat } -->
   sequent { <H> >- 'x in BTerm{'k} }

interactive depth_eq 'b :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'b in nat } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- bdepth{'x} = 'b +@ 'k in nat } -->
   sequent { <H> >- 'b = 0 in nat } -->
   sequent { <H> >- 'k = bdepth{'x} in int }

interactive depth_eq0 :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- 0 +@ 0 = bdepth{'x} in int }

interactive subst_wf_sh 'b :
   [wf] sequent { <H> >- 'b in nat } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 'b +@ 1 in nat } -->
   sequent { <H> >- 'b = 0 in nat } -->
   sequent { <H> >- subst{'e; 't} in BTerm{0} }

(* The app and if cases of l1step, as lemmas (so each is checked on its own). *)
interactive l1step_app0 :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- decide{aeval{'a}; f. decide{aeval{'b}; v. app_val{'f; 'v}; x. inr{it}}; x. inr{it}} in BTerm{0} + unit }

interactive l1step_if0 :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- decide{aeval{'a}; v. ifthenelse{is_true{'v}; inl{'e1}; ifthenelse{is_false{'v}; inl{'e2}; inr{it}}}; x. inr{it}} in BTerm{0} + unit }

(* l1step recurses on a direct child (the bound expression of a let): one-level induction.
   The antecedent is arithmetic, so the motive is a type. *)
interactive l1step0_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => l1step{'t} in BTerm{0} + unit }

interactive l1step0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1step{'e} in BTerm{0} + unit }
