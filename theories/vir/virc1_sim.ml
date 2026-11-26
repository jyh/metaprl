(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1 (part 2): anf is a simulation of -->2
 * modulo anf (the lockstep form was refuted before any proof: M-S1-1 below).  STATED BEFORE ANY PROOF (OBJECT-COMPILER §5: a stage's
 * theorem is not stated after its proof).  Proofs owed; see the S1 design page.
 *
 * anfb{b}: anf under one binder (a let body or an effect continuation).
 *
 * The claim that NO fo2 premise is needed here is part of the statement: a
 * lam/fix value reaches an expression position only through app_val, and
 * anf flattens every lam/fix in a ret or app position and leaves anfv{x} at
 * every variable, so a substituted value is flattened where it lands.  If a
 * proof needs fo2, that is a finding against this header, written as one.
 *)
extends Virc1_anf
extends Virl2_step

open Basic_tactics

define unfold_anfb : anfb{'b} <--> bind{x. anfk{0; subst{'b; 'x}}}

(* anfv is idempotent on closed atoms. *)
interactive anfv_idem :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- anfk{1; anfk{1; 'a}} ~ anfk{1; 'a} }

(* aeval2 commutes with anfv: an atom's value, flattened, is the flattened atom's value. *)
interactive aeval2_anfv :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval2{anfk{1; 'a}} ~ decide{aeval2{'a}; v. inl{anfk{1; 'v}}; x. inr{it}} }

(* THE COMMUTATION LEMMA: substituting a value, then flattening, is flattening, then substituting the flattened value. *)
interactive anf_subst :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- bdepth{'b} = 1 in nat } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- anfk{0; subst{'b; 'v}} ~ subst{anfb{'b}; anfk{1; 'v}} }

(* FINDING M-S1-1 (head 185, 11-25, BEFORE any proof of this file): the syntactic lockstep
 * statement head 184 wrote here,
 *    l2step{(e, s)} = inl{(e1, s1)}  ==>  l2step{(anf{e}, s)} = inl{(anf{e1}, s1)},
 * is FALSE. L2 steps a let by congruence on its bound expression (step2_let_if, step2_let_app),
 * and a step can expose a let in bound position that anf would have rotated: cx below steps to
 * c1t1, whose flattening is c1t1f (c1t1_anf), while cx is ALREADY flat (cx_anf), so anf{cx} steps to c1t1 itself,
 * whose bound expression is still a let (cx_anf_step). The same happens at let-of-app (a function body that is a
 * let). RESTATED: the simulation holds MODULO anf: the flattened program takes one step to a term with the same
 * flattening as the source's successor. (Head 185 first proved this witness against the head-184 definition,
 * 2e7400488; it is re-proved here against the depth-aware anf of S1-F4 (a).) *)
define unfold_cx : cx <-->
   e_let{ty_int; e_if{a_true; e_let{ty_int; e_ret{lit1}; z. e_ret{'z}}; e_ret{lit0}}; x. e_ret{'x}}

interactive cx_step : sequent { <H> >- l2step{(cx, st0)} ~ inl{(c1t1, st0)} }
interactive_rw cx_anf : anfk{0; cx} <--> cx
interactive cx_anf_step : sequent { <H> >- l2step{(anfk{0; cx}, st0)} ~ inl{(c1t1, st0)} }

(* anf is idempotent on closed expressions (anf_step's successor is not itself flat). *)
interactive anf_idem :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- anfk{0; anfk{0; 'e}} ~ anfk{0; 'e} }

(* THE SIMULATION (S1 part 2), modulo anf. *)
interactive anf_step :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; 'e}, 's)}; c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_stuck :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; 'e}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

(* A run of n steps returns the same value, compared after flattening (RESTATED with M-S1-1: a run
 * of the flattened program passes through terms that are not themselves flat, so its value is
 * compared under anfv on both sides; at int and bool the comparison is equality). *)
interactive anf_run :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{l2run{'n; (anfk{0; 'e}, 's)}; v. inl{anfk{1; 'v}}; x. inr{it}} = decide{l2run{'n; ('e, 's)}; v. inl{anfk{1; 'v}}; x. inr{it}} in BTerm{0} + unit }
