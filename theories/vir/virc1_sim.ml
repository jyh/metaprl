(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1 (part 2): anf is a lockstep
 * simulation of -->2.  STATED BEFORE ANY PROOF (OBJECT-COMPILER §5: a stage's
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

(* THE LOCKSTEP SIMULATION (S1 part 2). *)
interactive anf_step :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; 'e}, 's)} = inl{(anfk{0; 'e1}, 's1)} in (BTerm{0} * Store) + unit }

interactive anf_stuck :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; 'e}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

(* A run of n steps: the source returns v iff its flattening returns anfv{v}. *)
interactive anf_run :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2run{'n; (anfk{0; 'e}, 's)} = decide{l2run{'n; ('e, 's)}; v. inl{anfk{1; 'v}}; x. inr{it}} in BTerm{0} + unit }
