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
