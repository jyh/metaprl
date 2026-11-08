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

interactive frame_in_e :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [main] sequent { <H>; p: st_union3{'s0; 'sp; 'si; 'sf}; q: st_union{'sp; 's; 'sR}; t: Store; st_union{'t; 'sR; 'sf};
      st_union3{'s0; 's; 'si; 't} >- 'C } -->
   sequent { <H>; p: st_union3{'s0; 'sp; 'si; 'sf}; q: st_union{'sp; 's; 'sR} >- 'C }

interactive frame_out_e :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 't in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [main] sequent { <H>; p: st_union3{'s0; 's1; 'si1; 't}; q: st_union{'t; 'sR; 'sf}; v: Store; st_union{'v; 's1; 'sR};
      st_union3{'s0; 'v; 'si1; 'sf} >- 'C } -->
   sequent { <H>; p: st_union3{'s0; 's1; 'si1; 't}; q: st_union{'t; 'sR; 'sf} >- 'C }

(* The terminal clause under a frame: Q at s gives Q * R at s (+) sR. *)
interactive term_frame_e :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H>; a: st_union{'sp; 's; 'sR}; b: holds{'R; 'sR}; d: decide{retv4{'e}; w. holds{'Q 'w; 's}; x. void} >-
      decide{retv4{'e}; w. holds{lambda{v. star{'Q 'v; 'R}} 'w; 'sp}; x. void} }

(* THE FRAME RULE (F6), by induction on the step index: a framed store's safety is the unframed one's with the frame
   moved into the environment's frame at every step and back out at every successor. *)
interactive safe4_frame_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all sR: Store. all sp: Store.
      (st_union{'sp; 's; 'sR} => holds{'R; 'sR} => safe4{'n; 'e; 's; 'J; 'Q} =>
         safe4{'n; 'e; 'sp; 'J; lambda{v. star{'Q 'v; 'R}}}) }

interactive triple4_frame :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- triple4{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- triple4{'J; star{'P; 'R}; 'e; lambda{v. star{'Q 'v; 'R}}} }

(* Instantiate the forall at hypothesis j with fst of the variable bound at hypothesis k. *)
let fst_op = (dest_term << fst{'z} >>).term_op
let instFstT j k = funT (fun p ->
   Itt_logic.instHypT [mk_term fst_op [Refiner.Refiner.Term.mk_bterm [] (mk_var_term (Sequent.nth_binding p k))]] j)
let instVarT j k = funT (fun p -> Itt_logic.instHypT [mk_var_term (Sequent.nth_binding p k)] j)
