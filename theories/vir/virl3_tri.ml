(*
 * O95 VIR L3, the MetaPRL arm: R4 (the router triple), R5 (the frame property) (DECLARATIONS-L3 E4).
 * Semantic route (E3's set: virl2_triple, virl2_rules, virl2_den, virl2_adeq): F's meaning on the region is a
 * value (R3's path lemmas), so by den2_adequate and reach_det its runs end there and never fault.
 *)
extends Virl3_eq

open Basic_tactics

(* Well-formedness at a configuration term (autoT does not infer the product from a hypothesis on a term). *)
interactive l3_fst_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- fst{'c} in BTerm{0} }

interactive l3_snd_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- snd{'c} in Store }

(* A configuration whose meaning is a pair: the meaning halts, so the bar equality holds in the type itself. *)
interactive l3_den_T :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'sq in Store } -->
   sequent { <H> >- den2c{'c} = ('v, 'sq) in bar{BTerm{0} * Store} } -->
   sequent { <H> >- den2c{'c} = ('v, 'sq) in BTerm{0} * Store }

(* ... and the run of c reaches that pair (adequacy, squashed). *)
interactive l3_adq_pair :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'sq in Store } -->
   sequent { <H> >- den2c{'c} = ('v, 'sq) in bar{BTerm{0} * Store} } -->
   sequent { <H> >- squash{adq{'c; ('v, 'sq)}} }

(* A stuck configuration (not terminal, no step) runs to nothing after one step. *)
interactive l3_stuck_iter :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- all j: nat. l2iter{'j +@ 1; 'c} = inr{it} in (BTerm{0} * Store) + unit }

(* A run that reaches a terminal never meets a fault (determinism: before the terminal the run is the terminal's
 * prefix; after a stuck configuration the run is inr). *)
interactive l3_nofault 'c 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   sequent { <H> >- reach{'c; 'c1} } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- reach{'c; 'c2} } -->
   sequent { <H> >- is_fault{'c2} = bfalse in bool }

(* What a reached terminal of c0 is, when c0's meaning is the pair (v, sq): its store is sq and its value v. *)
interactive l3_adq_snd 'c0 'v :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'sq in Store } -->
   sequent { <H> >- squash{adq{'c0; ('v, 'sq)}} } -->
   sequent { <H> >- reach{'c0; 'c} } -->
   sequent { <H> >- is_terminal{fst{'c}} = btrue in bool } -->
   sequent { <H> >- snd{'c} = 'sq in Store }
interactive l3_adq_retv 'c0 'sq :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'sq in Store } -->
   sequent { <H> >- squash{adq{'c0; ('v, 'sq)}} } -->
   sequent { <H> >- reach{'c0; 'c} } -->
   sequent { <H> >- is_terminal{fst{'c}} = btrue in bool } -->
   sequent { <H> >- retv{fst{'c}} = inl{'v} in BTerm + unit }

(* THE BRIDGE: a configuration whose meaning is the pair (v, sq) satisfies trun{c0; sf; Q} for any frame sf that sq
 * splits off as s1 (+) sf with Q v at s1. Any program; the router is one instance. *)
interactive l3_trun_den 'v 'sq 's1 :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'sq in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   sequent { <H> >- den2c{'c0} = ('v, 'sq) in bar{BTerm{0} * Store} } -->
   sequent { <H> >- st_union{'sq; 's1; 'sf} } -->
   sequent { <H> >- holds{'Q 'v; 's1} } -->
   sequent { <H> >- trun{'c0; 'sf; 'Q} }
