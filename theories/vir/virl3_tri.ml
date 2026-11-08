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

(* R4's assertions (DECLARATIONS-L3 E4 R4). RegionAt(p, 87, f) as an exact-footprint assertion; layout(f) on f alone;
 * one cell of f updated. *)
define unfold_l3_rat : l3_rat{'p; 'f} <--> lambda{s.
   (lget{st_r{'s}; 'p} = inl{87} in int + unit) &
   (all i: int. ((0 <= 'i) => ('i < 87) => (lget{st_h{'s}; 'p +@ 'i} = inl{'f 'i} in int + unit))) &
   (all a: int. ("not"{(('p <= 'a) & ('a < 'p +@ 87))} => (lget{st_h{'s}; 'a} = inr{it} in int + unit))) &
   (all q: int. ("not"{'q = 'p in int} => (lget{st_r{'s}; 'q} = inr{it} in int + unit)))}
define unfold_l3_layf : l3_layf{'f} <-->
   ((all i: int. ((3 <= 'i) => ('i < 67) => ((0 <= 'f 'i) & ('f 'i < 256)))) & (l3_rd32{'f; 4} < 4) & (l3_rd32{'f; 8} < 4))
define unfold_l3_fset : l3_fset{'f; 'i; 'v} <--> lambda{j. ifthenelse{beq_int{'j; 'i}; 'v; 'f 'j}}

interactive l3_rat_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- l3_rat{'p; 'f} in Assn }
interactive l3_layf_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- l3_layf{'f} in univ[1:l] }
interactive l3_fset_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- l3_fset{'f; 'i; 'v} in int -> int }

(* The meaning of the terminal at any base. *)
interactive l3_den2_retp :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- den2c{(e_ret{capv{'p}}, 's)} = (capv{'p}, 's) in bar{BTerm{0} * Store} }

(* One store into the region keeps RegionAt, with f updated at that cell. *)
interactive l3_rat_upd :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 87 } -->
   sequent { <H> >- holds{l3_rat{'p; l3_fset{'f; 'i; 'v}}; (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s})} }

(* ... and keeps the frame split: the same store on the whole and on the region's part. *)
interactive l3_union_upd 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 87 } -->
   sequent { <H> >- st_union{(lset{st_h{'s0}; 'p +@ 'i; 'v}, st_r{'s0}); (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s}); 'sf} }

(* The region inside s gives the program's layout on the whole store s0 = s (+) sf. *)
interactive l3_rat_lay 's 'sf :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} } -->
   sequent { <H> >- l3_layf{'f} } -->
   sequent { <H> >- l3_lay{'s0; 'p; 'f} }

interactive l3_st0_wf {| intro [] |} : sequent { <H> >- st0 in Store }
interactive l3_app_type {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "type"{'P 's} }

(* A lookup through a union with an empty part is the other part's. *)
interactive l3_lget_emp 'l2 :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- all b: int. lget{'l2; 'b} = inr{it} in int + unit } -->
   sequent { <H> >- lget{'l; 'a} = lget{'l1; 'a} in int + unit }
(* RegionAt reads the store pointwise, so it moves between stores that agree pointwise. *)
interactive l3_rat_eq 's1 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   sequent { <H> >- all a: int. lget{st_h{'s}; 'a} = lget{st_h{'s1}; 'a} in int + unit } -->
   sequent { <H> >- all q: int. lget{st_r{'s}; 'q} = lget{st_r{'s1}; 'q} in int + unit } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's1} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} }
(* The two halves of R4's precondition. *)
interactive l3_P_rat :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{star{l3_rat{'p; 'f}; pure{l3_layf{'f}}}; 's} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} }
interactive l3_P_layf 'p 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{star{l3_rat{'p; 'f}; pure{l3_layf{'f}}}; 's} } -->
   sequent { <H> >- l3_layf{'f} }
(* R4's postcondition at the region's final store. *)
interactive l3_Q_intro :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   sequent { <H> >- holds{l3_rat{'p; 'g}; 's1} } -->
   sequent { <H> >- holds{star{pure{capv{'p} = capv{'p} in BTerm}; l3_rat{'p; 'g}}; 's1} }

interactive l3_pair_store {| intro [] |} :
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 'r in Heap } -->
   sequent { <H> >- ('h, 'r) in Store }

(* The bucket cell K + sender is inside the region (layout: sender < 4, bytes >= 0). *)
interactive l3_K_rng :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- l3_layf{'f} } -->
   sequent { <H> >- (0 <= 83 +@ l3_rd32{'f; 4}) & (83 +@ l3_rd32{'f; 4} < 87) }
(* The update lemmas over explicit (heap, regions) pairs, so they chain. *)
interactive l3_rat_pair :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; 's} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; (st_h{'s}, st_r{'s})} }
interactive l3_union_pair :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- st_union{(st_h{'s0}, st_r{'s0}); (st_h{'s}, st_r{'s}); 'sf} }
interactive l3_rat_upd2 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 'r in Heap } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; ('h, 'r)} } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 87 } -->
   sequent { <H> >- holds{l3_rat{'p; l3_fset{'f; 'i; 'v}}; (lset{'h; 'p +@ 'i; 'v}, 'r)} }
interactive l3_union_upd2 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'h0 in Heap } -->
   [wf] sequent { <H> >- 'r0 in Heap } -->
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 'r in Heap } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- st_union{('h0, 'r0); ('h, 'r); 'sf} } -->
   sequent { <H> >- holds{l3_rat{'p; 'f}; ('h, 'r)} } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 87 } -->
   sequent { <H> >- st_union{(lset{'h0; 'p +@ 'i; 'v}, 'r0); (lset{'h; 'p +@ 'i; 'v}, 'r); 'sf} }

(* f' of R4: f updated at the out cells (and at K + sender iff the frame is emitted), by r3's case tree. *)
define unfold_l3_fpost : l3_fpost{'f} <-->
   ifthenelse{lt_bool{24; ('f 0) +@ 1};
      ifthenelse{beq_int{l3_rd32{'f; 0}; 1297303345};
         ifthenelse{beq_int{'f (67 +@ ((l3_rd32{'f; 4} *@ 4) +@ l3_rd32{'f; 8})); 1};
            ifthenelse{lt_bool{0; 'f (83 +@ l3_rd32{'f; 4})};
               l3_fset{l3_fset{l3_fset{'f; 83 +@ l3_rd32{'f; 4}; ('f (83 +@ l3_rd32{'f; 4})) -@ 1}; 1; 0}; 2; 24};
               l3_fset{'f; 1; 2}};
            l3_fset{'f; 1; 2}};
         l3_fset{'f; 1; 2}};
      l3_fset{'f; 1; 1}}
interactive l3_fpost_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- l3_fpost{'f} in int -> int }

(* R4 (DECLARATIONS-L3 E4): the router triple for F. *)
interactive r4 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- triple{star{l3_rat{'p; 'f}; pure{l3_layf{'f}}}; subst{l3_F; capv{'p}};
      lambda{v. star{pure{'v = capv{'p} in BTerm}; l3_rat{'p; l3_fpost{'f}}}}} }

(* R5 (DECLARATIONS-L3 E4): (a) f' agrees with f off {K + sender, 1, 2}; (b) the triple beside any frame R. *)
interactive r5_agree :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "not"{'i = 1 in int} } -->
   sequent { <H> >- "not"{'i = 2 in int} } -->
   sequent { <H> >- "not"{'i = 83 +@ l3_rd32{'f; 4} in int} } -->
   sequent { <H> >- l3_fpost{'f} 'i = 'f 'i in int }
interactive r5_frame :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   sequent { <H> >- triple{star{star{l3_rat{'p; 'f}; pure{l3_layf{'f}}}; 'R}; subst{l3_F; capv{'p}};
      lambda{v. star{(lambda{w. star{pure{'w = capv{'p} in BTerm}; l3_rat{'p; l3_fpost{'f}}}}) 'v; 'R}}} }
