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

(* R8 (DECLARATIONS-L3 E4; INFORMED, vir @98,973,184): a store sigma8, built from the empty store by alloc(87) and six
 * stores (so store_ok by the operation lemmas), with the magic correct and sender = NS = 4. F reaches a FAULT (the bucket
 * load at 83 + 4 = 87 is out of the region), so no triple whose precondition admits sigma8 holds. R1 is its typing. *)
define unfold_l3_sst : l3_sst{'i; 'v; 's} <--> decide{st_store{0; 'i; 'v; 's}; r. snd{'r}; x. 's}
define unfold_l3_s8a : l3_s8a <--> decide{st_alloc{87; st0}; r. snd{'r}; x. st0}
define unfold_l3_s8 : l3_s8 <--> l3_sst{7; 4; l3_sst{6; 77; l3_sst{5; 83; l3_sst{4; 71; l3_sst{3; 49; l3_sst{0; 24; l3_s8a}}}}}}
define unfold_l3_s8_0 : l3_s8_0 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 0) :: (5, 0) :: (4, 0) :: (3, 0) :: (2, 0) :: (1, 0) :: (0, 0) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_1 : l3_s8_1 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 0) :: (5, 0) :: (4, 0) :: (3, 0) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_2 : l3_s8_2 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 0) :: (5, 0) :: (4, 0) :: (3, 49) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_3 : l3_s8_3 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 0) :: (5, 0) :: (4, 71) :: (3, 49) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_4 : l3_s8_4 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 0) :: (5, 83) :: (4, 71) :: (3, 49) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_5 : l3_s8_5 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 0) :: (6, 77) :: (5, 83) :: (4, 71) :: (3, 49) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))
define unfold_l3_s8_6 : l3_s8_6 <--> (((86, 0) :: (85, 0) :: (84, 0) :: (83, 0) :: (82, 0) :: (81, 0) :: (80, 0) :: (79, 0) :: (78, 0) :: (77, 0) :: (76, 0) :: (75, 0) :: (74, 0) :: (73, 0) :: (72, 0) :: (71, 0) :: (70, 0) :: (69, 0) :: (68, 0) :: (67, 0) :: (66, 0) :: (65, 0) :: (64, 0) :: (63, 0) :: (62, 0) :: (61, 0) :: (60, 0) :: (59, 0) :: (58, 0) :: (57, 0) :: (56, 0) :: (55, 0) :: (54, 0) :: (53, 0) :: (52, 0) :: (51, 0) :: (50, 0) :: (49, 0) :: (48, 0) :: (47, 0) :: (46, 0) :: (45, 0) :: (44, 0) :: (43, 0) :: (42, 0) :: (41, 0) :: (40, 0) :: (39, 0) :: (38, 0) :: (37, 0) :: (36, 0) :: (35, 0) :: (34, 0) :: (33, 0) :: (32, 0) :: (31, 0) :: (30, 0) :: (29, 0) :: (28, 0) :: (27, 0) :: (26, 0) :: (25, 0) :: (24, 0) :: (23, 0) :: (22, 0) :: (21, 0) :: (20, 0) :: (19, 0) :: (18, 0) :: (17, 0) :: (16, 0) :: (15, 0) :: (14, 0) :: (13, 0) :: (12, 0) :: (11, 0) :: (10, 0) :: (9, 0) :: (8, 0) :: (7, 4) :: (6, 77) :: (5, 83) :: (4, 71) :: (3, 49) :: (2, 0) :: (1, 0) :: (0, 24) :: nil), ((0, 87) :: nil))

interactive l3_st0_ok : sequent { <H> >- store_ok{st0} }
interactive l3_s8a_ok : sequent { <H> >- store_ok{l3_s8a} }
interactive l3_sst_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l3_sst{'i; 'v; 's} in Store }
interactive l3_s8a_wf {| intro [] |} : sequent { <H> >- l3_s8a in Store }
interactive l3_s8_wf {| intro [] |} : sequent { <H> >- l3_s8 in Store }
interactive l3_sst_ok :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{l3_sst{'i; 'v; 's}} }
interactive l3_s8_ok : sequent { <H> >- store_ok{l3_s8} }
interactive l3_iter_inl :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   sequent { <H> >- decide{l2iter{'n; 'c0}; x. btrue; y. bfalse} = btrue in bool } -->
   sequent { <H> >- l2iter{'n; 'c0} = inl{decide{l2iter{'n; 'c0}; x. 'x; y. 'c0}} in (BTerm{0} * Store) + unit }
(* R8's run on a normal-form store: l3_s8 reduces to the literal l3_s8_6 ONE OPERATION AT A TIME through literal
 * intermediate stores (a one-shot reduction of the nested chain copies each unreduced inner store into inb, lset and
 * the fallback branch, and grew past 8 GB). F's 18-step prefix ends at the bucket load (83 + 4 = 87, out of the
 * region) and step 19 is inr, so the configuration at 18 is a fault (l3_fault_iter: generic, no second evaluation). *)
interactive l3_s8n_wf {| intro [] |} : sequent { <H> >- l3_s8_6 in Store }
interactive_rw l3_s8a_nf : l3_s8a <--> l3_s8_0
interactive_rw l3_s8_st1 : l3_sst{0; 24; l3_s8_0} <--> l3_s8_1
interactive_rw l3_s8_st2 : l3_sst{3; 49; l3_s8_1} <--> l3_s8_2
interactive_rw l3_s8_st3 : l3_sst{4; 71; l3_s8_2} <--> l3_s8_3
interactive_rw l3_s8_st4 : l3_sst{5; 83; l3_s8_3} <--> l3_s8_4
interactive_rw l3_s8_st5 : l3_sst{6; 77; l3_s8_4} <--> l3_s8_5
interactive_rw l3_s8_st6 : l3_sst{7; 4; l3_s8_5} <--> l3_s8_6
interactive_rw l3_s8_nf : l3_s8 <--> l3_s8_6
interactive l3_r8_iter :
   sequent { <H> >- decide{l2iter{18; (subst{l3_F; capv{0}}, l3_s8_6)}; x. btrue; y. bfalse} = btrue in bool }
interactive l3_r8_iter19 :
   sequent { <H> >- decide{l2iter{19; (subst{l3_F; capv{0}}, l3_s8_6)}; x. bfalse; y. btrue} = btrue in bool }
interactive l3_iter_inr :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   sequent { <H> >- decide{l2iter{'n; 'c0}; x. bfalse; y. btrue} = btrue in bool } -->
   sequent { <H> >- l2iter{'n; 'c0} = inr{it} in (BTerm{0} * Store) + unit }
(* A configuration reached at step n from which step n + 1 is inr is a fault: not terminal (else the run would stay
 * inl), and its step is inr. *)
interactive l3_fault_iter 'n 'c0 :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l2iter{'n; 'c0} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2iter{'n +@ 1; 'c0} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- is_fault{'c} = btrue in bool }
interactive r8_stuck : sequent { <H> >- exst c: BTerm{0} * Store. (reach{(subst{l3_F; capv{0}}, l3_s8); 'c} & (is_fault{'c} = btrue in bool)) }
interactive r8 :
   sequent { <H> >- all P: Assn. all Q: BTerm -> Assn. (holds{'P; l3_s8} => "not"{triple{'P; subst{l3_F; capv{0}}; 'Q}}) }
