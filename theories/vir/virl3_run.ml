(*
 * O95 VIR L3, the MetaPRL arm: R6 (run_tokens) (DECLARATIONS-L3 E4; plan l3/R6-PLAN.md, BLIND).
 * n calls of F on one 87-cell world, the host writing LEN (cell 0) and the wire bytes (3..66) of the next frame between
 * calls: n instances of R4 sequenced in the logic (no L2 loop), and the emits by sender s number at most f(K + s).
 *)
extends Virl3_tri

open Basic_tactics

(* The host's write of the next frame w into the world f: cells 0 and 3..66 from w, every other cell from f. *)
define unfold_l3_wr : l3_wr{'f; 'w} <-->
   lambda{i. ifthenelse{bor{beq_int{'i; 0}; band{le_bool{3; 'i}; lt_bool{'i; 67}}}; 'w 'i; 'f 'i}}

(* The world after the calls ws from f (a left fold of write-then-F). *)
define unfold_l3_runf : l3_runf{'f; 'ws} <-->
   (list_ind{'ws; lambda{g. 'g}; w, t, r. lambda{g. 'r (l3_fpost{l3_wr{'g; 'w}})}} 'f)

(* F emits at g: the four conditions of l3_fpost's case tree, in its order (l3_emc); and with sender s (l3_em). *)
define unfold_l3_emc : l3_emc{'g} <-->
   ifthenelse{lt_bool{24; ('g 0) +@ 1};
      ifthenelse{beq_int{l3_rd32{'g; 0}; 1297303345};
         ifthenelse{beq_int{'g (67 +@ ((l3_rd32{'g; 4} *@ 4) +@ l3_rd32{'g; 8})); 1};
            lt_bool{0; 'g (83 +@ l3_rd32{'g; 4})}; bfalse}; bfalse}; bfalse}
define unfold_l3_em : l3_em{'g; 's} <--> ifthenelse{beq_int{l3_rd32{'g; 4}; 's}; l3_emc{'g}; bfalse}

(* The number of emits by s over the calls ws from f. *)
define unfold_l3_cnt : l3_cnt{'f; 'ws; 's} <-->
   (list_ind{'ws; lambda{g. 0}; w, t, r. lambda{g.
      ifthenelse{l3_em{l3_wr{'g; 'w}; 's}; 1; 0} +@ ('r (l3_fpost{l3_wr{'g; 'w}}))}} 'f)

(* Every frame in ws is well formed on the wire (l3_layf reads cells 3..66 only). *)
define unfold_l3_wsok : l3_wsok{'ws} <--> list_ind{'ws; "true"; w, t, r. l3_layf{'w} & 'r}

(* The n calls as n instances of R4, each at the world the previous call left, with its precondition's pure part
 * (layout of the written world) holding there. *)
define unfold_l3_calls : l3_calls{'p; 'f; 'ws} <-->
   (list_ind{'ws; lambda{g. "true"}; w, t, r. lambda{g.
      l3_layf{l3_wr{'g; 'w}} & triple{star{l3_rat{'p; l3_wr{'g; 'w}}; pure{l3_layf{l3_wr{'g; 'w}}}}; subst{l3_F; capv{'p}};
         lambda{v. star{pure{'v = capv{'p} in BTerm}; l3_rat{'p; l3_fpost{l3_wr{'g; 'w}}}}}} &
      ('r (l3_fpost{l3_wr{'g; 'w}}))}} 'f)

(* Well-formedness, and the one-step forms of the folds. *)
interactive l3_wr_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'w in int -> int } -->
   sequent { <H> >- l3_wr{'f; 'w} in int -> int }
interactive l3_emc_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- l3_emc{'g} in bool }
interactive l3_em_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- l3_em{'g; 's} in bool }
interactive l3_runf_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   sequent { <H> >- l3_runf{'f; 'ws} in int -> int }
interactive l3_runf_app_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- (l3_runf{'f; 'ws}) 'i in int }
interactive l3_cnt_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- l3_cnt{'f; 'ws; 's} in int }
interactive l3_wsok_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   sequent { <H> >- l3_wsok{'ws} in univ[1:l] }
interactive_rw l3_runf_nil : l3_runf{'f; nil} <--> 'f
interactive_rw l3_runf_cons : l3_runf{'f; 'w :: 'ws} <--> l3_runf{l3_fpost{l3_wr{'f; 'w}}; 'ws}
interactive_rw l3_cnt_nil : l3_cnt{'f; nil; 's} <--> 0
interactive_rw l3_cnt_cons : l3_cnt{'f; 'w :: 'ws; 's} <-->
   ifthenelse{l3_em{l3_wr{'f; 'w}; 's}; 1; 0} +@ l3_cnt{l3_fpost{l3_wr{'f; 'w}}; 'ws; 's}
interactive_rw l3_calls_nil : l3_calls{'p; 'f; nil} <--> "true"
interactive_rw l3_calls_cons : l3_calls{'p; 'f; 'w :: 'ws} <-->
   (l3_layf{l3_wr{'f; 'w}} & triple{star{l3_rat{'p; l3_wr{'f; 'w}}; pure{l3_layf{l3_wr{'f; 'w}}}}; subst{l3_F; capv{'p}};
      lambda{v. star{pure{'v = capv{'p} in BTerm}; l3_rat{'p; l3_fpost{l3_wr{'f; 'w}}}}}} & l3_calls{'p; l3_fpost{l3_wr{'f; 'w}}; 'ws})
interactive_rw l3_wsok_nil : l3_wsok{nil} <--> "true"
interactive_rw l3_wsok_cons : l3_wsok{'w :: 'ws} <--> (l3_layf{'w} & l3_wsok{'ws})

(* The bucket cell K + s under the host write and under F. *)
interactive l3_lt_f :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'b <= 'a } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ bfalse }
interactive l3_wr_K :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'w in int -> int } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } -->
   sequent { <H> >- (l3_wr{'g; 'w}) (83 +@ 's) = 'g (83 +@ 's) in int }
interactive l3_post_K0 :
   [wf] sequent { <H> >- 'h in int -> int } -->
   sequent { <H> >- 0 <= l3_rd32{'h; 4} } -->
   sequent { <H> >- (l3_fpost{'h}) (83 +@ l3_rd32{'h; 4}) = ('h (83 +@ l3_rd32{'h; 4})) -@ ifthenelse{l3_emc{'h}; 1; 0} in int }
interactive l3_post_K :
   [wf] sequent { <H> >- 'h in int -> int } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } -->
   sequent { <H> >- (l3_fpost{'h}) (83 +@ 's) = ('h (83 +@ 's)) -@ ifthenelse{l3_em{'h; 's}; 1; 0} in int }

interactive l3_post_K0nn :
   [wf] sequent { <H> >- 'h in int -> int } -->
   sequent { <H> >- 0 <= l3_rd32{'h; 4} } -->
   sequent { <H> >- 0 <= 'h (83 +@ l3_rd32{'h; 4}) } -->
   sequent { <H> >- 0 <= (l3_fpost{'h}) (83 +@ l3_rd32{'h; 4}) }
interactive l3_post_Knn :
   [wf] sequent { <H> >- 'h in int -> int } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } -->
   sequent { <H> >- 0 <= 'h (83 +@ 's) } -->
   sequent { <H> >- 0 <= (l3_fpost{'h}) (83 +@ 's) }

(* The induction steps, as lemmas over the rule's own variables (so no proof names an introduced variable). *)
interactive l3_cnt_step :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'u in int -> int } -->
   [wf] sequent { <H> >- 'v in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } -->
   sequent { <H> >- all g: int -> int. l3_cnt{'g; 'v; 's} +@ ((l3_runf{'g; 'v}) (83 +@ 's)) = 'g (83 +@ 's) in int } -->
   sequent { <H> >- l3_cnt{'g; 'u :: 'v; 's} +@ ((l3_runf{'g; 'u :: 'v}) (83 +@ 's)) = 'g (83 +@ 's) in int }
interactive l3_nn_step :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'u in int -> int } -->
   [wf] sequent { <H> >- 'v in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } -->
   sequent { <H> >- all g: int -> int. (0 <= 'g (83 +@ 's) => 0 <= (l3_runf{'g; 'v}) (83 +@ 's)) } -->
   sequent { <H> >- 0 <= 'g (83 +@ 's) } -->
   sequent { <H> >- 0 <= (l3_runf{'g; 'u :: 'v}) (83 +@ 's) }
interactive l3_lt_t :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ btrue }
interactive l3_wr_in :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'w in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- 3 <= 'i } -->
   sequent { <H> >- 'i < 67 } -->
   sequent { <H> >- (l3_wr{'g; 'w}) 'i = 'w 'i in int }
interactive l3_layf_wr :
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'w in int -> int } -->
   sequent { <H> >- l3_layf{'w} } -->
   sequent { <H> >- l3_layf{l3_wr{'g; 'w}} }
interactive l3_seq_step :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 'u in int -> int } -->
   [wf] sequent { <H> >- 'v in list{int -> int} } -->
   sequent { <H> >- l3_layf{'u} } -->
   sequent { <H> >- all g: int -> int. l3_calls{'p; 'g; 'v} } -->
   sequent { <H> >- l3_calls{'p; 'g; 'u :: 'v} }

(* Statements (R6). *)
interactive r6_seq :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   sequent { <H> >- l3_wsok{'ws} } -->
   sequent { <H> >- l3_calls{'p; 'f; 'ws} }

interactive r6_cons :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } --> sequent { <H> >- 's < 4 } -->
   sequent { <H> >- l3_cnt{'f; 'ws; 's} +@ ((l3_runf{'f; 'ws}) (83 +@ 's)) = 'f (83 +@ 's) in int }

interactive r6_nonneg :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } --> sequent { <H> >- 's < 4 } -->
   sequent { <H> >- 0 <= 'f (83 +@ 's) } -->
   sequent { <H> >- 0 <= (l3_runf{'f; 'ws}) (83 +@ 's) }

interactive r6 :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'ws in list{int -> int} } -->
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- 0 <= 's } --> sequent { <H> >- 's < 4 } -->
   sequent { <H> >- 0 <= 'f (83 +@ 's) } -->
   sequent { <H> >- l3_cnt{'f; 'ws; 's} <= 'f (83 +@ 's) }
