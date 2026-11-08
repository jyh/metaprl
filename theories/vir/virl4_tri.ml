(*
 * O95 VIR L4, the MetaPRL arm: the triple, DEFINED SEMANTICALLY from the step (DECLARATIONS-L4 F6; not a proof system).
 *
 * Thread-local safety in Vafeiadis's operational form (ideas only), step-indexed by n:
 *    safe4{0; e; s; J; Q}      true
 *    safe4{n+1; e; s; J; Q}    (1) e terminal  =>  Q (its value) holds at s, and
 *                              (2) for every frame sf, every lock table k and every store si that is EXACTLY the
 *                                  regions of k's free locks, each holding contents its invariant J(i) accepts
 *                                  (invs{J; k; si}), and s0 = s (+) si (+) sf store_ok:
 *                                  (a) (e, (s0, k)) is not fault4, and
 *                                  (b) every successor c of (e, (s0, k)) splits as s1 (+) si1 (+) sf with the SAME
 *                                      frame, si1 exactly the free locks' regions of c's table under J, and
 *                                      safe4{n; e'; s1; J; Q}.
 *    triple4{J; P; e; Q}       all n s. P s => safe4{n; e; s; J; Q}
 * J : int -> list{int} -> U is the invariant table newlock's index names (F13); the triple is parametric in it, so
 * "newlock extends J" is already the table (the index is the term's, the invariant J's).  An acquire moves a region
 * from si to s, a release moves it back and must land in invs (so its contents satisfy J: N3 has no triple); the
 * environment (other threads) is the quantification over sf and k at EVERY step.  invs also asks that two free locks
 * never share a base (a region is one resource).
 * Q : BTerm{0} -> Assn, read at the returned value (retv4, a lock value included).
 *)
extends Virl4_tot
extends Virl2_triple

open Basic_tactics

(* The invariant table's type: an index to a predicate on a region's contents (F5, F13). *)
define unfold_InvT : InvT <--> (int -> list{int} -> univ[1:l])

(* The contents of cells p .. p+n-1 of a heap, in order (inr when one is missing). *)
define unfold_rcont : rcont{'h; 'p; 'n} <-->
   ind{'n; inl{nil}; k, r. decide{'r; l. decide{lget{'h; 'p +@ ('k -@ 1)}; v. inl{append{'l; 'v :: nil}}; x. inr{it}}; x. inr{it}}}

(* Lock l is free in the table k (fst (snd k) maps it to 0). *)
define unfold_lkfree : lkfree{'k; 'l} <--> (lget{fst{snd{'k}}; 'l} = inl{0} in int + unit)

(* si is EXACTLY the regions of k's free locks, each holding contents its invariant accepts. *)
define unfold_invs : invs{'J; 'k; 'si} <-->
   ((all l: int. (lkfree{'k; 'l} =>
       exst p: int. exst n: nat. exst i: int. exst c: list{int}.
          (lget{fst{'k}; 'l} = inl{'p} in int + unit & lget{st_r{'si}; 'p} = inl{'n} in int + unit &
           lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit & rcont{st_h{'si}; 'p; 'n} = inl{'c} in list{int} + unit &
           ('J 'i 'c)))) &
    (all l1: int. all l2: int. all p: int. (lkfree{'k; 'l1} => lkfree{'k; 'l2} =>
       lget{fst{'k}; 'l1} = inl{'p} in int + unit => lget{fst{'k}; 'l2} = inl{'p} in int + unit => 'l1 = 'l2 in int)) &
    (all q: int. all n: int. (lget{st_r{'si}; 'q} = inl{'n} in int + unit =>
       exst l: int. (lkfree{'k; 'l} & lget{fst{'k}; 'l} = inl{'q} in int + unit))) &
    (all a: int. all v: int. (lget{st_h{'si}; 'a} = inl{'v} in int + unit =>
       exst q: int. exst n: int. (lget{st_r{'si}; 'q} = inl{'n} in int + unit & ('q <= 'a & 'a < 'q +@ 'n)))))

(* s0 = s (+) si (+) sf. *)
define unfold_st_union3 : st_union3{'s0; 's; 'si; 'sf} <-->
   (exst s1: Store. (st_union{'s0; 's1; 'sf} & st_union{'s1; 's; 'si}))

(* The step-indexed safety, as a function of (e, s) by ind on n. *)
define unfold_safe4 : safe4{'n; 'e; 's; 'J; 'Q} <-->
   (ind{'n; lambda{e. lambda{s. "true"}}; m, r. lambda{e. lambda{s.
      ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holds{'Q 'w; 's}; x. void}) &
       (all sf: Store. all si: Store. all s0: Store. all k: Locks.
          (invs{'J; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
             ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
              (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
                 exst s1: Store. exst si1: Store.
                    (invs{'J; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & ('r fst{'c} 's1))))))))}}} 'e 's)

define unfold_triple4 : triple4{'J; 'P; 'e; 'Q} <-->
   (all n: nat. all s: Store. (holds{'P; 's} => safe4{'n; 'e; 's; 'J; 'Q}))

dform invt_df : InvT = `"InvT"

(* Well-formedness. *)
interactive invt_univ {| intro [] |} : sequent { <H> >- InvT in univ[2:l] }
interactive invt_wf {| intro [] |} : sequent { <H> >- InvT Type }

interactive rcont_wf {| intro [] |} :
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- rcont{'h; 'p; 'n} in list{int} + unit }

interactive lkfree_univ {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- lkfree{'k; 'l} in univ[1:l] }

interactive invs_univ {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- invs{'J; 'k; 'si} in univ[1:l] }

interactive st_union3_univ {| intro [] |} :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} in univ[1:l] }

(* store_ok as a member of the universe (virl2_store states it as a type; safe4's recursion lands in univ[1:l]). *)
interactive kdist_univ {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   sequent { <H> >- kdist{'l} in univ[1:l] }

interactive store_ok_univ {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- store_ok{'s} in univ[1:l] }

interactive safe4_univ {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- safe4{'n; 'e; 's; 'J; 'Q} in univ[1:l] }

interactive triple4_univ {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- triple4{'J; 'P; 'e; 'Q} in univ[1:l] }

(* The step equations (the definition read one level). *)
interactive_rw safe4_zero : safe4{0; 'e; 's; 'J; 'Q} <--> "true"

interactive_rw safe4_succ : ('n in nat) --> safe4{'n +@ 1; 'e; 's; 'J; 'Q} <-->
   ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holds{'Q 'w; 's}; x. void}) &
    (all sf: Store. all si: Store. all s0: Store. all k: Locks.
       (invs{'J; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
          ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
           (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
              exst s1: Store. exst si1: Store.
                 (invs{'J; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4{'n; fst{'c}; 's1; 'J; 'Q})))))))
