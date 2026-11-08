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
extends Virl2_rules

open Basic_tactics
open Itt_squiggle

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

(* The same as types (autoT reads Type goals through these). *)
interactive invs_wf {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- invs{'J; 'k; 'si} Type }

interactive st_union3_wf {| intro [] |} :
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} Type }

interactive safe4_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   sequent { <H> >- safe4{'n; 'e; 's; 'J; 'Q} Type }

interactive retq_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H> >- decide{retv4{'e}; w. holds{'Q 'w; 's}; x. void} Type }

(* List membership through append and cmap (the shapes l4succ and l4reach build). *)
interactive mem_append_elim 'l1 'l2 :
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'l1 in list{'T} } -->
   [wf] sequent { <H> >- 'l2 in list{'T} } -->
   sequent { <H> >- mem{'x; append{'l1; 'l2}; 'T} } -->
   sequent { <H> >- mem{'x; 'l1; 'T} or mem{'x; 'l2; 'T} }

interactive mem_cmap_aux 'A bind{c. 'F['c]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in list{'T} } -->
   sequent { <H> >- all l: list{'A}. (mem{'x; cmap{'l; c. 'F['c]}; 'T} => exst c: 'A. (mem{'c; 'l; 'A} & mem{'x; 'F['c]; 'T})) }

interactive mem_cmap_elim 'A 'l bind{c. 'F['c]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in list{'T} } -->
   sequent { <H> >- mem{'x; cmap{'l; c. 'F['c]}; 'T} } -->
   sequent { <H> >- exst c: 'A. (mem{'c; 'l; 'A} & mem{'x; 'F['c]; 'T}) }

interactive mem_lmap_aux 'A bind{c. 'F['c]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in 'T } -->
   sequent { <H> >- all l: list{'A}. (mem{'x; lmap{'l; c. 'F['c]}; 'T} => exst c: 'A. (mem{'c; 'l; 'A} & 'x = 'F['c] in 'T)) }

interactive mem_lmap_elim 'A 'l bind{c. 'F['c]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H>; c: 'A >- 'F['c] in 'T } -->
   sequent { <H> >- mem{'x; lmap{'l; c. 'F['c]}; 'T} } -->
   sequent { <H> >- exst c: 'A. (mem{'c; 'l; 'A} & 'x = 'F['c] in 'T) }

interactive mem_opt2l_elim 'y :
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'y in 'T + unit } -->
   sequent { <H> >- mem{'x; opt2l{'y}; 'T} } -->
   sequent { <H> >- 'y = inl{'x} in 'T + unit }

(* l4reach one level (the induction in adeq4_aux reads it). *)
interactive_rw l4reach_succ : ('m in nat) --> l4reach{'m +@ 1; 'c} <--> cmap{l4reach{'m; 'c}; c1. l4succ{'c1}}

(* One step keeps store_ok, by induction on the term (the pair quantified inside the motive), as l4succ0_aux. *)
(* The kit for the induction below: hd/tl as nth, a decide inverted, and the induction hypothesis at a child of
 * known shape (its operator decided, its shape entry 0). *)
interactive_rw t_hd_nth : hd{'l} <--> nth{'l; 0}
interactive_rw t_nth_tl : ('i in nat) --> nth{tl{'l}; 'i} <--> nth{'l; 'i +@ 1}

interactive dec4_inl 'x 'A bind{a. 'F['a]} 'R :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [wf] sequent { <H>; a: 'A >- 'F['a] in Cfg4 + unit } -->
   sequent { <H> >- decide{'x; a. 'F['a]; b. inr{it}} = inl{'R} in Cfg4 + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit; 'F['a] = inl{'R} in Cfg4 + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive kid_store_ih 'd 'op 'X 'i 't 'st :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in nat } -->
   sequent { <H> >- 'i < length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; v1. (bdepth{'v1} = 0 in nat => all sk: Store * Locks. all c1: Cfg4.
      (mem{'c1; l4succ{('v1, 'sk)}; Cfg4} => store_ok{fst{'sk}} => store_ok{fst{snd{'c1}}}))} } -->
   sequent { <H> >- 't ~ nth{'st; 'i} } -->
   sequent { <H> >- 't in BTerm{0} & (all sk: Store * Locks. all c1: Cfg4.
      (mem{'c1; l4succ{('t, 'sk)}; Cfg4} => store_ok{fst{'sk}} => store_ok{fst{snd{'c1}}})) }

(* l4succ one level at a constructor (its recursive calls left as l4succ). *)
interactive_rw l4succ_mkb :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l4succ{(mk_bterm{'d; 'op; 'st}, 'sk)} <-->
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. nil; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               opt2l{decide{aeval4{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sk)}; x. inr{it}}};
               lmap{l4succ{(hd{tl{'st}}, 'sk)}; c1.
                  (mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}}};
      ifthenelse{is_same_op{'op; par_op};
         append{join4{hd{tl{tl{'st}}}; hd{tl{tl{tl{'st}}}}; hd{tl{tl{tl{tl{'st}}}}}; 'sk};
         append{lmap{l4succ{(hd{tl{tl{'st}}}, 'sk)}; c1.
                   (mk_term{par_op; hd{'st} :: hd{tl{'st}} :: fst{'c1} :: hd{tl{tl{tl{'st}}}} :: hd{tl{tl{tl{tl{'st}}}}} :: nil},
                    snd{'c1})};
                lmap{l4succ{(hd{tl{tl{tl{'st}}}}, 'sk)}; c2.
                   (mk_term{par_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: fst{'c2} :: hd{tl{tl{tl{tl{'st}}}}} :: nil},
                    snd{'c2})}}};
      ifthenelse{is_same_op{'op; app_op};
         opt2l{decide{aeval4{hd{'st}}; g. decide{aeval4{hd{tl{'st}}}; v.
            decide{app_val{'g; 'v}; e1. inl{('e1, 'sk)}; x. inr{it}}; x. inr{it}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; if_op};
         opt2l{decide{aeval4{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sk)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sk)}; inr{it}}}; x. inr{it}}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. nil; d2, o, st2.
            opt2l{decide{argev4{hd{tl{tl{'st}}}}; vs.
               decide{effstep4{'o; 'vs; 'sk}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
               x. inr{it}}}};
      nil}}}}}

(* A membership in a dest_bterm whose variable branch is nil: the term is a node, named, and the member is in the node
 * branch (F a meta-variable here, so nothing in it reduces; memDestMkT below reads t and F off the hypothesis). *)
interactive mem_dest_mk 't 'x 'T bind{d, o, s. 'F['d; 'o; 's]} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- mem{'x; dest_bterm{'t; l, r. nil; d, o, s. 'F['d; 'o; 's]}; 'T} } -->
   [main] sequent { <H>; md: nat; mo: Operator; ms: list{BTerm}; compatible_shapes{'md; shape{'mo}; 'ms};
      't ~ mk_bterm{'md; 'mo; 'ms}; mem{'x; 'F['md; 'mo; 'ms]; 'T} >- 'C } -->
   sequent { <H> >- 'C }

(* Elimination forms on the hypothesis l4succ's clauses leave (each at hypothesis m, the clause's terms read from it). *)
interactive inl_cfg_e 'H :
   sequent { <H> >- store_ok{fst{'s}} } -->
   sequent { <H>; m: inl{('e, 's)} = inl{'x} in Cfg4 + unit; <J['m]> >- store_ok{fst{snd{'x}}} }

interactive dec_e 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'y in 'A + unit } -->
   [wf] sequent { <H>; a: 'A >- 'F['a] in Cfg4 + unit } -->
   [main] sequent { <H>; m: decide{'y; a. 'F['a]; b. inr{it}} = inl{'R} in Cfg4 + unit; a: 'A;
      'y = inl{'a} in 'A + unit; 'F['a] = inl{'R} in Cfg4 + unit >- 'C } -->
   sequent { <H>; m: decide{'y; a. 'F['a]; b. inr{it}} = inl{'R} in Cfg4 + unit >- 'C }

interactive opt_e :
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'y in 'T + unit } -->
   [main] sequent { <H>; m: mem{'x; opt2l{'y}; 'T}; 'y = inl{'x} in 'T + unit >- 'C } -->
   sequent { <H>; m: mem{'x; opt2l{'y}; 'T} >- 'C }

interactive app_e :
   [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H> >- 'x in 'T } -->
   [wf] sequent { <H> >- 'l1 in list{'T} } -->
   [wf] sequent { <H> >- 'l2 in list{'T} } -->
   [main] sequent { <H>; m: mem{'x; append{'l1; 'l2}; 'T}; mem{'x; 'l1; 'T} >- 'C } -->
   [main] sequent { <H>; m: mem{'x; append{'l1; 'l2}; 'T}; mem{'x; 'l2; 'T} >- 'C } -->
   sequent { <H>; m: mem{'x; append{'l1; 'l2}; 'T} >- 'C }

(* A member of a child's successors mapped by F keeps store_ok when F keeps it (the child's induction hypothesis). *)
interactive lmap_ih_e 'H :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   [wf] sequent { <H>; c: Cfg4 >- 'F['c] in Cfg4 } -->
   sequent { <H> >- all c: Cfg4. (store_ok{fst{snd{'c}}} => store_ok{fst{snd{'F['c]}}}) } -->
   sequent { <H> >- all sk1: Store * Locks. all c1: Cfg4.
      (mem{'c1; l4succ{('t, 'sk1)}; Cfg4} => store_ok{fst{'sk1}} => store_ok{fst{snd{'c1}}}) } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; m: mem{'x; lmap{l4succ{('t, 'sk)}; c. 'F['c]}; Cfg4}; <J['m]> >- store_ok{fst{snd{'x}}} }

interactive sq_d0_e 'H :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 's in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'o}; 's} } -->
   [main] sequent { <H>; q: 't ~ mk_bterm{'d; 'o; 's}; <J['q]>; 'd = 0 in nat >- 'C['q] } -->
   sequent { <H>; q: 't ~ mk_bterm{'d; 'o; 's}; <J['q]> >- 'C['q] }

interactive same_op_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [main] sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]>; 'o = 'X in Operator >- 'C['q] } -->
   sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]> >- 'C['q] }

(* The clauses whose successor keeps the pair sk (app, if), at the shapes l4succ_app0 / l4succ_if0 type. *)
interactive app_store_e 'H :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; m: mem{'x; opt2l{decide{aeval4{'a}; g. decide{aeval4{'b}; v.
      decide{app_val{'g; 'v}; e1. inl{('e1, 'sk)}; y. inr{it}}; y. inr{it}}; y. inr{it}}}; Cfg4}; <J['m]> >-
      store_ok{fst{snd{'x}}} }

interactive if_store_e 'H :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; m: mem{'x; opt2l{decide{aeval4{'a}; v.
      ifthenelse{is_true{'v}; inl{('e1, 'sk)}; ifthenelse{is_false{'v}; inl{('e2, 'sk)}; inr{it}}}; y. inr{it}}}; Cfg4};
      <J['m]> >- store_ok{fst{snd{'x}}} }

interactive join_store_e 'H :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; m: mem{'x; join4{'e1; 'e2; 'b; 'sk}; Cfg4}; <J['m]> >- store_ok{fst{snd{'x}}} }

(* Inverting a list_ind whose nil case is inr (l1of, l2of): the list is a cons, and the cons case is inl. *)
interactive listind_e 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H>; h: 'A; t: list{'A} >- 'G['h; 't] in Cfg4 + unit } -->
   [main] sequent { <H>; q: list_ind{'l; inr{it}; h, t, r. 'G['h; 't]} = inl{'R} in Cfg4 + unit; h: 'A; t: list{'A};
      'G['h; 't] = inl{'R} in Cfg4 + unit >- 'C } -->
   sequent { <H>; q: list_ind{'l; inr{it}; h, t, r. 'G['h; 't]} = inl{'R} in Cfg4 + unit >- 'C }

interactive listnil_e 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'l in list{'A} } -->
   [wf] sequent { <H> >- 'X in Cfg4 + unit } -->
   [main] sequent { <H>; q: list_ind{'l; 'X; h, t, r. inr{it}} = inl{'R} in Cfg4 + unit; 'X = inl{'R} in Cfg4 + unit >- 'C } -->
   sequent { <H>; q: list_ind{'l; 'X; h, t, r. inr{it}} = inl{'R} in Cfg4 + unit >- 'C }

(* A lock operation leaves the store as it is; so does effstep4 at a lockop, and an O2 operation keeps store_ok. *)
interactive lockop_store_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H>; q: lockop{'o; 'vs; 's; 'k} = inl{'rs} in Cfg4 + unit; <J['q]> >- store_ok{fst{snd{'rs}}} }

interactive effstep4_store_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; q: effstep4{'o; 'vs; 'sk} = inl{'rs} in Cfg4 + unit; <J['q]> >- store_ok{fst{snd{'rs}}} }

interactive eff_store_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 1 in nat } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'x in Cfg4 } -->
   sequent { <H> >- store_ok{fst{'sk}} } -->
   sequent { <H>; m: mem{'x; opt2l{decide{argev4{'al}; vs. decide{effstep4{'o; 'vs; 'sk}; rs.
      inl{(subst{'e; fst{'rs}}, snd{'rs})}; y. inr{it}}; y. inr{it}}}; Cfg4}; <J['m]> >- store_ok{fst{snd{'x}}} }

interactive l4succ_store_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all sk: Store * Locks. all c1: Cfg4.
      (mem{'c1; l4succ{('t, 'sk)}; Cfg4} => store_ok{fst{'sk}} => store_ok{fst{snd{'c1}}}) }

(* One step keeps store_ok (the L4 form of L2's step_store_ok; lockops leave the store as it is). *)
interactive l4succ_store_ok 'c :
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   sequent { <H> >- mem{'c1; l4succ{'c}; Cfg4} } -->
   sequent { <H> >- store_ok{fst{snd{'c}}} } -->
   sequent { <H> >- store_ok{fst{snd{'c1}}} }

(* Adequacy (F6, "every interleaving"): from a configuration whose store is s (+) si (+) sf, si exactly the free
 * locks' regions under J and e safe at s for every index, every configuration n steps away is store_ok and, for every
 * index m, splits the same way with its term safe at m; hence none is a fault and every terminal meets Q. *)
interactive adeq4_aux 's 'si :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all m: nat. safe4{'m; 'e; 's; 'J; 'Q} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- all n: nat. all c: Cfg4. (mem{'c; l4reach{'n; ('e, ('s0, 'k))}; Cfg4} =>
      (store_ok{fst{snd{'c}}} & (all m: nat. exst s1: Store. exst si1: Store.
         (invs{'J; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4{'m; fst{'c}; 's1; 'J; 'Q})))) }

interactive adeq4 'P 's 'si :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- triple4{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- all c: Cfg4. (reach4{('e, ('s0, 'k)); 'c} =>
      ("not"{fault4{'c} = btrue in bool} &
       (all u: "assert"{is_terminal{fst{'c}}}. exst s1: Store. exst si1: Store.
          (invs{'J; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} &
           decide{retv4{fst{'c}}; w. holds{'Q 'w; 's1}; x. void})))) }

(* Substitute by the squiggle in hypothesis i (left side replaced by right) in clause j; the squiggle goal it raises is
   closed by hypothesis i. *)
let sqHypT i j = funT (fun p -> sqSubstT (Sequent.nth_hyp p i) j thenT tryT (nthHypT i))

(* mem_dest_mk at hypothesis i = mem{x; dest_bterm{t; l, r. nil; d, o, s. F}; T}: t and bind{d, o, s. F} read off the
   hypothesis (no term retyped). Leaves the wf goal (t in BTerm) and the main goal; the membership goal closes by i. *)
let bind3_op = (dest_term << Perv!bind{x, y, z. 'z} >>).term_op
let memDestMkT i = funT (fun p ->
   match (dest_term (Sequent.nth_hyp p i)).term_terms with
      [x; l; ty] ->
         (match (dest_term (dest_bterm l).bterm).term_terms with
             [t; _; f] -> mem_dest_mk (dest_bterm t).bterm (dest_bterm x).bterm (dest_bterm ty).bterm (mk_term bind3_op [f])
                             thenLT [idT; nthHypT i; idT]
           | _ -> raise (RefineError ("memDestMkT", StringError "not a dest_bterm")))
    | _ -> raise (RefineError ("memDestMkT", StringError "not a mem")))

(* Instantiate the forall at hypothesis j with the variable bound at hypothesis k (no name retyped: a quoted name is
   renamed away by the rule that binds it, trap 351). *)
let instVarT j k = funT (fun p -> Itt_logic.instHypT [mk_var_term (Sequent.nth_binding p k)] j)

(* Introduce an exists (dT 0) with the variable bound at hypothesis k as its witness. *)
let introVarT k = funT (fun p -> withT (mk_var_term (Sequent.nth_binding p k)) (dT 0))
