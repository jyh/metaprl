(*
 * O95 VIR L5, the MetaPRL arm: G5's triples over ⟶₅ (DECLARATIONS-L5 G5 + A7), STATED BEFORE ANY PROOF (LV7).
 *
 * triple5 is L2's triple (D6, virl2_triple) with reach5 / is_fault5 of virl5_step for reach / is_fault.  A region with
 * CONTENTS is L2's region with each cell's value named: regionv{p; n; f} = cells p .. p+n-1 holding f 0 .. f (n-1), plus
 * L2's rpiece (the size record).  Contents functions are int -> int, indexed by OFFSET in the region.
 * Each routine is called by a CLOSED expression (A7): its curried int arguments by e_app under e_let, then e_call1/e_call2
 * on the resulting lam1/lam2 value with the regions' capv{p} lent, continuation e_ret{x} (the result) or, for the
 * returned-capability triples, e_ret{y_k} (the k-th returned capability, which must be capv{p_k}).
 *)
extends Virl5_rules
extends Virl5_ret

open Basic_tactics

(* triple5 and triple5_wf: virl5_rules (moved byte-identical, row 579). *)

(* Regions with contents. *)
define unfold_cellsv : cellsv{'p; 'n; 'f} <--> ind{'n; emp; k, r. star{pto{'p +@ ('k -@ 1); 'f ('k -@ 1)}; 'r}}
define unfold_regionv : regionv{'p; 'n; 'f} <--> star{cellsv{'p; 'n; 'f}; rpiece{'p; 'n}}

(* f with offsets lo .. lo+n-1 replaced by g. *)
define unfold_updr : updr{'f; 'lo; 'n; k. 'g['k]} <-->
   lambda{k. ifthenelse{band{le_bool{'lo; 'k}; lt_bool{'k; 'lo +@ 'n}}; 'g['k]; 'f 'k}}

(* The forward self-copy after t element steps: step k writes offset j+k-1 from offset i+k-1 of the region AT THAT STEP. *)
define unfold_selfcp : selfcp{'f; 'i; 'j; 't} <-->
   ind{'t; 'f; k, r. lambda{q. ifthenelse{beq_int{'q; 'j +@ ('k -@ 1)}; 'r ('i +@ ('k -@ 1)); 'r 'q}}}

(* 2^s for s >= 0 and 1 below (by int ind, so total on int: A11; the arm's own, since itt_int_ext's div/rem are unproved), and bits with a NON-NEGATIVE remainder:
   b is bit s of x iff x = h * 2^(s+1) + b * 2^s + l with 0 <= l < 2^s (any x, so no content premise). *)
define unfold_pow2s : pow2s{'s} <--> ind{'s; i, j. 1; 1; k, r. 2 *@ 'r}
define unfold_isbit : isbit{'x; 's; 'b} <-->
   (('b = 0 in int or 'b = 1 in int) &
    exst h: int. exst l: int. ('x = ('h *@ pow2s{'s +@ 1}) +@ (('b *@ pow2s{'s}) +@ 'l) in int & 0 <= 'l & 'l < pow2s{'s}))
(* bit q of the region: bit (q mod 8) of cell q div 8, both read relationally. *)
define unfold_cellbit : cellbit{'f; 'q; 'b} <-->
   exst a: int. exst s: int. ('q = (8 *@ 'a) +@ 's in int & 0 <= 's & 's < 8 & isbit{'f 'a; 's; 'b})

(* THE REGION KIT (row 583): a store into a region cell, and the lookups, over cellsv / regionv / updr. *)
interactive cellsv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- cellsv{'p; 'n; 'f} in Assn }

interactive regionv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- regionv{'p; 'n; 'f} in Assn }

interactive updr_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'lo in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H>; k: int >- 'g['k] in int } -->
   sequent { <H> >- updr{'f; 'lo; 'n; k. 'g['k]} in int -> int }

(* A4 copies of virl4_rules' union_eta and ljoin_comm (L2-only statements; the L4 module is not imported). *)
interactive union_eta5 :
   [wf] sequent { <H> >- 'y in int + unit } -->
   sequent { <H> >- decide{'y; v. inl{'v}; x. inr{it}} = 'y in int + unit }

interactive ljoin_comm5 :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- ljoin{'l; 'l2; 'l1} }

(* cellsv, one equation per form (cells_zero / cells_succ's shape). *)
interactive_rw cellsv_zero {| reduce |} : cellsv{'p; 0; 'f} <--> emp
interactive_rw cellsv_succ : ('n in nat) --> cellsv{'p; 'n +@ 1; 'f} <--> star{pto{'p +@ (('n +@ 1) -@ 1); 'f (('n +@ 1) -@ 1)}; cellsv{'p; 'n; 'f}}

interactive ljoin_lset_r 'w :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} } -->
   sequent { <H> >- lget{'l2; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- ljoin{lset{'l; 'a; 'v}; 'l1; lset{'l2; 'a; 'v}} }

(* The comparison tests at known order, and updr at a point inside / below / above its window. *)
interactive ge_bool_t5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a >= 'b } -->
   sequent { <H> >- ge_bool{'a; 'b} = btrue in bool }

interactive lt_bool_t5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- lt_bool{'a; 'b} = btrue in bool }

interactive lt_bool_f5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a >= 'b } -->
   sequent { <H> >- lt_bool{'a; 'b} = bfalse in bool }

interactive ge_bool_f5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- ge_bool{'a; 'b} = bfalse in bool }

interactive updr_in :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'lo in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H>; x: int >- 'g['x] in int } -->
   sequent { <H> >- 'lo <= 'k } -->
   sequent { <H> >- 'k < 'lo +@ 'n } -->
   sequent { <H> >- updr{'f; 'lo; 'n; x. 'g['x]} 'k = 'g['k] in int }

interactive updr_lt :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'lo in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H>; x: int >- 'g['x] in int } -->
   sequent { <H> >- 'k < 'lo } -->
   sequent { <H> >- updr{'f; 'lo; 'n; x. 'g['x]} 'k = 'f 'k in int }

interactive updr_ge :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'lo in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H>; x: int >- 'g['x] in int } -->
   sequent { <H> >- 'lo <= 'k } -->
   sequent { <H> >- 'lo +@ 'n <= 'k } -->
   sequent { <H> >- updr{'f; 'lo; 'n; x. 'g['x]} 'k = 'f 'k in int }

interactive cellsv_ext_aux :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- all k: nat. all t: Store. ((all i: int. (0 <= 'i => 'i < 'k => 'f 'i = 'g 'i in int)) =>
      holds{cellsv{'p; 'k; 'f}; 't} => holds{cellsv{'p; 'k; 'g}; 't}) }

interactive cellsv_ext 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H>; k: int; 0 <= 'k; 'k < 'n >- 'f 'k = 'g 'k in int } -->
   sequent { <H> >- holds{cellsv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- holds{cellsv{'p; 'n; 'g}; 's} }

interactive cellsv_get_aux :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- all k: nat. all t: Store. all j: int.
      (0 <= 'j => 'j < 'k => holds{cellsv{'p; 'k; 'f}; 't} => lget{st_h{'t}; 'p +@ 'j} = inl{'f 'j} in int + unit) }

interactive cellsv_get 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{cellsv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'j} = inl{'f 'j} in int + unit }

interactive cellsv_lset_aux :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- all k: nat. all t: Store. (0 <= 'j => 'j < 'k => holds{cellsv{'p; 'k; 'f}; 't} =>
      holds{cellsv{'p; 'k; updr{'f; 'j; 1; x. 'v}}; (lset{st_h{'t}; 'p +@ 'j; 'v}, st_r{'t})}) }

interactive cellsv_lset :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{cellsv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- holds{cellsv{'p; 'n; updr{'f; 'j; 1; k. 'v}}; (lset{st_h{'s}; 'p +@ 'j; 'v}, st_r{'s})} }

interactive regionv_rget 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{regionv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit }

(* step5_store with the index and value as computed atoms. *)
interactive step5_store_at 'n 'j 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   [wf] sequent { <H> >- 'aw in BTerm{0} } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{'aw} = inl{venc{'v}} in BTerm{0} + unit } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- l5step{(e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'aj; args_cons{'aw; args_nil}}}; x. 'e['x]}, 's)} =
      inl{('e[capv{'p}], (lset{st_h{'s}; 'p +@ 'j; 'v}, st_r{'s}))} in (BTerm{0} * Store) + unit }

(* A store into cell j of a region, the index and the value computed atoms (argev reads them by aeval2). *)
interactive rtriple5_rstore 'j 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   [wf] sequent { <H> >- 'aw in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'aj; args_cons{'aw; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'RR in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{'aw} = inl{venc{'v}} in BTerm{0} + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- rtriple5{regionv{'p; 'n; updr{'f; 'j; 1; k. 'v}}; 'e[capv{'p}]; 'RR} } -->
   sequent { <H> >- rtriple5{regionv{'p; 'n; 'f};
      e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'aj; args_cons{'aw; args_nil}}}; x. 'e['x]}; 'RR} }

(* THE FILL LOOP (row 583): the loop body at index t with capability d, and its computation steps. *)
define unfold_fillb : fillb{'i; 'n; 'v; 't; 'd} <-->
   e_if{a_prim2{lt_op; 't; 'n};
      e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_cons{'v; args_nil}}}; d2.
         e_call1{ty_unit; l5_fill_loop{'i; 'n; 'v}; a_prim2{add_op; 't; lit1}; 'd2; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}};
      e_retl{a_unit; args_cons{'d; args_nil}}}

(* A closed term under k vacuous binders has binding depth k (normalizeBTermC leaves these for concrete syntax). *)
interactive depth0_5 :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- 0 = bdepth{'x} in int }

(* hd of the j-th tail is nth (the normalizer's variable projections, bind{k; l. hd{tl^j{l}}}, then reduce to var). *)
interactive_rw hdtl_1 : hd{tl{'l}} <--> nth{'l; 1}
interactive_rw hdtl_2 : hd{tl{tl{'l}}} <--> nth{'l; 2}
interactive_rw hdtl_3 : hd{tl{tl{tl{'l}}}} <--> nth{'l; 3}
interactive_rw hdtl_4 : hd{tl{tl{tl{tl{'l}}}}} <--> nth{'l; 4}
interactive_rw hdtl_5 : hd{tl{tl{tl{tl{tl{'l}}}}}} <--> nth{'l; 5}
interactive_rw hdtl_6 : hd{tl{tl{tl{tl{tl{tl{'l}}}}}}} <--> nth{'l; 6}
interactive_rw hdtl_7 : hd{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}} <--> nth{'l; 7}
interactive_rw hdtl_8 : hd{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}} <--> nth{'l; 8}
interactive_rw hdtl_9 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}} <--> nth{'l; 9}
interactive_rw hdtl_10 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}} <--> nth{'l; 10}
interactive_rw hdtl_11 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}} <--> nth{'l; 11}
interactive_rw hdtl_12 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}} <--> nth{'l; 12}

interactive bdepth_bindk :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'k = bdepth{bind{'k; l. 'x}} in int }

interactive fillb_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- fillb{'i; 'n; 'v; 't; 'd} in BTerm{0} }

interactive add1_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- a_prim2{add_op; venc{'t}; lit1} in BTerm{0} }

interactive frame1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'z in BTerm{0} } -->
   [wf] sequent { <H> >- 'av in BTerm{0} } -->
   [wf] sequent { <H> >- 'kv in BTerm{0} } -->
   sequent { <H> >- e_call1{'ty; 'z; 'av; 'kv; x, d1. e_retl{'x; args_cons{'d1; args_nil}}} in BTerm{0} }

interactive_rw venc_zero : venc{0} <--> num_z

interactive_rw aeval5_vencn : ('n in nat) --> aeval5{vencn{'n}} <--> inl{vencn{'n}}
interactive_rw aeval5_venc : ('i in int) --> aeval5{venc{'i}} <--> inl{venc{'i}}

interactive aeval2_add_venc :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- aeval2{a_prim2{add_op; venc{'i}; venc{'t}}} = inl{venc{'i +@ 't}} in BTerm{0} + unit }

interactive aeval5_add1 :
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- aeval5{a_prim2{add_op; venc{'t}; lit1}} = inl{venc{'t +@ 1}} in BTerm{0} + unit }

interactive step5_iflt_t :
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- 't < 'n } -->
   sequent { <H> >- l5step{(e_if{a_prim2{lt_op; venc{'t}; venc{'n}}; 'e1; 'e2}, 's)} = inl{('e1, 's)} in (BTerm{0} * Store) + unit }

interactive step5_iflt_f :
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- 't >= 'n } -->
   sequent { <H> >- l5step{(e_if{a_prim2{lt_op; venc{'t}; venc{'n}}; 'e1; 'e2}, 's)} = inl{('e2, 's)} in (BTerm{0} * Store) + unit }

interactive step5_fill_enter :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; l5_fill_loop{venc{'i}; venc{'n}; venc{'v}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}, 's)} =
      inl{(e_call1{ty_unit; fillb{venc{'i}; venc{'n}; venc{'v}; venc{'t +@ 1}; capv{'p}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

(* fill(p; i, n, v): p[i+t] = v for t < n, others unchanged. *)
(* Loop-invariant plumbing: precondition strengthening for return triples, regionv extensionality, and one more cell. *)
interactive rtriple5_conseq 'P2 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'P2 in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H>; s: Store; holds{'P; 's} >- holds{'P2; 's} } -->
   sequent { <H> >- rtriple5{'P2; 'e; 'R} } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} }

interactive regionv_ext 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- all k: int. (0 <= 'k => 'k < 'n => 'f 'k = 'g 'k in int) } -->
   sequent { <H> >- holds{regionv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- holds{regionv{'p; 'n; 'g}; 's} }

interactive updr_snoc :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- 0 <= 't } -->
   sequent { <H> >- all k: int. (updr{updr{'f; 'i; 't; x. 'v}; 'i +@ 't; 1; x. 'v} 'k = updr{'f; 'i; 't +@ 1; x. 'v} 'k in int) }

(* The fill loop's return predicate: the whole window written, and the returned pair is (unit, the capability). *)
define unfold_rfill : rfill{'p; 'R; 'f; 'i; 'n; 'w} <-->
   lambda{pr. lambda{s. (holds{regionv{'p; 'R; updr{'f; 'i; 'n; k. 'w}}; 's} & ('pr = (a_unit, capv{'p}) in BTerm * BTerm))}}

interactive rfill_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- rfill{'p; 'R; 'f; 'i; 'n; 'w} in (BTerm * BTerm) -> Assn }

interactive rfill_stable :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0}; s: Store; holds{rfill{'p; 'R; 'f; 'i; 'n; 'w} ('v, 'k); 's} >- rv5{'v; 'k} = inl{('v, 'k)} in (BTerm{0} * BTerm{0}) + unit }

interactive fill_loop0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- l5_fill_loop{'i; 'n; 'v} in BTerm{0} }

interactive fillthen0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_cons{'v; args_nil}}}; d2.
         e_call1{ty_unit; l5_fill_loop{'i; 'n; 'v}; a_prim2{add_op; 't; lit1}; 'd2; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}} in BTerm{0} }

(* THE LOOP INVARIANT, by induction on u = n - t: at index t the window [i, i+t) is written, and the loop returns rfill. *)
interactive fill_inv :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- all u: nat. all t: int. (0 <= 't => 't +@ 'u = 'n in int =>
      rtriple5{regionv{'p; 'R; updr{'f; 'i; 't; k. 'w}}; fillb{venc{'i}; venc{'n}; venc{'w}; venc{'t}; capv{'p}}; rfill{'p; 'R; 'f; 'i; 'n; 'w}}) }

(* A bare e_ret: terminal, so it reaches only itself. *)
interactive iter5_terminal :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- is_terminal{'e} = btrue in bool } -->
   sequent { <H> >- l5iter{'n; ('e, 's)} = inl{('e, 's)} in (BTerm{0} * Store) + unit }

interactive reach5_terminal :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{'e} = btrue in bool } -->
   sequent { <H> >- reach5{('e, 's); 'c} } -->
   sequent { <H> >- 'c = ('e, 's) in BTerm{0} * Store }

interactive triple5_ret5 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H>; s: Store; holds{'P; 's} >- decide{retv{e_ret{'a}}; w. holds{'Q 'w; 's}; x. void} } -->
   sequent { <H> >- triple5{'P; e_ret{'a}; 'Q} }

(* fill's program prefix: l5_fill applied to i, then to n, then entered with (v, capv p). *)
define unfold_fill_b0 : fill_b0{'i; 'n; 'v; 'd} <--> e_call1{ty_unit; l5_fill_loop{'i; 'n; 'v}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}
define unfold_fill_v : fill_v{'i; 'n} <--> e_lam1{ty_int; ty_unit; v, d. fill_b0{'i; 'n; 'v; 'd}}
define unfold_fill_n : fill_n{'i} <--> a_lam{ty_int; n. e_ret{fill_v{'i; 'n}}}

interactive_rw l5_fill_eq : l5_fill <--> a_lam{ty_int; i. e_ret{fill_n{'i}}}

interactive retv_ret5 :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- retv{e_ret{'a}} = aeval2{'a} in BTerm{0} + unit }

interactive updr_zero :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- all k: int. ('f 'k = updr{'f; 'i; 0; x. 'w} 'k in int) }

interactive step5_fill_enter0 :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}, 's)} =
      inl{(e_call1{ty_unit; fillb{venc{'i}; venc{'n}; venc{'v}; venc{0}; capv{'p}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

interactive fstep1_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep2_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep3_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep4_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep5_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} = inl{(e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive fe0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive fe1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive fe2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive fe3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive fe4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive fe5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive fill_pre_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}; 'Q} }

interactive fstep1_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep2_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep3_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep4_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive fstep5_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} = inl{(e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive fe0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive fe1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{fill_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive fe2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{fill_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive fe3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{fill_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive fe4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; fill_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive fe5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive fill_pre_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_unit; fill_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}; 'Q} }

interactive l5_fill_triple :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}};
      lambda{rv. regionv{'p; 'R; updr{'f; 'i; 'n; k. 'v}}}} }

(* fill returns p's capability. *)
interactive l5_fill_cap :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_fill; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'n}}; f2. e_call1{ty_unit; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}};
      lambda{rv. star{regionv{'p; 'R; updr{'f; 'i; 'n; k. 'v}}; pure{'rv = capv{'p} in BTerm}}}} }

(* THE SCAN LOOP (row 584): beq_int as int facts, a load at a computed index, the eq-if steps, the loop body and its invariant. *)
interactive beq_t5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- beq_int{'a; 'b} = btrue in bool } -->
   sequent { <H> >- 'a = 'b in int }

interactive beq_f5 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- beq_int{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- "not"{'a = 'b in int} }

(* step5_load with the index a computed atom (argev reads it by aeval2). *)
interactive step5_load_at 'n 'j 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'j} = inl{'v} in int + unit } -->
   sequent { <H> >- l5step{(e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'aj; args_nil}}; x. 'e['x]}, 's)} = inl{('e[venc{'v}], 's)} in (BTerm{0} * Store) + unit }

(* A load from cell j of a region, the index a computed atom: the store is unchanged and the body sees f j. *)
interactive rtriple5_rload 'j :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'aj; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'RR in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- rtriple5{regionv{'p; 'n; 'f}; 'e[venc{'f 'j}]; 'RR} } -->
   sequent { <H> >- rtriple5{regionv{'p; 'n; 'f}; e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'aj; args_nil}}; x. 'e['x]}; 'RR} }

interactive step5_ifeq_t :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- beq_int{'a; 'b} = btrue in bool } -->
   sequent { <H> >- l5step{(e_if{a_prim2{eq_op; venc{'a}; venc{'b}}; 'e1; 'e2}, 's)} = inl{('e1, 's)} in (BTerm{0} * Store) + unit }

interactive step5_ifeq_f :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- beq_int{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- l5step{(e_if{a_prim2{eq_op; venc{'a}; venc{'b}}; 'e1; 'e2}, 's)} = inl{('e2, 's)} in (BTerm{0} * Store) + unit }

define unfold_scanb : scanb{'i; 'n; 'v; 't; 'd} <-->
   e_if{a_prim2{lt_op; 't; 'n};
      e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; w. e_if{a_prim2{eq_op; 'w; 'v}; e_retl{'t; args_cons{'d; args_nil}}; e_call1{ty_int; l5_scan_loop{'i; 'n; 'v}; a_prim2{add_op; 't; lit1}; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}};
      e_retl{'t; args_cons{'d; args_nil}}}

interactive scanb_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- scanb{'i; 'n; 'v; 't; 'd} in BTerm{0} }

interactive scanif0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- e_if{a_prim2{eq_op; 'w; 'v}; e_retl{'t; args_cons{'d; args_nil}}; e_call1{ty_int; l5_scan_loop{'i; 'n; 'v}; a_prim2{add_op; 't; lit1}; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}} in BTerm{0} }

interactive scan_loop0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- l5_scan_loop{'i; 'n; 'v} in BTerm{0} }

interactive scanthen0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; w. e_if{a_prim2{eq_op; 'w; 'v}; e_retl{'t; args_cons{'d; args_nil}}; e_call1{ty_int; l5_scan_loop{'i; 'n; 'v}; a_prim2{add_op; 't; lit1}; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}} in BTerm{0} }

interactive step5_scan_enter :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; l5_scan_loop{venc{'i}; venc{'n}; venc{'v}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}, 's)} =
      inl{(e_call1{ty_int; scanb{venc{'i}; venc{'n}; venc{'v}; venc{'t +@ 1}; capv{'p}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

(* The scan loop's return predicate: the region unchanged, and the returned pair is (venc r, the capability) with r scan's answer. *)
define unfold_rscan : rscan{'p; 'R; 'f; 'i; 'n; 'w} <-->
   lambda{pr. lambda{s. (holds{regionv{'p; 'R; 'f}; 's} & exst r: int. ('pr = (venc{'r}, capv{'p}) in BTerm * BTerm & (0 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r => "not"{('f ('i +@ 't)) = 'w in int})) & ('r < 'n => ('f ('i +@ 'r)) = 'w in int))))}}

interactive rscan_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- rscan{'p; 'R; 'f; 'i; 'n; 'w} in (BTerm * BTerm) -> Assn }

interactive rscan_stable :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0}; s: Store; holds{rscan{'p; 'R; 'f; 'i; 'n; 'w} ('v, 'k); 's} >- rv5{'v; 'k} = inl{('v, 'k)} in (BTerm{0} * BTerm{0}) + unit }

(* THE LOOP INVARIANT, by induction on u = n - t: no match below t, and the loop returns rscan. *)
interactive scan_inv :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- all u: nat. all t: int. (0 <= 't => 't +@ 'u = 'n in int => (all k: int. (0 <= 'k => 'k < 't => "not"{('f ('i +@ 'k)) = 'w in int})) =>
      rtriple5{regionv{'p; 'R; 'f}; scanb{venc{'i}; venc{'n}; venc{'w}; venc{'t}; capv{'p}}; rscan{'p; 'R; 'f; 'i; 'n; 'w}}) }

(* scan's program prefix: l5_scan applied to i, then to n, then entered with (v, capv p). *)
define unfold_scan_b0 : scan_b0{'i; 'n; 'v; 'd} <--> e_call1{ty_int; l5_scan_loop{'i; 'n; 'v}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}
define unfold_scan_v : scan_v{'i; 'n} <--> e_lam1{ty_int; ty_int; v, d. scan_b0{'i; 'n; 'v; 'd}}
define unfold_scan_n : scan_n{'i} <--> a_lam{ty_int; n. e_ret{scan_v{'i; 'n}}}

interactive_rw l5_scan_eq : l5_scan <--> a_lam{ty_int; i. e_ret{scan_n{'i}}}

interactive step5_scan_enter0 :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}, 's)} =
      inl{(e_call1{ty_int; scanb{venc{'i}; venc{'n}; venc{'v}; venc{0}; capv{'p}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

interactive sstep1_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep2_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep3_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep4_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep5_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} = inl{(e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive se0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive se1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive se2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive se3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive se4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive se5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive scan_pre_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'x}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}}; 'Q} }

interactive sstep1_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep2_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep3_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep4_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive sstep5_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} = inl{(e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive se0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive se1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_ret{scan_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive se2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{scan_n{venc{'i}}; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive se3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{scan_v{venc{'i}; venc{'n}}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive se4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; scan_v{venc{'i}; venc{'n}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive se5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive scan_pre_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_int; scan_b0{venc{'i}; venc{'n}; venc{'v}; capv{'p}}; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}}; 'Q} }


(* scan(p; i, n, v): 0 <= r <= n, p[i+t] <> v for t < r, r < n => p[i+r] = v; region unchanged. *)
interactive l5_scan_triple :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'x}}}};
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{exst r: int. ('rv = venc{'r} in BTerm & 0 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r => "not"{('f ('i +@ 't)) = 'v in int})) & ('r < 'n => ('f ('i +@ 'r)) = 'v in int))}}}} }

(* scan returns p's capability. *)
interactive l5_scan_cap :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}; e_app{l5_scan; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{'f1; venc{'n}}; f2. e_call1{ty_int; 'f2; venc{'v}; capv{'p}; x, y1. e_ret{'y1}}}};
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{'rv = capv{'p} in BTerm}}}} }

(* THE CALL2 FRAME LAYER (row 586 part 1): virl5_frame's call1 frame, at a call2 frame (lam2/fix2 enter, retl of two capabilities). *)
define unfold_islf2 : islf2{'e} <--> dest_bterm{'e; l, r. bfalse; d, op, st. bor{is_same_op{'op; lam2_op}; is_same_op{'op; fix2_op}}}

interactive_rw step5_call2_cong :
   ('e1 in BTerm) --> (isretl5{'e1} = bfalse in bool) --> (islf2{'e1} = bfalse in bool) -->
   l5step{(e_call2{'ty; 'e1; 'a; 'k; 'k2; x, y1, y2. 'e2['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{('e1, 's)}; c1. inl{(e_call2{'ty; fst{'c1}; 'a; 'k; 'k2; x, y1, y2. 'e2['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

define unfold_stop52 : stop52{'e} <--> bor{is_terminal{'e}; bor{isretl5{'e}; islf2{'e}}}

interactive islf2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- islf2{'e} in bool }

interactive stop52_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop52{'e} in bool }

interactive stop52_term :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop52{'e} = bfalse in bool } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool }

interactive stop52_retl :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop52{'e} = bfalse in bool } -->
   sequent { <H> >- isretl5{'e} = bfalse in bool }

interactive stop52_lf2 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop52{'e} = bfalse in bool } -->
   sequent { <H> >- islf2{'e} = bfalse in bool }

interactive call52_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]} in BTerm{0} } -->
   sequent { <H> >- l5iter{'n; (e_call2{'ty; 'e1; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, 's)} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >-
      (exst c1: BTerm{0} * Store. (l5iter{'n; ('e1, 's)} = inl{'c1} in (BTerm{0} * Store) + unit &
         'c = (e_call2{'ty; fst{'c1}; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, snd{'c1}) in BTerm{0} * Store)) or
      (exst c1: BTerm{0} * Store. exst c2: BTerm{0} * Store. (reach5{('e1, 's); 'c1} & stop52{fst{'c1}} = btrue in bool &
         l5step{(e_call2{'ty; fst{'c1}; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit & reach5{'c2; 'c})) }

define unfold_retlk2 : retlk2{'e; w, k1, k2. 'G['w; 'k1; 'k2]} <-->
   dest_bterm{'e; l, r. inr{it}; d, op, st.
      decide{aeval5{hd{'st}}; w. decide{argev{hd{tl{'st}}}; vs. l2of{'vs; c1, c2. decide{capval{'c1}; k1. decide{capval{'c2}; k2. 'G['w; 'k1; 'k2]; x. inr{it}}; x. inr{it}}}; x. inr{it}}; x. inr{it}}}
define unfold_retlv52 : retlv52{'e} <--> retlk2{'e; w, k1, k2. inl{('w, ('k1, 'k2))}}

interactive_rw step5_call2_ret :
   ('e1 in BTerm) --> (isretl5{'e1} = btrue in bool) -->
   l5step{(e_call2{'ty; 'e1; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, 's)} <-->
   retlk2{'e1; w, k1, k2. inl{(subst{subst{subst{bind{x. bind{y1. bind{y2. 'e2['x; 'y1; 'y2]}}}; 'w}; 'k1}; 'k2}, 's)}}

(* RETURN TRIPLES AT TWO CAPABILITIES (row 586 part 2): virl5_ret's kit, for a callee of a call2 frame. *)
define unfold_rv52 : rv52{'w; 'k1; 'k2} <-->
   decide{aeval5{'w}; v. decide{aeval2{'k1}; kv. decide{capval{'kv}; j1. decide{aeval2{'k2}; kv2. decide{capval{'kv2}; j2. inl{('v, ('j1, 'j2))}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive rv52_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{0} } -->
   sequent { <H> >- rv52{'w; 'k1; 'k2} in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit }

interactive retl2_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{0} } -->
   sequent { <H> >- e_retl{'w; args_cons{'k1; args_cons{'k2; args_nil}}} in BTerm{0} }

(* A return run from c0: no fault before a stop; every stop is a returned e_retl{w; [k]} whose read satisfies R in a
 * frame of sf. *)
define unfold_rtrun52 : rtrun52{'c0; 'sf; 'R} <-->
   ((all c: BTerm{0} * Store. (reach5{'c0; 'c} => stop52{fst{'c}} = bfalse in bool => "not"{is_fault5{'c} = btrue in bool})) &
    (all c: BTerm{0} * Store. (reach5{'c0; 'c} => stop52{fst{'c}} = btrue in bool =>
       exst w: BTerm{0}. exst k1: BTerm{0}. exst k2: BTerm{0}. (fst{'c} = e_retl{'w; args_cons{'k1; args_cons{'k2; args_nil}}} in BTerm{0} &
          exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{rv52{'w; 'k1; 'k2}; p. holds{'R 'p; 's1}; x. void})))))

define unfold_rtriple52 : rtriple52{'P; 'e; 'R} <-->
   (all sf: Store. all s: Store. all s0: Store.
      (holds{'P; 's} => st_union{'s0; 's; 'sf} => store_ok{'s0} => rtrun52{('e, 's0); 'sf; 'R}))

interactive rtrun52_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- rtrun52{'c0; 'sf; 'R} Type }

interactive rtriple52_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- rtriple52{'P; 'e; 'R} Type }

interactive rtriple52_elim 'P 's :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- rtriple52{'P; 'e; 'R} } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- rtrun52{('e, 's0); 'sf; 'R} }

interactive rtriple52_intro :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >- rtrun52{('e, 's0); 'sf; 'R} } -->
   sequent { <H> >- rtriple52{'P; 'e; 'R} }

interactive sum3_sq :
   [wf] sequent { <H> >- 'x in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit } -->
   sequent { <H> >- 'x = 'y in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* A call2 frame at a returned e_retl{w; [k]} steps to its continuation at the read (v, k1) = rv5{w; k}. *)
interactive call2_rv_step :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H>; v1: BTerm{0}; k3: BTerm{0}; k4: BTerm{0} >- 'e2['v1; 'k3; 'k4] in BTerm{0} } -->
   sequent { <H> >- l5step{(e_call2{'ty; e_retl{'w; args_cons{'k1; args_cons{'k2; args_nil}}}; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, 's)} =
      decide{rv52{'w; 'k1; 'k2}; p. inl{(subst{subst{subst{bind{x. bind{y1. bind{y2. 'e2['x; 'y1; 'y2]}}}; fst{'p}}; fst{snd{'p}}}; snd{snd{'p}}}, 's)}; x. inr{it}}
      in (BTerm{0} * Store) + unit }

(* A call2 frame is never a stop of an enclosing call2 frame. *)
interactive_rw stop52_call2 :
   stop52{e_call2{'ty; 'e1; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}} <--> bfalse

(* A returned e_retl is a stop, and alone it does not step. *)
interactive_rw stop52_retl_t :
   stop52{e_retl{'w; 'ds}} <--> btrue

(* THE CALL2 FRAME RULE (virl5_rules' let5_nofault1 / let5_phase2 / triple5_let at a call2 frame). *)
interactive call52_nofault1 'R 'e1 's0 'sf :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0} >- 'e2['v; 'k1; 'k2] in BTerm{0} } -->
   sequent { <H> >- rtrun52{('e1, 's0); 'sf; 'R} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- "not"{is_fault5{(e_call2{'ty; fst{'c1}; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, snd{'c1})} = btrue in bool} }

interactive call52_phase2 'R 'e1 's0 'c1 'ty 'av 'kv 'kv2 bind{x, y1, y2. 'e2['x; 'y1; 'y2]} :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0} >- 'e2['v; 'k1; 'k2] in BTerm{0} } -->
   sequent { <H> >- rtrun52{('e1, 's0); 'sf; 'R} } -->
   sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0} >- triple5{'R ('v, ('k1, 'k2)); 'e2['v; 'k1; 'k2]; 'Q} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- stop52{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_call2{'ty; fst{'c1}; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- trun5{'c2; 'sf; 'Q} }

interactive triple5_call2 'R :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0} >- 'e2['v; 'k1; 'k2] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- rtriple52{'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0} >- triple5{'R ('v, ('k1, 'k2)); 'e2['v; 'k1; 'k2]; 'Q} } -->
   sequent { <H> >- triple5{'P; e_call2{'ty; 'e1; 'av; 'kv; 'kv2; x, y1, y2. 'e2['x; 'y1; 'y2]}; 'Q} }

(* After its body stops, a tail-return frame steps once to a returned e_retl of the read, which is stuck: so every
 * configuration reached after the step is that e_retl, with R at the read. *)
interactive tail_ret2 'e1 's0 'c2 'ty 'av 'kv 'kv2 :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, d1, d2. e_retl{'x; args_cons{'d1; args_cons{'d2; args_nil}}}} in BTerm{0} } -->
   sequent { <H> >- rtrun52{('e1, 's0); 'sf; 'R} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- stop52{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_call2{'ty; fst{'c1}; 'av; 'kv; 'kv2; x, d1, d2. e_retl{'x; args_cons{'d1; args_cons{'d2; args_nil}}}}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach5{'c2; 'd} } -->
   sequent { <H> >- exst v1: BTerm{0}. exst k1: BTerm{0}. exst k2: BTerm{0}. exst s1: Store.
      ('d = (e_retl{'v1; args_cons{'k1; args_cons{'k2; args_nil}}}, snd{'c1}) in BTerm{0} * Store & st_union{snd{'c1}; 's1; 'sf} & holds{'R ('v1, ('k1, 'k2)); 's1}) }

(* TAIL TRANSPARENCY (row 581): a tail-return frame returns what its body returns, read once more, so a return
 * triple survives the frame when R holds only of READ-STABLE pairs (rv5 of the pair is the pair: a value and a capv).
 * Every return in the library is of this kind; the premise is paid where R is concrete. *)
interactive rtriple52_tail :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call2{'ty; 'z; 'av; 'kv; 'kv2; x, d1, d2. e_retl{'x; args_cons{'d1; args_cons{'d2; args_nil}}}} in BTerm{0} } -->
   sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0}; s: Store; holds{'R ('v, ('k1, 'k2)); 's} >- rv52{'v; 'k1; 'k2} = inl{('v, ('k1, 'k2))} in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit } -->
   sequent { <H> >- rtriple52{'P; 'e1; 'R} } -->
   sequent { <H> >- rtriple52{'P; e_call2{'ty; 'e1; 'av; 'kv; 'kv2; x, d1, d2. e_retl{'x; args_cons{'d1; args_cons{'d2; args_nil}}}}; 'R} }

(* THE RETURN-TRIPLE STEP KIT (row 582): one step of a callee-position term, and a bare returned e_retl. *)
interactive_rw stop52_if :
   stop52{e_if{'a; 'e1; 'e2}} <--> bfalse

interactive_rw stop52_eff :
   ('o in Operator) --> stop52{e_eff{'ty; 'o; 'al; x. 'e['x]}} <--> bfalse

interactive rtriple52_gstep :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- stop52{'e} = bfalse in bool } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >-
      exst c1: BTerm{0} * Store. (l5step{('e, 's0)} = inl{'c1} in (BTerm{0} * Store) + unit & rtrun52{'c1; 'sf; 'R}) } -->
   sequent { <H> >- rtriple52{'P; 'e; 'R} }

interactive rtriple52_step 'e1 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- stop52{'e} = bfalse in bool } -->
   sequent { <H>; s: Store >- l5step{('e, 's)} = inl{('e1, 's)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- rtriple52{'P; 'e1; 'R} } -->
   sequent { <H> >- rtriple52{'P; 'e; 'R} }

(* A bare returned e_retl{w; [k]} is stuck: its one stop is itself, so its triple is R at the read in the pre's store. *)
interactive rtriple52_ret :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H>; s: Store; holds{'P; 's} >- decide{rv52{'w; 'k1; 'k2}; p. holds{'R 'p; 's}; x. void} } -->
   sequent { <H> >- rtriple52{'P; e_retl{'w; args_cons{'k1; args_cons{'k2; args_nil}}}; 'R} }


(* triple5_store over return triples (its proof is triple5_store's, through rtriple52_gstep). *)
interactive rtriple52_store 'n 'w :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'RR in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- rtriple52{star{pto{'p +@ 'i; 'v}; star{rpiece{'p; 'n}; 'R}}; 'e[capv{'p}]; 'RR} } -->
   sequent { <H> >- rtriple52{star{pto{'p +@ 'i; 'w}; star{rpiece{'p; 'n}; 'R}};
      e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]}; 'RR} }

(* THE FRAMED LOADS (row 587 part 1): a region's cells and size read through a star, and a load at two capabilities whose
   region facts are premises, so one rule serves a region on either side of a star. *)
interactive regionv_hget 'n :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{regionv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'j} = inl{'f 'j} in int + unit }

interactive star_rget_l 'f 'F :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- holds{star{regionv{'p; 'n; 'f}; 'F}; 's} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit }

interactive star_rget_r 'f 'F :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; 'f}}; 's} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit }

interactive star_hget_l 'n 'F :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{star{regionv{'p; 'n; 'f}; 'F}; 's} } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'j} = inl{'f 'j} in int + unit }

interactive star_hget_r 'n 'F :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; 'f}}; 's} } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'j} = inl{'f 'j} in int + unit }

interactive rtriple52_rload 'n 'j 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'aj; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'RR in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- all s: Store. (holds{'P; 's} => lget{st_r{'s}; 'p} = inl{'n} in int + unit) } -->
   sequent { <H> >- all s: Store. (holds{'P; 's} => lget{st_h{'s}; 'p +@ 'j} = inl{'v} in int + unit) } -->
   sequent { <H> >- rtriple52{'P; 'e[venc{'v}]; 'RR} } -->
   sequent { <H> >- rtriple52{'P; e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'aj; args_nil}}; x. 'e['x]}; 'RR} }

(* COMPARE'S PREFIX AND LOOP BODY (row 587 part 2): fill's prefix at a call2 frame, and the loop body with its two loads.
   hdtl_13..16 extend region's hdtl_1..12 (compare's body sits under 14 binders); hns_k put the normalizer's
   hd(tl^k(nth_prefix)) in the form Itt_hoas_normalize's hd_nth_suffix_nth_prefix reads. *)
interactive_rw hdtl_13 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}}} <--> nth{'l; 13}
interactive_rw hdtl_14 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}}}} <--> nth{'l; 14}
interactive_rw hdtl_15 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}}}}} <--> nth{'l; 15}
interactive_rw hdtl_16 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}}}}}} <--> nth{'l; 16}
interactive_rw hns_0 : hd{nth_prefix{'x; 'p}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 0}}
interactive_rw hns_1 : hd{tl{nth_prefix{'x; 'p}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 1}}
interactive_rw hns_2 : hd{tl{tl{nth_prefix{'x; 'p}}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 2}}
interactive_rw hns_3 : hd{tl{tl{tl{nth_prefix{'x; 'p}}}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 3}}
interactive_rw hns_4 : hd{tl{tl{tl{tl{nth_prefix{'x; 'p}}}}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 4}}
interactive_rw hns_5 : hd{tl{tl{tl{tl{tl{nth_prefix{'x; 'p}}}}}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 5}}
interactive_rw hns_6 : hd{tl{tl{tl{tl{tl{tl{nth_prefix{'x; 'p}}}}}}}} <--> hd{nth_suffix{nth_prefix{'x; 'p}; 6}}

define unfold_cmp_b0 : cmp_b0{'i; 'j; 'n; 'd1; 'd2} <--> e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; lit0; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}
define unfold_cmp_v : cmp_v{'i; 'j} <--> e_lam2{ty_int; ty_int; n, d1, d2. cmp_b0{'i; 'j; 'n; 'd1; 'd2}}
define unfold_cmp_j : cmp_j{'i} <--> a_lam{ty_int; j. e_ret{cmp_v{'i; 'j}}}

interactive_rw l5_compare_eq : l5_compare <--> a_lam{ty_int; i. e_ret{cmp_j{'i}}}

define unfold_cmpb : cmpb{'i; 'j; 'n; 't; 'd1; 'd2} <--> e_if{a_prim2{lt_op; 't; 'n}; e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x1. e_eff{ty_int; load_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_nil}}; x2. e_if{a_prim2{eq_op; 'x1; 'x2}; e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}; e_retl{a_prim2{add_op; 't; lit1}; args_cons{'d1; args_cons{'d2; args_nil}}}}}}; e_retl{lit0; args_cons{'d1; args_cons{'d2; args_nil}}}}

interactive cmpb_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   sequent { <H> >- cmpb{'i; 'j; 'n; 't; 'd1; 'd2} in BTerm{0} }

interactive cmp_loop0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- l5_compare_loop{'i; 'j; 'n} in BTerm{0} }

interactive cmpthen0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x1. e_eff{ty_int; load_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_nil}}; x2. e_if{a_prim2{eq_op; 'x1; 'x2}; e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}; e_retl{a_prim2{add_op; 't; lit1}; args_cons{'d1; args_cons{'d2; args_nil}}}}}} in BTerm{0} }

interactive cmpthen1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; load_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_nil}}; x2. e_if{a_prim2{eq_op; 'x1; 'x2}; e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}; e_retl{a_prim2{add_op; 't; lit1}; args_cons{'d1; args_cons{'d2; args_nil}}}}} in BTerm{0} }

interactive cmpif0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x2 in BTerm{0} } -->
   sequent { <H> >- e_if{a_prim2{eq_op; 'x1; 'x2}; e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}; e_retl{a_prim2{add_op; 't; lit1}; args_cons{'d1; args_cons{'d2; args_nil}}}} in BTerm{0} }

interactive step5_cmp_enter0 :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}, 's)} = inl{(e_call2{ty_int; cmpb{venc{'i}; venc{'j}; venc{'n}; venc{0}; capv{'a}; capv{'b}}; lit0; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive step5_cmp_enter :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- l5step{(e_call2{ty_int; l5_compare_loop{venc{'i}; venc{'j}; venc{'n}}; a_prim2{add_op; venc{'t}; lit1}; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} =
      inl{(e_call2{ty_int; cmpb{venc{'i}; venc{'j}; venc{'n}; venc{'t +@ 1}; capv{'a}; capv{'b}}; a_prim2{add_op; venc{'t}; lit1}; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep1_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep2_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep3_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep4_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} = inl{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep5_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} = inl{(e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive ke0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}} in BTerm{0} }

interactive ke1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}} in BTerm{0} }

interactive ke2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}} in BTerm{0} }

interactive ke3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}} in BTerm{0} }

interactive ke4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}} in BTerm{0} }

interactive ke5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}} in BTerm{0} }

interactive cmp_pre_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}; 'Q} }

interactive kstep1_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep2_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep3_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep4_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} = inl{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep5_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} = inl{(e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive ke0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}} in BTerm{0} }

interactive ke1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}} in BTerm{0} }

interactive ke2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}} in BTerm{0} }

interactive ke3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}} in BTerm{0} }

interactive ke4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}} in BTerm{0} }

interactive ke5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}} in BTerm{0} }

interactive cmp_pre_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}; 'Q} }

interactive kstep1_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep2_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep3_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep4_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} = inl{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} in (BTerm{0} * Store) + unit }

interactive kstep5_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} = inl{(e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} in (BTerm{0} * Store) + unit }

interactive ke0_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}} in BTerm{0} }

interactive ke1_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_ret{cmp_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}} in BTerm{0} }

interactive ke2_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{cmp_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}} in BTerm{0} }

interactive ke3_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_ret{cmp_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}} in BTerm{0} }

interactive ke4_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}} in BTerm{0} }

interactive ke5_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}} in BTerm{0} }

interactive cmp_pre_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_int; cmp_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}; 'Q} }

(* COMPARE'S RETURN PREDICATE AND LOOP INVARIANT (row 587 part 3): both regions unchanged, and the returned triple is
   (venc r, (capv a, capv b)) with r compare's answer; the invariant by induction on u = n - t, no mismatch below t. *)
define unfold_rcmp : rcmp{'a; 'Ra; 'fa; 'b; 'Rb; 'fb; 'i; 'j; 'n} <-->
   lambda{pr. lambda{s. (holds{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; 's} & exst r: int. ('pr = (venc{'r}, (capv{'a}, capv{'b})) in BTerm * (BTerm * BTerm) & (('r = 0 in int & (all t: int. (0 <= 't => 't < 'n => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int))) or (1 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r -@ 1 => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int)) & "not"{('fa ('i +@ ('r -@ 1))) = ('fb ('j +@ ('r -@ 1))) in int}))))}}

interactive rcmp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'Ra in nat } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Rb in nat } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- rcmp{'a; 'Ra; 'fa; 'b; 'Rb; 'fb; 'i; 'j; 'n} in (BTerm * (BTerm * BTerm)) -> Assn }

interactive rcmp_stable :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'Ra in nat } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Rb in nat } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0}; s: Store; holds{rcmp{'a; 'Ra; 'fa; 'b; 'Rb; 'fb; 'i; 'j; 'n} ('v, ('k1, 'k2)); 's} >- rv52{'v; 'k1; 'k2} = inl{('v, ('k1, 'k2))} in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit }

interactive cmp_inv :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'Ra in nat } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Rb in nat } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 'i +@ 'n <= 'Ra } -->
   sequent { <H> >- 'j +@ 'n <= 'Rb } -->
   sequent { <H> >- all u: nat. all t: int. (0 <= 't => 't +@ 'u = 'n in int => (all k: int. (0 <= 'k => 'k < 't => ('fa ('i +@ 'k)) = ('fb ('j +@ 'k)) in int)) => rtriple52{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; cmpb{venc{'i}; venc{'j}; venc{'n}; venc{'t}; capv{'a}; capv{'b}}; rcmp{'a; 'Ra; 'fa; 'b; 'Rb; 'fb; 'i; 'j; 'n}}) }

(* compare(a, b; i, j, n): 0 iff a[i+t] = b[j+t] for all t < n, else 1 + the least mismatch; both unchanged. *)
interactive l5_compare_triple :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Ra in int } -->
   [wf] sequent { <H> >- 'Rb in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'Ra } -->
   sequent { <H> >- 'j +@ 'n <= 'Rb } -->
   sequent { <H> >- triple5{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}};
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{exst r: int. ('rv = venc{'r} in BTerm & (('r = 0 in int & (all t: int. (0 <= 't => 't < 'n => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int))) or (1 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r -@ 1 => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int)) & "not"{('fa ('i +@ ('r -@ 1))) = ('fb ('j +@ ('r -@ 1))) in int})))}}}} }

(* compare returns a's capability first. *)
interactive l5_compare_cap1 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Ra in int } -->
   [wf] sequent { <H> >- 'Rb in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'Ra } -->
   sequent { <H> >- 'j +@ 'n <= 'Rb } -->
   sequent { <H> >- triple5{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}};
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{'rv = capv{'a} in BTerm}}}} }

(* compare returns b's capability second. *)
interactive l5_compare_cap2 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'Ra in int } -->
   [wf] sequent { <H> >- 'Rb in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fa in int -> int } -->
   [wf] sequent { <H> >- 'fb in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'Ra } -->
   sequent { <H> >- 'j +@ 'n <= 'Rb } -->
   sequent { <H> >- triple5{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}; e_app{l5_compare; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_int}; e_app{'f1; venc{'j}}; f2. e_call2{ty_int; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}};
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{'rv = capv{'b} in BTerm}}}} }

(* THE FRAMED STORE (row 587 part 4): a region's cell overwritten, read at the region and through a star, and a store at two
   capabilities whose region facts and post-store assertion are premises (one rule for a region on either side of a star). *)
interactive regionv_lset :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{regionv{'p; 'n; 'f}; 's} } -->
   sequent { <H> >- holds{regionv{'p; 'n; updr{'f; 'j; 1; k. 'v}}; (lset{st_h{'s}; 'p +@ 'j; 'v}, st_r{'s})} }

interactive star_lset_r 'F :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; 'f}}; 's} } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; updr{'f; 'j; 1; k. 'v}}}; (lset{st_h{'s}; 'p +@ 'j; 'v}, st_r{'s})} }

interactive rtriple52_rstore 'n 'j 'v 'w 'P2 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'aj in BTerm{0} } -->
   [wf] sequent { <H> >- 'aw in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'P2 in Assn } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'aj; args_cons{'aw; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'RR in (BTerm * (BTerm * BTerm)) -> Assn } -->
   sequent { <H> >- aeval2{'aj} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{'aw} = inl{venc{'v}} in BTerm{0} + unit } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j < 'n } -->
   sequent { <H> >- all s: Store. (holds{'P; 's} => lget{st_r{'s}; 'p} = inl{'n} in int + unit) } -->
   sequent { <H> >- all s: Store. (holds{'P; 's} => lget{st_h{'s}; 'p +@ 'j} = inl{'w} in int + unit) } -->
   sequent { <H> >- all s: Store. (holds{'P; 's} => holds{'P2; (lset{st_h{'s}; 'p +@ 'j; 'v}, st_r{'s})}) } -->
   sequent { <H> >- rtriple52{'P2; 'e[capv{'p}]; 'RR} } -->
   sequent { <H> >- rtriple52{'P; e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'aj; args_cons{'aw; args_nil}}}; x. 'e['x]}; 'RR} }

(* COPY'S PREFIX AND LOOP BODY (row 587 part 5): compare's prefix renamed (TC), and the body: a load from d1, a store to d2,
   the re-call on the store's returned capability d3. *)
define unfold_cpyb : cpyb{'i; 'j; 'n; 't; 'd1; 'd2} <--> e_if{a_prim2{lt_op; 't; 'n}; e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x. e_eff{ty_cap; store_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d3. e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd3; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}}}; e_retl{a_unit; args_cons{'d1; args_cons{'d2; args_nil}}}}

interactive cpyb_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   sequent { <H> >- cpyb{'i; 'j; 'n; 't; 'd1; 'd2} in BTerm{0} }

interactive cpy_loop0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- l5_copy_loop{'i; 'j; 'n} in BTerm{0} }

interactive cpythen0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x. e_eff{ty_cap; store_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d3. e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd3; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}}} in BTerm{0} }

interactive cpythen1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_cap; store_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d3. e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd3; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}} in BTerm{0} }

interactive cpycall0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'd3 in BTerm{0} } -->
   sequent { <H> >- e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd1; 'd3; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}} in BTerm{0} }

define unfold_cpy_b0 : cpy_b0{'i; 'j; 'n; 'd1; 'd2} <--> e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; lit0; 'd1; 'd2; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}
define unfold_cpy_v : cpy_v{'i; 'j} <--> e_lam2{ty_int; ty_unit; n, d1, d2. cpy_b0{'i; 'j; 'n; 'd1; 'd2}}
define unfold_cpy_j : cpy_j{'i} <--> a_lam{ty_int; j. e_ret{cpy_v{'i; 'j}}}

interactive_rw l5_copy_eq : l5_copy <--> a_lam{ty_int; i. e_ret{cpy_j{'i}}}

interactive step5_cpy_enter0 :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}, 's)} = inl{(e_call2{ty_unit; cpyb{venc{'i}; venc{'j}; venc{'n}; venc{0}; capv{'a}; capv{'b}}; lit0; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive step5_cpy_enter :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- l5step{(e_call2{ty_unit; l5_copy_loop{venc{'i}; venc{'j}; venc{'n}}; a_prim2{add_op; venc{'t}; lit1}; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} =
      inl{(e_call2{ty_unit; cpyb{venc{'i}; venc{'j}; venc{'n}; venc{'t +@ 1}; capv{'a}; capv{'b}}; a_prim2{add_op; venc{'t}; lit1}; capv{'a}; capv{'b}; r, y1, y2. e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep1_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep2_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep3_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep4_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}, 's)} = inl{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep5_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} = inl{(e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive pe0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}} in BTerm{0} }

interactive pe1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}} in BTerm{0} }

interactive pe2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}} in BTerm{0} }

interactive pe3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}} in BTerm{0} }

interactive pe4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}} in BTerm{0} }

interactive pe5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}} in BTerm{0} }

interactive cpy_pre_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'x}}}}; 'Q} }

interactive pstep1_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep2_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep3_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep4_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}, 's)} = inl{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep5_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} = inl{(e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive pe0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}} in BTerm{0} }

interactive pe1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}} in BTerm{0} }

interactive pe2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}} in BTerm{0} }

interactive pe3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}} in BTerm{0} }

interactive pe4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}} in BTerm{0} }

interactive pe5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}} in BTerm{0} }

interactive cpy_pre_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y1}}}}; 'Q} }

interactive pstep1_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep2_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep3_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep4_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}, 's)} = inl{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} in (BTerm{0} * Store) + unit }

interactive pstep5_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} = inl{(e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}, 's)} in (BTerm{0} * Store) + unit }

interactive pe0_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}} in BTerm{0} }

interactive pe1_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_ret{cpy_j{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}} in BTerm{0} }

interactive pe2_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{cpy_j{venc{'i}}; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}} in BTerm{0} }

interactive pe3_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_ret{cpy_v{venc{'i}; venc{'j}}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}} in BTerm{0} }

interactive pe4_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_v{venc{'i}; venc{'j}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}} in BTerm{0} }

interactive pe5_z_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}} in BTerm{0} }

interactive cpy_pre_z :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call2{ty_unit; cpy_b0{venc{'i}; venc{'j}; venc{'n}; capv{'a}; capv{'b}}; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'a}; capv{'b}; x, y1, y2. e_ret{'y2}}}}; 'Q} }

(* COPY'S RETURN PREDICATE AND LOOP INVARIANT (row 587 part 6): src unchanged and dst holding fd with [j, j+n) taken from src;
   the invariant quantifies the dst function h, equal pointwise to the prefix-copied fd, so each store needs no consequence step. *)
interactive updr_zerog :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H>; x: int >- 'g['x] in int } -->
   sequent { <H> >- all k: int. ('f 'k = updr{'f; 'i; 0; x. 'g['x]} 'k in int) }

interactive updr_snocw :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H>; x: int >- 'g['x] in int } -->
   sequent { <H> >- 0 <= 't } -->
   sequent { <H> >- 'w = 'g['i +@ 't] in int } -->
   sequent { <H> >- all k: int. (updr{updr{'f; 'i; 't; x. 'g['x]}; 'i +@ 't; 1; x. 'w} 'k = updr{'f; 'i; 't +@ 1; x. 'g['x]} 'k in int) }

interactive updr_cong 'f :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'h in int -> int } -->
   [wf] sequent { <H> >- 'lo in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- all k: int. ('f 'k = 'h 'k in int) } -->
   sequent { <H> >- all k: int. (updr{'f; 'lo; 1; x. 'w} 'k = updr{'h; 'lo; 1; x. 'w} 'k in int) }

interactive star_ext_r 'f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'g in int -> int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'F in Assn } -->
   sequent { <H> >- all k: int. (0 <= 'k => 'k < 'n => 'f 'k = 'g 'k in int) } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; 'f}}; 's} } -->
   sequent { <H> >- holds{star{'F; regionv{'p; 'n; 'g}}; 's} }

define unfold_rcpy : rcpy{'src; 'Rs; 'fs; 'dst; 'Rd; 'fd; 'i; 'j; 'n} <-->
   lambda{pr. lambda{s. (holds{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}; 's} & 'pr = (a_unit, (capv{'src}, capv{'dst})) in BTerm * (BTerm * BTerm))}}

interactive rcpy_wf {| intro [] |} :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'Rs in nat } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rd in nat } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- rcpy{'src; 'Rs; 'fs; 'dst; 'Rd; 'fd; 'i; 'j; 'n} in (BTerm * (BTerm * BTerm)) -> Assn }

interactive rcpy_stable :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'Rs in nat } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rd in nat } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H>; v: BTerm{0}; k1: BTerm{0}; k2: BTerm{0}; s: Store; holds{rcpy{'src; 'Rs; 'fs; 'dst; 'Rd; 'fd; 'i; 'j; 'n} ('v, ('k1, 'k2)); 's} >- rv52{'v; 'k1; 'k2} = inl{('v, ('k1, 'k2))} in (BTerm{0} * (BTerm{0} * BTerm{0})) + unit }

interactive cpy_inv :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'Rs in nat } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rd in nat } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 'i +@ 'n <= 'Rs } -->
   sequent { <H> >- 'j +@ 'n <= 'Rd } -->
   sequent { <H> >- all u: nat. all t: int. all h: int -> int. (0 <= 't => 't +@ 'u = 'n in int => (all k: int. ('h 'k = updr{'fd; 'j; 't; k. 'fs ('i +@ ('k -@ 'j))} 'k in int)) => rtriple52{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; 'h}}; cpyb{venc{'i}; venc{'j}; venc{'n}; venc{'t}; capv{'src}; capv{'dst}}; rcpy{'src; 'Rs; 'fs; 'dst; 'Rd; 'fd; 'i; 'j; 'n}}) }

(* copy(src, dst; i, j, n): dst[j+t] = src0[i+t] for t < n; all else unchanged. *)
interactive l5_copy_triple :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rs in int } -->
   [wf] sequent { <H> >- 'Rd in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'Rs } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j +@ 'n <= 'Rd } -->
   sequent { <H> >- "not"{'src = 'dst in int} } -->
   sequent { <H> >- triple5{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; 'fd}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'src}; capv{'dst}; x, y1, y2. e_ret{'x}}}};
      lambda{rv. star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}}} }

(* copy returns src's capability first. *)
interactive l5_copy_cap1 :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rs in int } -->
   [wf] sequent { <H> >- 'Rd in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'Rs } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j +@ 'n <= 'Rd } -->
   sequent { <H> >- "not"{'src = 'dst in int} } -->
   sequent { <H> >- triple5{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; 'fd}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'src}; capv{'dst}; x, y1, y2. e_ret{'y1}}}};
      lambda{rv. star{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}; pure{'rv = capv{'src} in BTerm}}}} }

(* copy returns dst's capability second. *)
interactive l5_copy_cap2 :
   [wf] sequent { <H> >- 'src in int } -->
   [wf] sequent { <H> >- 'dst in int } -->
   [wf] sequent { <H> >- 'Rs in int } -->
   [wf] sequent { <H> >- 'Rd in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'fs in int -> int } -->
   [wf] sequent { <H> >- 'fd in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i +@ 'n <= 'Rs } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'j +@ 'n <= 'Rd } -->
   sequent { <H> >- "not"{'src = 'dst in int} } -->
   sequent { <H> >- triple5{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; 'fd}};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}; e_app{l5_copy; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{2}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call2{ty_unit; 'f2; venc{'n}; capv{'src}; capv{'dst}; x, y1, y2. e_ret{'y2}}}};
      lambda{rv. star{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}; pure{'rv = capv{'dst} in BTerm}}}} }

(* THE COPY_SELF LOOP (row 585): selfcp's wf and its one step, the loop body, its return predicate and invariant. *)
interactive selfcp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 't in nat } -->
   sequent { <H> >- selfcp{'f; 'i; 'j; 't} in int -> int }

interactive_rw selfcp_zero {| reduce |} : selfcp{'f; 'i; 'j; 0} <--> 'f

interactive_rw selfcp_succ : ('t in nat) --> selfcp{'f; 'i; 'j; 't +@ 1} <-->
   lambda{q. ifthenelse{beq_int{'q; 'j +@ (('t +@ 1) -@ 1)}; selfcp{'f; 'i; 'j; 't} ('i +@ (('t +@ 1) -@ 1)); selfcp{'f; 'i; 'j; 't} 'q}}

interactive selfcp_zero_ext :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- all k: int. ('f 'k = selfcp{'f; 'i; 'j; 0} 'k in int) }

(* One forward step: storing cell i+t at j+t is selfcp's next step. *)
interactive selfcp_snoc :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 't in nat } -->
   sequent { <H> >- all k: int. (updr{selfcp{'f; 'i; 'j; 't}; 'j +@ 't; 1; x. selfcp{'f; 'i; 'j; 't} ('i +@ 't)} 'k = selfcp{'f; 'i; 'j; 't +@ 1} 'k in int) }

define unfold_csb : csb{'i; 'j; 'n; 't; 'd} <-->
   e_if{a_prim2{lt_op; 't; 'n};
      e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; x. e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d2. e_call1{ty_unit; l5_copy_self_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd2; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}}};
      e_retl{a_unit; args_cons{'d; args_nil}}}

interactive csb_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- csb{'i; 'j; 'n; 't; 'd} in BTerm{0} }

interactive cs_loop0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- l5_copy_self_loop{'i; 'j; 'n} in BTerm{0} }

interactive csthen0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; x. e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d2. e_call1{ty_unit; l5_copy_self_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd2; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}}} in BTerm{0} }

interactive csst0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in BTerm{0} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d2. e_call1{ty_unit; l5_copy_self_loop{'i; 'j; 'n}; a_prim2{add_op; 't; lit1}; 'd2; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}} in BTerm{0} }

interactive step5_cs_enter :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; l5_copy_self_loop{venc{'i}; venc{'j}; venc{'n}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}, 's)} =
      inl{(e_call1{ty_unit; csb{venc{'i}; venc{'j}; venc{'n}; venc{'t +@ 1}; capv{'p}}; a_prim2{add_op; venc{'t}; lit1}; capv{'p}; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

(* The copy_self loop's return predicate: the whole recurrence done, and the returned pair is (unit, the capability). *)
define unfold_rcs : rcs{'p; 'R; 'f; 'i; 'j; 'n} <-->
   lambda{pr. lambda{s. (holds{regionv{'p; 'R; selfcp{'f; 'i; 'j; 'n}}; 's} & ('pr = (a_unit, capv{'p}) in BTerm * BTerm))}}

interactive rcs_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- rcs{'p; 'R; 'f; 'i; 'j; 'n} in (BTerm * BTerm) -> Assn }

interactive rcs_stable :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0}; s: Store; holds{rcs{'p; 'R; 'f; 'i; 'j; 'n} ('v, 'k); 's} >- rv5{'v; 'k} = inl{('v, 'k)} in (BTerm{0} * BTerm{0}) + unit }

(* THE LOOP INVARIANT, by induction on u = n - t: at index t the region holds selfcp's t-th step, and the loop returns rcs. *)
interactive cs_inv :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- 'j +@ 'n <= 'R } -->
   sequent { <H> >- all u: nat. all t: int. (0 <= 't => 't +@ 'u = 'n in int =>
      rtriple5{regionv{'p; 'R; selfcp{'f; 'i; 'j; 't}}; csb{venc{'i}; venc{'j}; venc{'n}; venc{'t}; capv{'p}}; rcs{'p; 'R; 'f; 'i; 'j; 'n}}) }

(* copy_self's program prefix: l5_copy_self applied to i, then to j, then entered with (n, capv p). *)
define unfold_cs_b0 : cs_b0{'i; 'j; 'n; 'd} <--> e_call1{ty_unit; l5_copy_self_loop{'i; 'j; 'n}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}
define unfold_cs_v : cs_v{'i; 'j} <--> e_lam1{ty_int; ty_unit; n, d. cs_b0{'i; 'j; 'n; 'd}}
define unfold_cs_n : cs_n{'i} <--> a_lam{ty_int; j. e_ret{cs_v{'i; 'j}}}

interactive_rw l5_cs_eq : l5_copy_self <--> a_lam{ty_int; i. e_ret{cs_n{'i}}}

interactive step5_cs_enter0 :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}, 's)} =
      inl{(e_call1{ty_unit; csb{venc{'i}; venc{'j}; venc{'n}; venc{0}; capv{'p}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, 's)}
      in (BTerm{0} * Store) + unit }

interactive cstep1_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep2_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep3_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep4_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep5_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}}, 's)} = inl{(e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive ce0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive ce1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}} in BTerm{0} }

interactive ce2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive ce3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive ce4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive ce5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive cs_pre_x :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'x}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}}; 'Q} }

interactive cstep1_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep2_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep3_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep4_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive cstep5_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}, 's)} = inl{(e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive ce0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive ce1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_ret{cs_n{venc{'i}}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}} in BTerm{0} }

interactive ce2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{cs_n{venc{'i}}; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive ce3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_ret{cs_v{venc{'i}; venc{'j}}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive ce4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; cs_v{venc{'i}; venc{'j}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive ce5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive cs_pre_y :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; e_call1{ty_unit; cs_b0{venc{'i}; venc{'j}; venc{'n}; capv{'p}}; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}; 'Q} } -->
   sequent { <H> >- triple5{'P; e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}}; 'Q} }


(* copy_self(p; i, j, n): the forward element-by-element recurrence (selfcp), no content premise. *)
interactive l5_copy_self_triple :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- 'j +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'x}}}};
      lambda{rv. regionv{'p; 'R; selfcp{'f; 'i; 'j; 'n}}}} }

(* copy_self returns p's capability. *)
interactive l5_copy_self_cap :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'n } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- 'i +@ 'n <= 'R } -->
   sequent { <H> >- 'j +@ 'n <= 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}; e_app{l5_copy_self; venc{'i}}; f1. e_let{ty_arrow5{ty_int; venc{1}; ty_unit}; e_app{'f1; venc{'j}}; f2. e_call1{ty_unit; 'f2; venc{'n}; capv{'p}; x, y1. e_ret{'y1}}}};
      lambda{rv. star{regionv{'p; 'R; selfcp{'f; 'i; 'j; 'n}}; pure{'rv = capv{'p} in BTerm}}}} }

(* PURE LETS AND NON-TAIL CALLS IN A RETURN TRIPLE (row 588 part 1): virl5_rules' let rule and virl5_ret's call1 frame
   rule with the continuation a RETURN triple (bits' loop body: pure helper calls in lets, then a call whose return adds).
   Each statement is its triple5 twin's text with Q a pair predicate, rtriple5 for the continuation and the conclusion. *)
interactive_rw stop5_let :
   stop5{e_let{'ty; 'e1; x. 'e2['x]}} <--> bfalse

interactive let5_rphase2 'R 'e1 's0 'c1 'ty bind{x. 'e2['x]} :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'Q in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   sequent { <H> >- trun5{('e1, 's0); 'sf; 'R} } -->
   sequent { <H>; v: BTerm{0} >- rtriple5{'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- is_terminal{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- rtrun5{'c2; 'sf; 'Q} }

interactive rtriple5_let 'R :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H> >- 'R in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0} >- rtriple5{'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- rtriple5{'P; e_let{'ty; 'e1; x. 'e2['x]}; 'Q} }

interactive call5_rphase2 'R 'e1 's0 'c1 'ty 'av 'kv bind{x, y. 'e2['x; 'y]} :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'Q in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k: BTerm{0} >- 'e2['v; 'k] in BTerm{0} } -->
   sequent { <H> >- rtrun5{('e1, 's0); 'sf; 'R} } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0} >- rtriple5{'R ('v, 'k); 'e2['v; 'k]; 'Q} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- stop5{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_call1{'ty; fst{'c1}; 'av; 'kv; x, y. 'e2['x; 'y]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- rtrun5{'c2; 'sf; 'Q} }

interactive rtriple5_call1 'R :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k: BTerm{0} >- 'e2['v; 'k] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- rtriple5{'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0} >- rtriple5{'R ('v, 'k); 'e2['v; 'k]; 'Q} } -->
   sequent { <H> >- rtriple5{'P; e_call1{'ty; 'e1; 'av; 'kv; x, y. 'e2['x; 'y]}; 'Q} }

(* PURE CALLS (row 588 part 2): bits' helpers leave the store alone, so each triple holds at ANY pre P, and its post keeps P
   and adds a fact about the value (andp).  divk counts (up from 0 when 0 <= x, down otherwise); pow2 recurses through a let. *)
define unfold_guard : guard{'phi} <--> 'phi
define unfold_andp : andp{'P; 'phi} <--> lambda{s. (holds{'P; 's} & guard{'phi})}
define unfold_isdiv : isdiv{'q; 'k; 'x} <--> (('k *@ 'q) <= 'x & 'x < ('k *@ 'q) +@ 'k)
define unfold_dk_up : dk_up{'k; 'x} <-->
   a_fix{ty_int; ty_int; f, h. e_if{a_prim2{le_op; a_prim2{mul_op; 'k; a_prim2{add_op; 'h; lit1}}; 'x}; e_app{'f; a_prim2{add_op; 'h; lit1}}; e_ret{'h}}}
define unfold_dk_dn : dk_dn{'k; 'x} <-->
   a_fix{ty_int; ty_int; f, h. e_if{a_prim2{le_op; a_prim2{mul_op; 'k; 'h}; 'x}; e_ret{'h}; e_app{'f; a_prim2{sub_op; 'h; lit1}}}}
define unfold_dk_lam : dk_lam{'k} <--> a_lam{ty_int; x. e_if{a_prim2{le_op; lit0; 'x}; e_app{dk_up{'k; 'x}; lit0}; e_app{dk_dn{'k; 'x}; lit0}}}

interactive_rw l5_divk_eq : l5_divk <--> a_lam{ty_int; k. e_ret{dk_lam{'k}}}

interactive guard_wf {| intro [] |} :
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   sequent { <H> >- guard{'phi} in univ[1:l] }

interactive guard_type {| intro [] |} :
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   sequent { <H> >- guard{'phi} Type }

interactive andp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   sequent { <H> >- andp{'P; 'phi} in Assn }

interactive isdiv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- isdiv{'q; 'k; 'x} in univ[1:l] }

interactive dk_up0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- dk_up{'k; 'x} in BTerm{0} }

interactive dk_dn0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- dk_dn{'k; 'x} in BTerm{0} }

interactive dk_lam0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   sequent { <H> >- dk_lam{'k} in BTerm{0} }

(* A pure fact in the pre moves into the context. *)
interactive triple5_andp :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H>; guard{'phi} >- triple5{'P; 'e; 'Q} } -->
   sequent { <H> >- triple5{andp{'P; 'phi}; 'e; 'Q} }

interactive rtriple5_andp :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H>; guard{'phi} >- rtriple5{'P; 'e; 'R} } -->
   sequent { <H> >- rtriple5{andp{'P; 'phi}; 'e; 'R} }

(* divk k applied: one step to the closure at k. *)
interactive divk0_triple 'k :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'k}} in BTerm{0} + unit } -->
   sequent { <H> >- triple5{'P; e_app{l5_divk; 'a}; lambda{rv. andp{'P; 'rv = dk_lam{venc{'k}} in BTerm}}} }

(* divk's loops one step at a time: entering the fix at a value h, then its test either way. *)
define unfold_dkuif : dkuif{'k; 'x; 'h} <--> e_if{a_prim2{le_op; a_prim2{mul_op; 'k; a_prim2{add_op; 'h; lit1}}; 'x}; e_app{dk_up{'k; 'x}; a_prim2{add_op; 'h; lit1}}; e_ret{'h}}
define unfold_dkdif : dkdif{'k; 'x; 'h} <--> e_if{a_prim2{le_op; a_prim2{mul_op; 'k; 'h}; 'x}; e_ret{'h}; e_app{dk_dn{'k; 'x}; a_prim2{sub_op; 'h; lit1}}}

interactive dkuif0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'h in BTerm{0} } -->
   sequent { <H> >- dkuif{'k; 'x; 'h} in BTerm{0} }

interactive dkdif0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'h in BTerm{0} } -->
   sequent { <H> >- dkdif{'k; 'x; 'h} in BTerm{0} }

interactive aeval5_sub1 :
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- aeval5{a_prim2{sub_op; venc{'t}; lit1}} = inl{venc{'t -@ 1}} in BTerm{0} + unit }

interactive step5_dk_up_app 'h :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'h in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'h}} in BTerm{0} + unit } -->
   sequent { <H> >- l5step{(e_app{dk_up{venc{'k}; venc{'x}}; 'a}, 's)} = inl{(dkuif{venc{'k}; venc{'x}; venc{'h}}, 's)} in (BTerm{0} * Store) + unit }

interactive step5_dk_dn_app 'h :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'h in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'h}} in BTerm{0} + unit } -->
   sequent { <H> >- l5step{(e_app{dk_dn{venc{'k}; venc{'x}}; 'a}, 's)} = inl{(dkdif{venc{'k}; venc{'x}; venc{'h}}, 's)} in (BTerm{0} * Store) + unit }

(* evaluation of the loop tests' operands, compositionally (an operand's value is a premise). *)
interactive aeval_add1 :
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- aeval{a_prim2{add_op; venc{'t}; lit1}} = inl{venc{'t +@ 1}} in BTerm{0} + unit }

interactive aeval_mul_v 'i :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{a_prim2{mul_op; venc{'k}; 'A}} = inl{venc{'k *@ 'i}} in BTerm{0} + unit }

interactive aeval5_le_v 'i :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval5{a_prim2{le_op; 'A; venc{'x}}} = inl{vbool{lt_bool{'i; 'x +@ 1}}} in BTerm{0} + unit }

(* the two counting loops, entered at h, by induction on the distance left *)
interactive dk_up_inv :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 0 < 'k } -->
   sequent { <H> >- all u: nat. all h: int. (('k *@ 'h) <= 'x => 'x -@ ('k *@ 'h) <= 'u =>
      triple5{'P; dkuif{venc{'k}; venc{'x}; venc{'h}}; lambda{rv. andp{'P; exst q: int. ('rv = venc{'q} in BTerm & isdiv{'q; 'k; 'x})}}}) }

interactive dk_dn_inv :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 0 < 'k } -->
   sequent { <H> >- all u: nat. all h: int. ('x < ('k *@ 'h) +@ 'k => ('k *@ 'h) -@ 'x <= 'u =>
      triple5{'P; dkdif{venc{'k}; venc{'x}; venc{'h}}; lambda{rv. andp{'P; exst q: int. ('rv = venc{'q} in BTerm & isdiv{'q; 'k; 'x})}}}) }

(* the closure applied: floor division, any sign of x *)
interactive dk_run 'x :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- 0 < 'k } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'x}} in BTerm{0} + unit } -->
   sequent { <H> >- triple5{'P; e_app{dk_lam{venc{'k}}; 'a}; lambda{rv. andp{'P; exst q: int. ('rv = venc{'q} in BTerm & isdiv{'q; 'k; 'x})}}} }

(* pow2 entered at a value t: its body; and pow2s's facts (the arm's own: itt_int_ext's div/rem are unproved). *)
define unfold_pwb : pwb{'t} <--> e_if{a_prim2{le_op; 't; lit0}; e_ret{lit1}; e_let{ty_int; e_app{l5_pow2; a_prim2{sub_op; 't; lit1}}; r. e_ret{a_prim2{mul_op; lit2; 'r}}}}

interactive pwb0_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- pwb{'t} in BTerm{0} }

interactive pow2s_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in int } -->
   sequent { <H> >- pow2s{'s} in int }

(* venc{1} is the numeral 1 (virl4_prog's l4_venc1, copied: the arm imports no L4 module). *)
interactive_rw l5_venc1 : venc{1} <--> num_b1{num_z}


interactive pow2s_step :
   [wf] sequent { <H> >- 't in nat } -->
   sequent { <H> >- pow2s{'t +@ 1} = 2 *@ pow2s{'t} in int }

interactive aeval2_mul2 :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- aeval2{a_prim2{mul_op; lit2; venc{'i}}} = inl{venc{2 *@ 'i}} in BTerm{0} + unit }

interactive pow2s_pos :
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- 0 < pow2s{'s} }

interactive aeval5_sub1b :
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- aeval5{a_prim2{sub_op; venc{'t +@ 1}; lit1}} = inl{venc{'t}} in BTerm{0} + unit }

interactive aeval5_le_0 'i :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval5{a_prim2{le_op; 'A; lit0}} = inl{vbool{lt_bool{'i; 1}}} in BTerm{0} + unit }

interactive step5_pw_app 't :
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'t}} in BTerm{0} + unit } -->
   sequent { <H> >- l5step{(e_app{l5_pow2; 'a}, 's)} = inl{(pwb{venc{'t}}, 's)} in (BTerm{0} * Store) + unit }

(* pow2 t = 2^t for t >= 0, by induction on t *)
interactive pw_inv :
   [wf] sequent { <H> >- 'P in Assn } -->
   sequent { <H> >- all u: nat. triple5{'P; pwb{venc{'u}}; lambda{rv. andp{'P; 'rv = venc{pow2s{'u}} in BTerm}}} }

interactive pw_run 't :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- 0 <= 't } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'t}} in BTerm{0} + unit } -->
   sequent { <H> >- triple5{'P; e_app{l5_pow2; 'a}; lambda{rv. andp{'P; 'rv = venc{pow2s{'t}} in BTerm}}} }

(* THE BIT HELPERS (row 588 part 3): cellf t is (pos + t) div 8; bitf t x is bit ((pos + t) mod 8) of x.  The arithmetic of
   a bit first: x div 2^sh, then div 2, leaves bit sh. *)
interactive_rw l5_venc2 : venc{2} <--> num_b0{num_b1{num_z}}
interactive_rw l5_venc8 : venc{8} <--> num_b0{num_b0{num_b0{num_b1{num_z}}}}

define unfold_bt_lam : bt_lam{'pos; 't} <--> a_lam{ty_int; x. e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; lit8}; d8. e_let{ty_int; e_app{'d8; a_prim2{add_op; 'pos; 't}}; c. e_let{ty_int; e_app{l5_pow2; a_prim2{sub_op; a_prim2{add_op; 'pos; 't}; a_prim2{mul_op; lit8; 'c}}}; pb. e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; 'pb}; dpb. e_let{ty_int; e_app{'dpb; 'x}; s. e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; lit2}; hv. e_let{ty_int; e_app{'hv; 's}; h. e_ret{a_prim2{sub_op; 's; a_prim2{mul_op; lit2; 'h}}}}}}}}}}}
interactive_rw l5_bitf_eq : l5_bitf{'pos} <--> a_lam{ty_int; t. e_ret{bt_lam{'pos; 't}}}

interactive bt_lam0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bt_lam{'pos; 't} in BTerm{0} }

interactive isdiv8_uniq 'x :
   [wf] sequent { <H> >- 'q1 in int } -->
   [wf] sequent { <H> >- 'q2 in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- isdiv{'q1; 8; 'x} } -->
   sequent { <H> >- isdiv{'q2; 8; 'x} } -->
   sequent { <H> >- 'q1 = 'q2 in int }

interactive isbit_wf {| intro [] |} :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 's in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- isbit{'x; 's; 'b} in univ[1:l] }

interactive isbit_div 's 'h :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'sh in nat } -->
   [wf] sequent { <H> >- 's in int } -->
   [wf] sequent { <H> >- 'h in int } -->
   sequent { <H> >- isdiv{'s; pow2s{'sh}; 'x} } -->
   sequent { <H> >- isdiv{'h; 2; 's} } -->
   sequent { <H> >- isbit{'x; 'sh; 's -@ (2 *@ 'h)} }

interactive aeval_add_vv :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- aeval{a_prim2{add_op; venc{'i}; venc{'j}}} = inl{venc{'i +@ 'j}} in BTerm{0} + unit }

interactive aeval5_add_vv :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- aeval5{a_prim2{add_op; venc{'i}; venc{'j}}} = inl{venc{'i +@ 'j}} in BTerm{0} + unit }

interactive aeval_mul_l8 'i :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{a_prim2{mul_op; lit8; 'A}} = inl{venc{8 *@ 'i}} in BTerm{0} + unit }

interactive aeval_mul_l2 'i :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{a_prim2{mul_op; lit2; 'A}} = inl{venc{2 *@ 'i}} in BTerm{0} + unit }

interactive aeval5_sub_v 'i 'j :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'B in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{'B} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval5{a_prim2{sub_op; 'A; 'B}} = inl{venc{'i -@ 'j}} in BTerm{0} + unit }

interactive aeval2_sub_v 'i 'j :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'B in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{'B} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{a_prim2{sub_op; 'A; 'B}} = inl{venc{'i -@ 'j}} in BTerm{0} + unit }

(* cellf t: the cell of bit pos + t *)
interactive cell_run :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- triple5{'P; e_app{l5_cellf{venc{'pos}}; venc{'t}}; lambda{rv. andp{'P; exst q: int. ('rv = venc{'q} in BTerm & isdiv{'q; 8; 'pos +@ 't})}}} }

(* bitf t: one step to the closure at (pos, t) *)
interactive bitf0_triple :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- triple5{'P; e_app{l5_bitf{venc{'pos}}; venc{'t}}; lambda{rv. andp{'P; 'rv = bt_lam{venc{'pos}; venc{'t}} in BTerm}}} }

(* the closure applied to a cell's value x: the bit, with the cell it read relationally *)
interactive bt_run :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- triple5{'P; e_app{bt_lam{venc{'pos}; venc{'t}}; venc{'x}}; lambda{rv. andp{'P; exst b: int. ('rv = venc{'b} in BTerm & exst c: int. (isdiv{'c; 8; 'pos +@ 't} & isbit{'x; ('pos +@ 't) -@ (8 *@ 'c); 'b}))}}} }

(* THE BITS LOOP (row 588 part 4): its body entered at t (with the helpers as the prefix binds them), the return predicate
   (the region unchanged; the value is q 2^t with bit j of q the region's bit pos + t + j), and the accumulator's arithmetic. *)
define unfold_bitsb : bitsb{'pos; 'w; 't; 'd} <--> e_if{a_prim2{lt_op; 't; 'w}; e_let{ty_int; e_app{l5_cellf{'pos}; 't}; c. e_eff{ty_int; load_op; args_cons{'d; args_cons{'c; args_nil}}; x. e_let{ty_arrow{ty_int; ty_int}; e_app{l5_bitf{'pos}; 't}; bt. e_let{ty_int; e_app{'bt; 'x}; bv. e_let{ty_int; e_app{l5_pow2; 't}; pw. e_call1{ty_int; l5_bits_loop{l5_cellf{'pos}; l5_bitf{'pos}; l5_pow2; 'w}; a_prim2{add_op; 't; lit1}; 'd; r, d1. e_retl{a_prim2{add_op; a_prim2{mul_op; 'bv; 'pw}; 'r}; args_cons{'d1; args_nil}}}}}}}}; e_retl{lit0; args_cons{'d; args_nil}}}
define unfold_rbits : rbits{'p; 'R; 'f; 'pos; 'w; 't} <--> lambda{pr. lambda{s. (holds{regionv{'p; 'R; 'f}; 's} & exst q: int. ('pr = (venc{'q *@ pow2s{'t}}, capv{'p}) in BTerm * BTerm & (0 <= 'q & 'q < pow2s{'w -@ 't} & (all j: int. (0 <= 'j => 'j < 'w -@ 't => exst b: int. (cellbit{'f; ('pos +@ 't) +@ 'j; 'b} & isbit{'q; 'j; 'b}))))))}}

interactive cellbit_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- cellbit{'f; 'q; 'b} in univ[1:l] }

interactive pow2s_0 :
   sequent { <H> >- pow2s{0} = 1 in int }

interactive pow2s_1 :
   sequent { <H> >- pow2s{1} = 2 in int }

interactive cellf0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in BTerm{0} } -->
   sequent { <H> >- l5_cellf{'pos} in BTerm{0} }

interactive bitf0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in BTerm{0} } -->
   sequent { <H> >- l5_bitf{'pos} in BTerm{0} }

interactive bitsb0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in BTerm{0} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'd in BTerm{0} } -->
   sequent { <H> >- bitsb{'pos; 'w; 't; 'd} in BTerm{0} }

interactive rbits_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- rbits{'p; 'R; 'f; 'pos; 'w; 't} in (BTerm * BTerm) -> Assn }

interactive rbits_stable :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0}; s: Store; holds{rbits{'p; 'R; 'f; 'pos; 'w; 't} ('v, 'k); 's} >- rv5{'v; 'k} = inl{('v, 'k)} in (BTerm{0} * BTerm{0}) + unit }

interactive step5_bits_enter 't :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'bv in BTerm{0} } -->
   [wf] sequent { <H> >- 'pw in BTerm{0} } -->
   sequent { <H> >- aeval5{'a} = inl{venc{'t}} in BTerm{0} + unit } -->
   sequent { <H> >- l5step{(e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; 'a; capv{'p}; r, d1. e_retl{a_prim2{add_op; a_prim2{mul_op; 'bv; 'pw}; 'r}; args_cons{'d1; args_nil}}}, 's)} =
      inl{(e_call1{ty_int; bitsb{venc{'pos}; venc{'w}; venc{'t}; capv{'p}}; 'a; capv{'p}; r, d1. e_retl{a_prim2{add_op; a_prim2{mul_op; 'bv; 'pw}; 'r}; args_cons{'d1; args_nil}}}, 's)} in (BTerm{0} * Store) + unit }

(* the accumulator: r_t = b 2^t + r_(t+1), with r_(t+1) = q' 2^(t+1), is q 2^t with q = b + 2 q' *)
interactive isbit_low :
   [wf] sequent { <H> >- 'c in int } -->
   [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- 0 <= 'c } -->
   sequent { <H> >- 'c <= 1 } -->
   sequent { <H> >- isbit{'c +@ (2 *@ 'q); 0; 'c} }

interactive isbit_shift :
   [wf] sequent { <H> >- 'c in int } -->
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 0 <= 'c } -->
   sequent { <H> >- 'c <= 1 } -->
   sequent { <H> >- 0 <= 'j } -->
   sequent { <H> >- isbit{'q; 'j; 'b} } -->
   sequent { <H> >- isbit{'c +@ (2 *@ 'q); 'j +@ 1; 'b} }

interactive isbit_01 'x 's :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 's in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- isbit{'x; 's; 'b} } -->
   sequent { <H> >- 0 <= 'b & 'b <= 1 }

interactive aeval5_add_v 'i 'j :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'B in BTerm{0} } -->
   sequent { <H> >- aeval{'A} = inl{venc{'i}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{'B} = inl{venc{'j}} in BTerm{0} + unit } -->
   sequent { <H> >- aeval5{a_prim2{add_op; 'A; 'B}} = inl{venc{'i +@ 'j}} in BTerm{0} + unit }

(* bits_inv in three parts: the return of one step (the arithmetic), the stop at t = w, and one step from t + 1 to t. *)
interactive bits_ret :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- 0 <= 't } -->
   sequent { <H> >- 't < 'w } -->
   sequent { <H> >- 0 <= 'b } -->
   sequent { <H> >- 'b <= 1 } -->
   sequent { <H> >- cellbit{'f; 'pos +@ 't; 'b} } -->
   sequent { <H> >- holds{rbits{'p; 'R; 'f; 'pos; 'w; 't +@ 1} ('v, 'k); 's} } -->
   sequent { <H> >- decide{rv5{a_prim2{add_op; a_prim2{mul_op; venc{'b}; venc{pow2s{'t}}}; 'v}; 'k}; pr. holds{rbits{'p; 'R; 'f; 'pos; 'w; 't} 'pr; 's}; x. void} }

interactive bits_base :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- 't = 'w in int } -->
   sequent { <H> >- rtriple5{regionv{'p; 'R; 'f}; bitsb{venc{'pos}; venc{'w}; venc{'t}; capv{'p}}; rbits{'p; 'R; 'f; 'pos; 'w; 't}} }

interactive bits_step :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 't in int } -->
   sequent { <H> >- 0 <= 'pos } -->
   sequent { <H> >- 0 <= 't } -->
   sequent { <H> >- 't < 'w } -->
   sequent { <H> >- 'pos +@ 'w <= 8 *@ 'R } -->
   sequent { <H> >- rtriple5{regionv{'p; 'R; 'f}; bitsb{venc{'pos}; venc{'w}; venc{'t +@ 1}; capv{'p}}; rbits{'p; 'R; 'f; 'pos; 'w; 't +@ 1}} } -->
   sequent { <H> >- rtriple5{regionv{'p; 'R; 'f}; bitsb{venc{'pos}; venc{'w}; venc{'t}; capv{'p}}; rbits{'p; 'R; 'f; 'pos; 'w; 't}} }

(* THE LOOP INVARIANT, by induction on u = w - t *)
interactive bits_inv :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in nat } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- 0 <= 'pos } -->
   sequent { <H> >- 0 <= 'w } -->
   sequent { <H> >- 'pos +@ 'w <= 8 *@ 'R } -->
   sequent { <H> >- all u: nat. all t: int. (0 <= 't => 't +@ 'u = 'w in int =>
      rtriple5{regionv{'p; 'R; 'f}; bitsb{venc{'pos}; venc{'w}; venc{'t}; capv{'p}}; rbits{'p; 'R; 'f; 'pos; 'w; 't}}) }

(* bits' program prefix (row 588 part 5): l5_bits applied to pos steps through its three helper lets to the lam1, which the call enters. *)
interactive be0_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive be1_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive be2_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive be3_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive be4_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}} in BTerm{0} }

interactive be5_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive be6_x_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}; venc{'w}; capv{'p}; x, y1. e_ret{'x}} in BTerm{0} }

interactive bstep1_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep2_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep3_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep4_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep5_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}}, 's)} = inl{(e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep6_x :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'x}}, 's)} = inl{(e_call1{ty_int; e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}; venc{'w}; capv{'p}; x, y1. e_ret{'x}}, 's)} in (BTerm{0} * Store) + unit }

interactive be0_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive be1_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive be2_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive be3_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive be4_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}} in BTerm{0} }

interactive be5_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive be6_y_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_call1{ty_int; e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}; venc{'w}; capv{'p}; x, y1. e_ret{'y1}} in BTerm{0} }

interactive bstep1_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep2_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{venc{'pos}}}; cellf. e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep3_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{venc{'pos}}}; bitf. e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; 'bitf; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep4_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2. e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; 'pw2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep5_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_ret{e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}}, 's)} = inl{(e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive bstep6_y :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; e_lam1{ty_int; ty_int; ww, dd. e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; 'ww}; lit0; 'dd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}, 's)} = inl{(e_call1{ty_int; e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}, 's)} in (BTerm{0} * Store) + unit }

interactive step5_bits_enter0 :
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{(e_call1{ty_int; l5_bits_loop{l5_cellf{venc{'pos}}; l5_bitf{venc{'pos}}; l5_pow2; venc{'w}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, 's)} =
      inl{(e_call1{ty_int; bitsb{venc{'pos}; venc{'w}; venc{0}; capv{'p}}; lit0; capv{'p}; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, 's)} in (BTerm{0} * Store) + unit }

(* bits(p; pos, w): result = sum_{t<w} bit(pos+t) 2^t, stated bitwise (0 <= r < 2^w and bit t of r = bit pos+t of p); unchanged. *)
interactive l5_bits_triple :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'w } -->
   sequent { <H> >- 'w <= 24 } -->
   sequent { <H> >- 0 <= 'pos } -->
   sequent { <H> >- 'pos +@ 'w <= 8 *@ 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'x}}};
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{exst r: int. ('rv = venc{'r} in BTerm & 0 <= 'r & 'r < pow2s{'w} & (all t: int. (0 <= 't => 't < 'w => exst b: int. (cellbit{'f; 'pos +@ 't; 'b} & isbit{'r; 't; 'b}))))}}}} }

(* bits returns p's capability. *)
interactive l5_bits_cap :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'pos in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- 0 <= 'w } -->
   sequent { <H> >- 'w <= 24 } -->
   sequent { <H> >- 0 <= 'pos } -->
   sequent { <H> >- 'pos +@ 'w <= 8 *@ 'R } -->
   sequent { <H> >- triple5{regionv{'p; 'R; 'f};
      e_let{ty_arrow5{ty_int; venc{1}; ty_int}; e_app{l5_bits; venc{'pos}}; f1. e_call1{ty_int; 'f1; venc{'w}; capv{'p}; x, y1. e_ret{'y1}}};
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{'rv = capv{'p} in BTerm}}}} }
