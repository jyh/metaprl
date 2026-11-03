(*
 * O95 VIR L2, the MetaPRL arm: stores and the four region operations
 * (OBJECT-L2 s1-s2; DECLARATIONS-L2-METAPRL.md D1).
 *
 * A store is s = (H, R), two finite association lists of integer pairs:
 *    H : list{int * int}   cells    (address, value)
 *    R : list{int * int}   regions  (base, length)
 * read by first-match lookup (lget, int + unit; inl = present).  store_ok
 * states OBJECT-L2 s2's invariants by lookups (keys distinct, lengths > 0,
 * regions pairwise disjoint, dom H = the union of the regions).
 * Each operation returns (int * Store) + unit, inr = FAULT:
 *    st_alloc{n; s}      n <= 0 => inr (L2-E2); else base p = rend(R), the
 *                        least integer >= every live region's end (0 if none),
 *                        n cells set to 0; result p
 *    st_load{p; i; s}    0 <= i < R(p) => H(p+i); else inr
 *    st_store{p; i; v; s}  0 <= i < R(p) => H(p+i) := v; result p (the cap
 *                        is returned); else inr
 *    st_free{p; s}       p in dom R => the region and its cells removed;
 *                        result 0; else inr
 *)
extends Virl2_sig
extends Itt_nat
extends Itt_int_ext
extends Itt_list2

open Basic_tactics

define unfold_Heap : Heap <--> list{int * int}
define unfold_Store : Store <--> Heap * Heap
define unfold_st_h : st_h{'s} <--> fst{'s}
define unfold_st_r : st_r{'s} <--> snd{'s}

(* First-match lookup, update of the first match, deletion of the first match. *)
define unfold_lget : lget{'l; 'a} <-->
   list_ind{'l; inr{it}; h, t, r. ifthenelse{beq_int{fst{'h}; 'a}; inl{snd{'h}}; 'r}}
define unfold_lset : lset{'l; 'a; 'v} <-->
   list_ind{'l; nil; h, t, r. ifthenelse{beq_int{fst{'h}; 'a}; ('a, 'v) :: 't; 'h :: 'r}}
define unfold_ldel : ldel{'l; 'a} <-->
   list_ind{'l; nil; h, t, r. ifthenelse{beq_int{fst{'h}; 'a}; 't; 'h :: 'r}}

(* The cells of [p, p+n) removed. *)
define unfold_hfree : hfree{'h; 'p; 'n} <-->
   list_ind{'h; nil; c, t, r. ifthenelse{band{le_bool{'p; fst{'c}}; lt_bool{fst{'c}; 'p +@ 'n}}; 'r; 'c :: 'r}}

(* The end of the highest live region (0 when there is none). *)
define unfold_rend : rend{'r} <--> list_ind{'r; 0; h, t, m. max{fst{'h} +@ snd{'h}; 'm}}

(* n zero cells at p, p+1, ..., p+n-1. *)
define unfold_zeros : zeros{'p; 'n} <--> ind{'n; nil; k, l. (('p +@ ('k -@ 1)), 0) :: 'l}

(* Index i is in bounds of a live region at p. *)
define unfold_inb : inb{'s; 'p; 'i} <-->
   decide{lget{st_r{'s}; 'p}; n. band{le_bool{0; 'i}; lt_bool{'i; 'n}}; x. bfalse}

define unfold_st_alloc : st_alloc{'n; 's} <-->
   ifthenelse{le_bool{'n; 0}; inr{it};
      inl{(rend{st_r{'s}}, (append{zeros{rend{st_r{'s}}; 'n}; st_h{'s}}, (rend{st_r{'s}}, 'n) :: st_r{'s}))}}

define unfold_st_load : st_load{'p; 'i; 's} <-->
   ifthenelse{inb{'s; 'p; 'i}; decide{lget{st_h{'s}; 'p +@ 'i}; v. inl{('v, 's)}; x. inr{it}}; inr{it}}

define unfold_st_store : st_store{'p; 'i; 'v; 's} <-->
   ifthenelse{inb{'s; 'p; 'i}; inl{('p, (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s}))}; inr{it}}

define unfold_st_free : st_free{'p; 's} <-->
   decide{lget{st_r{'s}; 'p}; n. inl{(0, (hfree{st_h{'s}; 'p; 'n}, ldel{st_r{'s}; 'p}))}; x. inr{it}}

(* OBJECT-L2 s2's invariants, by lookups. *)
define unfold_kdist : kdist{'l} <-->
   list_ind{'l; "true"; h, t, r. (lget{'t; fst{'h}} = inr{it} in int + unit) & 'r}

define unfold_store_ok : store_ok{'s} <-->
   (kdist{st_h{'s}} & kdist{st_r{'s}} &
    (all p: int. all n: int. (lget{st_r{'s}; 'p} = inl{'n} in int + unit => 'n > 0)) &
    (all p: int. all q: int. all n: int. all m: int.
       (lget{st_r{'s}; 'p} = inl{'n} in int + unit => lget{st_r{'s}; 'q} = inl{'m} in int + unit => "not"{'p = 'q in int} =>
          ('p +@ 'n <= 'q or 'q +@ 'm <= 'p))) &
    (all a: int. ((exst p: int. exst n: int. (lget{st_r{'s}; 'p} = inl{'n} in int + unit & ('p <= 'a & 'a < 'p +@ 'n))) <=>
       (exst v: int. lget{st_h{'s}; 'a} = inl{'v} in int + unit))))

(* Pointwise equality of stores, and the disjoint union s = s1 (+) s2 (D1): each key is on at most one side, and s's
 * lookup is that side's. *)
define unfold_ljoin : ljoin{'l; 'l1; 'l2} <-->
   (all a: int. ((lget{'l1; 'a} = inr{it} in int + unit or lget{'l2; 'a} = inr{it} in int + unit) &
      lget{'l; 'a} = decide{lget{'l1; 'a}; v. inl{'v}; x. lget{'l2; 'a}} in int + unit))

define unfold_st_eq : st_eq{'s1; 's2} <-->
   ((all a: int. lget{st_h{'s1}; 'a} = lget{st_h{'s2}; 'a} in int + unit) &
    (all p: int. lget{st_r{'s1}; 'p} = lget{st_r{'s2}; 'p} in int + unit))

define unfold_st_union : st_union{'s; 's1; 's2} <-->
   (ljoin{st_h{'s}; st_h{'s1}; st_h{'s2}} & ljoin{st_r{'s}; st_r{'s1}; st_r{'s2}})

dform store_df : Store = `"Store"
dform heap_df : Heap = `"Heap"

interactive heap_wf {| intro [] |} : sequent { <H> >- Heap Type }
interactive store_wf {| intro [] |} : sequent { <H> >- Store Type }

interactive st_h_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_h{'s} in Heap }

interactive st_r_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_r{'s} in Heap }

interactive lget_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{'l; 'a} in int + unit }

interactive lset_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lset{'l; 'a; 'v} in Heap }

interactive ldel_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- ldel{'l; 'a} in Heap }

interactive hfree_wf {| intro [] |} :
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- hfree{'h; 'p; 'n} in Heap }

interactive rend_wf {| intro [] |} :
   [wf] sequent { <H> >- 'r in Heap } -->
   sequent { <H> >- rend{'r} in int }

interactive zeros_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- zeros{'p; 'n} in Heap }

interactive inb_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- inb{'s; 'p; 'i} in bool }

interactive st_alloc_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_alloc{'n; 's} in (int * Store) + unit }

interactive st_load_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_load{'p; 'i; 's} in (int * Store) + unit }

interactive st_store_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_store{'p; 'i; 'v; 's} in (int * Store) + unit }

interactive st_free_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_free{'p; 's} in (int * Store) + unit }

interactive kdist_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   sequent { <H> >- kdist{'l} Type }

interactive store_ok_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- store_ok{'s} Type }

interactive ljoin_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} Type }

interactive st_eq_wf {| intro [] |} :
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_eq{'s1; 's2} Type }

interactive st_union_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} Type }
