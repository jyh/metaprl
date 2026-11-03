(*
 * O95 VIR L2, the MetaPRL arm: the assertion logic (OBJECT-L2 s5; DECLARATIONS-L2 D5).
 *
 * SHALLOW: an assertion is a predicate on a (partial) store, Assn = Store -> U; P holds at s is holds{P; s} = P s.
 * Every assertion is stated by LOOKUPS, so it is invariant under st_eq (the list order carries no meaning):
 *    emp          no cell and no region
 *    p |-> v      exactly the cell p holding v, and no region
 *    P * Q        s = s1 (+) s2 (st_union, virl2_store) with P s1 and Q s2
 *    pure{phi}    phi and emp
 *    aex{T; x. P} exists x : T. P[x]
 *    region(p, n) (cells p .. p+n-1, each holding some value) * (the R-piece {p |-> n}: no cell, exactly the region p
 *                 of length n), so R(p) = n is a separable resource carried by the region and free consumes it.
 *)
extends Virl2_typing

open Basic_tactics

define unfold_Assn : Assn <--> (Store -> univ[1:l])
define unfold_holds : holds{'P; 's} <--> ('P 's)

define unfold_emp : emp <-->
   lambda{s. (all a: int. lget{st_h{'s}; 'a} = inr{it} in int + unit) & (all q: int. lget{st_r{'s}; 'q} = inr{it} in int + unit)}

define unfold_pto : pto{'p; 'v} <-->
   lambda{s. (lget{st_h{'s}; 'p} = inl{'v} in int + unit) &
      (all a: int. ("not"{'a = 'p in int} => lget{st_h{'s}; 'a} = inr{it} in int + unit)) &
      (all q: int. lget{st_r{'s}; 'q} = inr{it} in int + unit)}

define unfold_star : star{'P; 'Q} <-->
   lambda{s. exst s1: Store. exst s2: Store. (st_union{'s; 's1; 's2} & ('P 's1) & ('Q 's2))}

define unfold_pure : pure{'phi} <--> lambda{s. ('phi & (emp 's))}

define unfold_aex : aex{'T; x. 'P['x]} <--> lambda{s. exst x: 'T. ('P['x] 's)}

(* The n cells p .. p+n-1, each holding some value. *)
define unfold_cells : cells{'p; 'n} <--> ind{'n; emp; k, r. star{aex{int; v. pto{'p +@ ('k -@ 1); 'v}}; 'r}}

define unfold_rpiece : rpiece{'p; 'n} <-->
   lambda{s. (all a: int. lget{st_h{'s}; 'a} = inr{it} in int + unit) &
      (lget{st_r{'s}; 'p} = inl{'n} in int + unit) &
      (all q: int. ("not"{'q = 'p in int} => lget{st_r{'s}; 'q} = inr{it} in int + unit))}

define unfold_region : region{'p; 'n} <--> star{cells{'p; 'n}; rpiece{'p; 'n}}

interactive heap_univ {| intro [] |} : sequent { <H> >- Heap in univ[1:l] }
interactive store_univ {| intro [] |} : sequent { <H> >- Store in univ[1:l] }

(* The store relations as members of the universe (virl2_store states them as types). *)
interactive ljoin_univ {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'l1 in Heap } -->
   [wf] sequent { <H> >- 'l2 in Heap } -->
   sequent { <H> >- ljoin{'l; 'l1; 'l2} in univ[1:l] }

interactive st_union_univ {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} in univ[1:l] }

interactive assn_wf {| intro [] |} : sequent { <H> >- Assn Type }

interactive holds_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{'P; 's} Type }

interactive emp_wf {| intro [] |} : sequent { <H> >- emp in Assn }

interactive pto_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- pto{'p; 'v} in Assn }

interactive star_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'Q in Assn } -->
   sequent { <H> >- star{'P; 'Q} in Assn }

interactive pure_wf {| intro [] |} :
   [wf] sequent { <H> >- 'phi in univ[1:l] } -->
   sequent { <H> >- pure{'phi} in Assn }

interactive aex_wf {| intro [] |} :
   [wf] sequent { <H> >- 'T in univ[1:l] } -->
   [wf] sequent { <H>; x: 'T >- 'P['x] in Assn } -->
   sequent { <H> >- aex{'T; x. 'P['x]} in Assn }

interactive cells_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- cells{'p; 'n} in Assn }

interactive rpiece_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- rpiece{'p; 'n} in Assn }

interactive region_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- region{'p; 'n} in Assn }
