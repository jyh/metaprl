(*
 * O95 VIR L2, the MetaPRL arm: store_ok kept by the four O2 operations on a store (DECLARATIONS D1's operation lemmas),
 * from the algebra of the association-list primitives lget / lset / ldel / hfree / zeros / rend.
 *)
extends Virl2_store

open Basic_tactics

(* One-step equations (so an induction hypothesis stays folded). *)
interactive_rw lget_nil {| reduce |} : lget{nil; 'a} <--> inr{it}
interactive_rw lget_cons {| reduce |} : lget{('k, 'w) :: 't; 'a} <--> ifthenelse{beq_int{'k; 'a}; inl{'w}; lget{'t; 'a}}
interactive_rw lset_nil {| reduce |} : lset{nil; 'a; 'v} <--> nil
interactive_rw lset_cons {| reduce |} : lset{('k, 'w) :: 't; 'a; 'v} <--> ifthenelse{beq_int{'k; 'a}; ('a, 'v) :: 't; ('k, 'w) :: lset{'t; 'a; 'v}}

interactive_rw st_h_pair {| reduce |} : st_h{('a, 'b)} <--> 'a
interactive_rw st_r_pair {| reduce |} : st_r{('a, 'b)} <--> 'b
interactive_rw kdist_nil {| reduce |} : kdist{nil} <--> "true"
interactive_rw kdist_cons {| reduce |} : kdist{('k, 'w) :: 't} <--> ((lget{'t; 'k} = inr{it} in int + unit) & kdist{'t})

(* Lookup after an update: the updated key gets v if it was present, every other key is unchanged. *)
interactive lget_lset :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lget{lset{'l; 'a; 'v}; 'b} =
      ifthenelse{beq_int{'a; 'b}; decide{lget{'l; 'a}; x. inl{'v}; y. inr{it}}; lget{'l; 'b}} in int + unit }

(* An update keeps the keys distinct. *)
interactive kdist_lset :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- kdist{'l} } -->
   sequent { <H> >- kdist{lset{'l; 'a; 'v}} }

interactive_rw hfree_nil {| reduce |} : hfree{nil; 'p; 'n} <--> nil
interactive_rw hfree_cons {| reduce |} : hfree{('k, 'w) :: 't; 'p; 'n} <-->
   ifthenelse{band{le_bool{'p; 'k}; lt_bool{'k; 'p +@ 'n}}; hfree{'t; 'p; 'n}; ('k, 'w) :: hfree{'t; 'p; 'n}}

(* Lookup after freeing [p, p+n): inr inside the range, unchanged outside it. *)
interactive lget_hfree :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{hfree{'l; 'p; 'n}; 'a} =
      ifthenelse{band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}}; inr{it}; lget{'l; 'a}} in int + unit }

(* Case analysis on a member of A + unit (as virl2_rules' sum_cases; this module sits below it). *)
interactive sumc 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit >- 'C } -->
   [main] sequent { <H>; 'x = inr{it} in 'A + unit >- 'C } -->
   sequent { <H> >- 'C }

(* An update keeps the heap's domain. *)
interactive lset_dom :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- (exst w: int. lget{lset{'l; 'k; 'v}; 'a} = inl{'w} in int + unit) <=>
      (exst w: int. lget{'l; 'a} = inl{'w} in int + unit) }

(* THE store OPERATION keeps store_ok (it updates a cell inside a live region; the regions are unchanged). *)
interactive st_store_ok 'p 'i 'v 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_store{'p; 'i; 'v; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

(* THE load OPERATION returns the store unchanged. *)
interactive st_load_ok 'p 'i 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_load{'p; 'i; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

(* Freeing a range keeps the keys distinct. *)
interactive kdist_hfree :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- kdist{'l} } -->
   sequent { <H> >- kdist{hfree{'l; 'p; 'n}} }

interactive beq_sym :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- beq_int{'a; 'b} = beq_int{'b; 'a} in bool }

interactive_rw ldel_nil {| reduce |} : ldel{nil; 'p} <--> nil
interactive_rw ldel_cons {| reduce |} : ldel{('k, 'w) :: 't; 'p} <--> ifthenelse{beq_int{'k; 'p}; 't; ('k, 'w) :: ldel{'t; 'p}}

(* Deleting key p leaves every other key's lookup unchanged, and (keys distinct) removes p. *)
interactive lget_ldel_ne :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- beq_int{'a; 'p} = bfalse in bool } -->
   sequent { <H> >- lget{ldel{'l; 'p}; 'a} = lget{'l; 'a} in int + unit }

interactive lget_ldel_eq :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- kdist{'l} } -->
   sequent { <H> >- lget{ldel{'l; 'p}; 'p} = inr{it} in int + unit }

interactive kdist_ldel :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- kdist{'l} } -->
   sequent { <H> >- kdist{ldel{'l; 'p}} }

(* The range test as propositions: outside [p, p+n) when the test is false. *)
interactive range_f :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- band{le_bool{'p; 'x}; lt_bool{'x; 'p +@ 'n}} = bfalse in bool } -->
   sequent { <H> >- 'x < 'p or 'p +@ 'n <= 'x }

(* Inside [p, p+n), the range test is true. *)
interactive range_t :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 'p <= 'x } -->
   sequent { <H> >- 'x < 'p +@ 'n } -->
   sequent { <H> >- band{le_bool{'p; 'x}; lt_bool{'x; 'p +@ 'n}} = btrue in bool }

(* The range test true means inside [p, p+n). *)
interactive range_tt :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- band{le_bool{'p; 'x}; lt_bool{'x; 'p +@ 'n}} = btrue in bool } -->
   sequent { <H> >- 'p <= 'x & 'x < 'p +@ 'n }

interactive beq_ne :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- beq_int{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- "not"{'a = 'b in int} }

(* A key found after deleting p was there before (keys distinct). *)
interactive ldel_lget 'p :
   [wf] sequent { <H> >- 'l in Heap } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'm in int } -->
   sequent { <H> >- kdist{'l} } -->
   sequent { <H> >- lget{ldel{'l; 'p}; 'q} = inl{'m} in int + unit } -->
   sequent { <H> >- lget{'l; 'q} = inl{'m} in int + unit }

(* THE free OPERATION keeps store_ok (its region and that region's cells are removed together). *)
interactive st_free_ok 'p 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_free{'p; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }
