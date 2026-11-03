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
