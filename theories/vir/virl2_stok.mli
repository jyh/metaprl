(* O95 VIR L2, the MetaPRL arm: the store invariant kept by the four operations (D1 operation lemmas). *)
extends Virl2_store

rule st_store_ok 'p 'i 'v 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_store{'p; 'i; 'v; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

rule st_load_ok 'p 'i 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_load{'p; 'i; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

rule st_free_ok 'p 's :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_free{'p; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

rule st_alloc_ok 'n 's :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- st_alloc{'n; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- store_ok{snd{'r}} }

rule sumc 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [main] sequent { <H>; a: 'A; 'x = inl{'a} in 'A + unit >- 'C } -->
   [main] sequent { <H>; 'x = inr{it} in 'A + unit >- 'C } -->
   sequent { <H> >- 'C }
