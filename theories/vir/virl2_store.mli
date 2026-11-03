(* O95 VIR L2, the MetaPRL arm: stores and the four region operations. *)
extends Virl2_sig
extends Itt_nat
extends Itt_int_ext
extends Itt_list2

declare Heap
declare Store
declare st_h{'s}
declare st_r{'s}
declare lget{'l; 'a}
declare lset{'l; 'a; 'v}
declare ldel{'l; 'a}
declare hfree{'h; 'p; 'n}
declare rend{'r}
declare zeros{'p; 'n}
declare inb{'s; 'p; 'i}
declare st_alloc{'n; 's}
declare st_load{'p; 'i; 's}
declare st_store{'p; 'i; 'v; 's}
declare st_free{'p; 's}
declare kdist{'l}
declare store_ok{'s}
declare ljoin{'l; 'l1; 'l2}
declare st_eq{'s1; 's2}
declare st_union{'s; 's1; 's2}
