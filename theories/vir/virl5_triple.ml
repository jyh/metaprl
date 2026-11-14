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
extends Virl5_tot
extends Virl2_triple

open Basic_tactics

define unfold_triple5 : triple5{'P; 'e; 'Q} <-->
   (all sf: Store. all s: Store. all s0: Store.
      (holds{'P; 's} => st_union{'s0; 's; 'sf} => store_ok{'s0} =>
         ((all c: BTerm{0} * Store. (reach5{('e, 's0); 'c} => "not"{is_fault5{'c} = btrue in bool})) &
          (all c: BTerm{0} * Store. (reach5{('e, 's0); 'c} => is_terminal{fst{'c}} = btrue in bool =>
             exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{retv{fst{'c}}; w. holds{'Q 'w; 's1}; x. void}))))))

(* triple5 is a type on an assertion, a closed expression and a post-condition (virl2_triple's triple_wf). *)
interactive triple5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple5{'P; 'e; 'Q} Type }

(* Regions with contents. *)
define unfold_cellsv : cellsv{'p; 'n; 'f} <--> ind{'n; emp; k, r. star{pto{'p +@ ('k -@ 1); 'f ('k -@ 1)}; 'r}}
define unfold_regionv : regionv{'p; 'n; 'f} <--> star{cellsv{'p; 'n; 'f}; rpiece{'p; 'n}}

(* f with offsets lo .. lo+n-1 replaced by g. *)
define unfold_updr : updr{'f; 'lo; 'n; k. 'g['k]} <-->
   lambda{k. ifthenelse{band{le_bool{'lo; 'k}; lt_bool{'k; 'lo +@ 'n}}; 'g['k]; 'f 'k}}

(* The forward self-copy after t element steps: step k writes offset j+k-1 from offset i+k-1 of the region AT THAT STEP. *)
define unfold_selfcp : selfcp{'f; 'i; 'j; 't} <-->
   ind{'t; 'f; k, r. lambda{q. ifthenelse{beq_int{'q; 'j +@ ('k -@ 1)}; 'r ('i +@ ('k -@ 1)); 'r 'q}}}

(* 2^s for s >= 0 (by ind; the arm's own, since itt_int_ext's div/rem are unproved), and bits with a NON-NEGATIVE remainder:
   b is bit s of x iff x = h * 2^(s+1) + b * 2^s + l with 0 <= l < 2^s (any x, so no content premise). *)
define unfold_pow2s : pow2s{'s} <--> ind{'s; 1; k, r. 2 *@ 'r}
define unfold_isbit : isbit{'x; 's; 'b} <-->
   (('b = 0 in int or 'b = 1 in int) &
    exst h: int. exst l: int. ('x = ('h *@ pow2s{'s +@ 1}) +@ (('b *@ pow2s{'s}) +@ 'l) in int & 0 <= 'l & 'l < pow2s{'s}))
(* bit q of the region: bit (q mod 8) of cell q div 8, both read relationally. *)
define unfold_cellbit : cellbit{'f; 'q; 'b} <-->
   exst a: int. exst s: int. ('q = (8 *@ 'a) +@ 's in int & 0 <= 's & 's < 8 & isbit{'f 'a; 's; 'b})

(* fill(p; i, n, v): p[i+t] = v for t < n, others unchanged. *)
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
      lambda{rv. star{regionv{'p; 'R; updr{'f; 'i; 'n; k. 'v}}; pure{'rv = capv{'p} in BTerm{0}}}}} }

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
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{exst r: int. ('rv = venc{'r} in BTerm{0} & 0 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r => "not"{('f ('i +@ 't)) = 'v in int})) & ('r < 'n => ('f ('i +@ 'r)) = 'v in int))}}}} }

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
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{'rv = capv{'p} in BTerm{0}}}}} }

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
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{exst r: int. ('rv = venc{'r} in BTerm{0} & (('r = 0 in int & (all t: int. (0 <= 't => 't < 'n => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int))) or (1 <= 'r & 'r <= 'n & (all t: int. (0 <= 't => 't < 'r -@ 1 => ('fa ('i +@ 't)) = ('fb ('j +@ 't)) in int)) & "not"{('fa ('i +@ ('r -@ 1))) = ('fb ('j +@ ('r -@ 1))) in int})))}}}} }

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
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{'rv = capv{'a} in BTerm{0}}}}} }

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
      lambda{rv. star{star{regionv{'a; 'Ra; 'fa}; regionv{'b; 'Rb; 'fb}}; pure{'rv = capv{'b} in BTerm{0}}}}} }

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
      lambda{rv. star{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}; pure{'rv = capv{'src} in BTerm{0}}}}} }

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
      lambda{rv. star{star{regionv{'src; 'Rs; 'fs}; regionv{'dst; 'Rd; updr{'fd; 'j; 'n; k. 'fs ('i +@ ('k -@ 'j))}}}; pure{'rv = capv{'dst} in BTerm{0}}}}} }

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
      lambda{rv. star{regionv{'p; 'R; selfcp{'f; 'i; 'j; 'n}}; pure{'rv = capv{'p} in BTerm{0}}}}} }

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
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{exst r: int. ('rv = venc{'r} in BTerm{0} & 0 <= 'r & 'r < pow2s{'w} & (all t: int. (0 <= 't => 't < 'w => exst b: int. (cellbit{'f; 'pos +@ 't; 'b} & isbit{'r; 't; 'b}))))}}}} }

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
      lambda{rv. star{regionv{'p; 'R; 'f}; pure{'rv = capv{'p} in BTerm{0}}}}} }
