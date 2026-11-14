(*
 * O95 VIR L5, the MetaPRL arm: the routines of G5 (LV7) as closed ⊢₅ terms, each typed by tc5m (one test per routine).
 * Every routine is curried over its ints, with the capabilities lent at the LAST arrow only (L2 has no product type, D7):
 * plain lams capture the leading ints, a lam1 / lam2 takes the last int and the lent capabilities, and calls ONE loop,
 * a fix1 / fix2 over a counter t from 0, which returns the capabilities by retl at every exit.  The triples are stated in
 * virl5_triple, BEFORE any proof.
 *)
extends Virl5_typing
extends Virl2_sems

open Basic_tactics

(* i + t, the loop's cell index. *)
define unfold_l5ix : l5ix{'i; 't} <--> a_prim2{add_op; 'i; 't}

(* fill(p; i, n, v) : int → int → int →[1] unit.  p[i + t] := v for t < n. *)
define unfold_l5_fill_loop : l5_fill_loop{'i; 'n; 'v} <-->
   e_fix1{ty_int; ty_unit; g, t, d.
      e_if{a_prim2{lt_op; 't; 'n};
         e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_cons{'v; args_nil}}}; d2.
            e_call1{ty_unit; 'g; a_prim2{add_op; 't; lit1}; 'd2; x, d3. e_retl{'x; args_cons{'d3; args_nil}}}};
         e_retl{a_unit; args_cons{'d; args_nil}}}}

define unfold_l5_fill : l5_fill <-->
   a_lam{ty_int; i. e_ret{a_lam{ty_int; n. e_ret{
      e_lam1{ty_int; ty_unit; v, d.
         e_call1{ty_unit; l5_fill_loop{'i; 'n; 'v}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}

(* scan(p; i, n, v) : int → int → int →[1] int.  The least t < n with p[i + t] = v, else n. *)
define unfold_l5_scan_loop : l5_scan_loop{'i; 'n; 'v} <-->
   e_fix1{ty_int; ty_int; g, t, d.
      e_if{a_prim2{lt_op; 't; 'n};
         e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; w.
            e_if{a_prim2{eq_op; 'w; 'v};
               e_retl{'t; args_cons{'d; args_nil}};
               e_call1{ty_int; 'g; a_prim2{add_op; 't; lit1}; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}};
         e_retl{'t; args_cons{'d; args_nil}}}}

define unfold_l5_scan : l5_scan <-->
   a_lam{ty_int; i. e_ret{a_lam{ty_int; n. e_ret{
      e_lam1{ty_int; ty_int; v, d.
         e_call1{ty_int; l5_scan_loop{'i; 'n; 'v}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}

(* compare(a, b; i, j, n) : int → int → int →[2] int.  0 if a[i + t] = b[j + t] for all t < n, else 1 + the least such t
   where they differ. *)
define unfold_l5_compare_loop : l5_compare_loop{'i; 'j; 'n} <-->
   e_fix2{ty_int; ty_int; g, t, d1, d2.
      e_if{a_prim2{lt_op; 't; 'n};
         e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x1.
         e_eff{ty_int; load_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_nil}}; x2.
            e_if{a_prim2{eq_op; 'x1; 'x2};
               e_call2{ty_int; 'g; a_prim2{add_op; 't; lit1}; 'd1; 'd2; r, y1, y2.
                  e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}};
               e_retl{a_prim2{add_op; 't; lit1}; args_cons{'d1; args_cons{'d2; args_nil}}}}}};
         e_retl{lit0; args_cons{'d1; args_cons{'d2; args_nil}}}}}

define unfold_l5_compare : l5_compare <-->
   a_lam{ty_int; i. e_ret{a_lam{ty_int; j. e_ret{
      e_lam2{ty_int; ty_int; n, d1, d2.
         e_call2{ty_int; l5_compare_loop{'i; 'j; 'n}; lit0; 'd1; 'd2; r, y1, y2.
            e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}}}}}}

(* copy(src, dst; i, j, n) : int → int → int →[2] unit.  dst[j + t] := src[i + t] for t < n (src ≠ dst by the triple). *)
define unfold_l5_copy_loop : l5_copy_loop{'i; 'j; 'n} <-->
   e_fix2{ty_int; ty_unit; g, t, d1, d2.
      e_if{a_prim2{lt_op; 't; 'n};
         e_eff{ty_int; load_op; args_cons{'d1; args_cons{l5ix{'i; 't}; args_nil}}; x.
         e_eff{ty_cap; store_op; args_cons{'d2; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d3.
            e_call2{ty_unit; 'g; a_prim2{add_op; 't; lit1}; 'd1; 'd3; r, y1, y2.
               e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}}};
         e_retl{a_unit; args_cons{'d1; args_cons{'d2; args_nil}}}}}

define unfold_l5_copy : l5_copy <-->
   a_lam{ty_int; i. e_ret{a_lam{ty_int; j. e_ret{
      e_lam2{ty_int; ty_unit; n, d1, d2.
         e_call2{ty_unit; l5_copy_loop{'i; 'j; 'n}; lit0; 'd1; 'd2; r, y1, y2.
            e_retl{'r; args_cons{'y1; args_cons{'y2; args_nil}}}}}}}}}

(* copy_self(p; i, j, n) : int → int → int →[1] unit.  Forward, element by element: p[j + t] := p[i + t] for t = 0, 1, ... *)
define unfold_l5_copy_self_loop : l5_copy_self_loop{'i; 'j; 'n} <-->
   e_fix1{ty_int; ty_unit; g, t, d.
      e_if{a_prim2{lt_op; 't; 'n};
         e_eff{ty_int; load_op; args_cons{'d; args_cons{l5ix{'i; 't}; args_nil}}; x.
         e_eff{ty_cap; store_op; args_cons{'d; args_cons{l5ix{'j; 't}; args_cons{'x; args_nil}}}; d2.
            e_call1{ty_unit; 'g; a_prim2{add_op; 't; lit1}; 'd2; r, y1. e_retl{'r; args_cons{'y1; args_nil}}}}};
         e_retl{a_unit; args_cons{'d; args_nil}}}}

define unfold_l5_copy_self : l5_copy_self <-->
   a_lam{ty_int; i. e_ret{a_lam{ty_int; j. e_ret{
      e_lam1{ty_int; ty_unit; n, d.
         e_call1{ty_unit; l5_copy_self_loop{'i; 'j; 'n}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}

(* bits(p; pos, w) : int → int →[1] int, LSB-first, 8 bits a cell, bit(q) = (p[q div 8] div 2^(q mod 8)) mod 2 with floor
   division (a non-negative remainder, so a negative cell needs no premise).  L1 has no div or mod: two PURE helpers,
   called only inside a let's bound expression (checked with no capability live, so app is allowed there). *)
(* divk k x = floor(x / k) for k > 0, by counting: up from 0 when 0 <= x, down from 0 otherwise. *)
define unfold_l5_divk : l5_divk <-->
   a_lam{ty_int; k. e_ret{a_lam{ty_int; x.
      e_if{a_prim2{le_op; lit0; 'x};
         e_app{a_fix{ty_int; ty_int; f, h.
            e_if{a_prim2{le_op; a_prim2{mul_op; 'k; a_prim2{add_op; 'h; lit1}}; 'x};
               e_app{'f; a_prim2{add_op; 'h; lit1}}; e_ret{'h}}}; lit0};
         e_app{a_fix{ty_int; ty_int; f, h.
            e_if{a_prim2{le_op; a_prim2{mul_op; 'k; 'h}; 'x};
               e_ret{'h}; e_app{'f; a_prim2{sub_op; 'h; lit1}}}}; lit0}}}}}

(* pow2 t = 2^t for 0 <= t (1 for t <= 0). *)
define unfold_l5_pow2 : l5_pow2 <-->
   a_fix{ty_int; ty_int; f, t.
      e_if{a_prim2{le_op; 't; lit0}; e_ret{lit1};
         e_let{ty_int; e_app{'f; a_prim2{sub_op; 't; lit1}}; r. e_ret{a_prim2{mul_op; lit2; 'r}}}}}

(* The pure helpers as atoms: their types at any name counter, and that neither is a capability name (so the bits routine is
   typed with the helpers FOLDED; each rule is proved by unfolding the helper once). *)
interactive_rw l5_divk_tyn {| reduce |} : tc5m{bfalse; 'n; nil; l5_divk} <--> inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}}
interactive_rw l5_pow2_tyn {| reduce |} : tc5m{bfalse; 'n; nil; l5_pow2} <--> inl{ty_arrow{ty_int; ty_int}}
interactive l5_divk_closed {| intro [] |} : sequent { <H> >- l5_divk in BTerm{0} }
interactive l5_pow2_closed {| intro [] |} : sequent { <H> >- l5_pow2 in BTerm{0} }
interactive l5_divk_bterm {| intro [] |} : sequent { <H> >- l5_divk in BTerm }
interactive l5_pow2_bterm {| intro [] |} : sequent { <H> >- l5_pow2 in BTerm }
interactive_rw cvar_name_l5_divk {| reduce |} : cvar_name{l5_divk} <--> inr{it}
interactive_rw cvar_name_l5_pow2 {| reduce |} : cvar_name{l5_pow2} <--> inr{it}

(* With the operators FOLDED (the bits routine's test keeps them folded, so occ meets a named prim): P1's arities and occ. *)
interactive_rw l5_pty_add {| reduce |} : pty{add_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l5_pty_sub {| reduce |} : pty{sub_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l5_pty_mul {| reduce |} : pty{mul_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l5_pty_lt {| reduce |} : pty{lt_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw l5_pty_le {| reduce |} : pty{le_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw l5_pty_eq {| reduce |} : pty{eq_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw occ_prim_add {| reduce |} : occ{'k; a_prim{add_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_prim_sub {| reduce |} : occ{'k; a_prim{sub_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_prim_mul {| reduce |} : occ{'k; a_prim{mul_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_prim_lt {| reduce |} : occ{'k; a_prim{lt_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_prim_le {| reduce |} : occ{'k; a_prim{le_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_prim_eq {| reduce |} : occ{'k; a_prim{eq_op; 'al}} <--> bor{occ{'k; 'al}; bfalse}
interactive_rw occ_args_cons {| reduce |} : occ{'k; args_cons{'a; 'r}} <--> bor{occ{'k; 'a}; bor{occ{'k; 'r}; bfalse}}
interactive_rw occ_args_nil {| reduce |} : occ{'k; args_nil} <--> bfalse

(* The per-position helpers, closed over pos (pure; built where no capability is live): the cell index of bit pos + t, and
   the bit itself read from that cell's value x. *)
define unfold_l5_cellf : l5_cellf{'pos} <-->
   a_lam{ty_int; t. e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; lit8}; d8. e_app{'d8; a_prim2{add_op; 'pos; 't}}}}

define unfold_l5_bitf : l5_bitf{'pos} <-->
   a_lam{ty_int; t. e_ret{a_lam{ty_int; x.
      e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; lit8}; d8.
      e_let{ty_int; e_app{'d8; a_prim2{add_op; 'pos; 't}}; c.
      e_let{ty_int; e_app{l5_pow2; a_prim2{sub_op; a_prim2{add_op; 'pos; 't}; a_prim2{mul_op; lit8; 'c}}}; pb.
      e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; 'pb}; dpb.
      e_let{ty_int; e_app{'dpb; 'x}; s.
      e_let{ty_arrow{ty_int; ty_int}; e_app{l5_divk; lit2}; hv.
      e_let{ty_int; e_app{'hv; 's}; h.
         e_ret{a_prim2{sub_op; 's; a_prim2{mul_op; lit2; 'h}}}}}}}}}}}}}

(* The loop: every let's bound expression is an application of variables (so the capability filter reads small terms). *)
define unfold_l5_bits_loop : l5_bits_loop{'cellf; 'bitf; 'pw2; 'w} <-->
   e_fix1{ty_int; ty_int; g, t, d.
      e_if{a_prim2{lt_op; 't; 'w};
         e_let{ty_int; e_app{'cellf; 't}; c.
         e_eff{ty_int; load_op; args_cons{'d; args_cons{'c; args_nil}}; x.
         e_let{ty_arrow{ty_int; ty_int}; e_app{'bitf; 't}; bt.
         e_let{ty_int; e_app{'bt; 'x}; bv.
         e_let{ty_int; e_app{'pw2; 't}; pw.
            e_call1{ty_int; 'g; a_prim2{add_op; 't; lit1}; 'd; r, d1.
               e_retl{a_prim2{add_op; a_prim2{mul_op; 'bv; 'pw}; 'r}; args_cons{'d1; args_nil}}}}}}}};
         e_retl{lit0; args_cons{'d; args_nil}}}}

define unfold_l5_bits : l5_bits <-->
   a_lam{ty_int; pos.
      e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_cellf{'pos}}; cellf.
      e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}; e_ret{l5_bitf{'pos}}; bitf.
      e_let{ty_arrow{ty_int; ty_int}; e_ret{l5_pow2}; pw2.
      e_ret{e_lam1{ty_int; ty_int; w, d.
         e_call1{ty_int; l5_bits_loop{'cellf; 'bitf; 'pw2; 'w}; lit0; 'd; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}}}}}}}

(* occ on the forms a let's bound expression takes here (virl2_typing has the ret, cvar and numeral cases). *)
interactive_rw occ_app {| reduce |} : occ{'k; e_app{'a1; 'a2}} <--> bor{occ{'k; 'a1}; bor{occ{'k; 'a2}; bfalse}}
interactive_rw occ_tvar {| reduce |} : occ{'k; a_tvar{'ty}} <--> bor{occ{'k; 'ty}; bfalse}
interactive_rw occ_tyint {| reduce |} : occ{'k; ty_int} <--> bfalse
interactive_rw occ_tyarrow {| reduce |} : occ{'k; ty_arrow{'a; 'b}} <--> bor{occ{'k; 'a}; bor{occ{'k; 'b}; bfalse}}

(* A lam1 / lam2 is not a capability name (virl2_typing's cvar_name_lam, for the L5 binders; e_ret of one is an atom). *)
interactive_rw cvar_name_lam1 {| reduce |} : cvar_name{e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]}} <--> inr{it}
interactive_rw cvar_name_lam2 {| reduce |} : cvar_name{e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]}} <--> inr{it}

(* The typing tests: each routine is typed by tc5m at its declared type. *)
interactive_rw l5_fill_ty : tc5m{bfalse; 0; nil; l5_fill} <-->
   inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}}}
interactive_rw l5_scan_ty : tc5m{bfalse; 0; nil; l5_scan} <-->
   inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}}}
interactive_rw l5_compare_ty : tc5m{bfalse; 0; nil; l5_compare} <-->
   inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_int}}}}
interactive_rw l5_copy_ty : tc5m{bfalse; 0; nil; l5_copy} <-->
   inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_arrow5{ty_int; venc{2}; ty_unit}}}}
interactive_rw l5_copy_self_ty : tc5m{bfalse; 0; nil; l5_copy_self} <-->
   inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_unit}}}}
interactive_rw l5_divk_ty : tc5m{bfalse; 0; nil; l5_divk} <--> inl{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}}}
interactive_rw l5_pow2_ty : tc5m{bfalse; 0; nil; l5_pow2} <--> inl{ty_arrow{ty_int; ty_int}}
(* A bind's depth (virl5_triple's bdepth_bindk, copied here so the bits typing test can type occ's argument; row 575). *)
(* hd of the j-th tail is nth (virl5_triple's hdtl_j, copied for the same test). *)
interactive_rw lib_hdtl_1 : hd{tl{'l}} <--> nth{'l; 1}
interactive_rw lib_hdtl_2 : hd{tl{tl{'l}}} <--> nth{'l; 2}
interactive_rw lib_hdtl_3 : hd{tl{tl{tl{'l}}}} <--> nth{'l; 3}
interactive_rw lib_hdtl_4 : hd{tl{tl{tl{tl{'l}}}}} <--> nth{'l; 4}
interactive_rw lib_hdtl_5 : hd{tl{tl{tl{tl{tl{'l}}}}}} <--> nth{'l; 5}
interactive_rw lib_hdtl_6 : hd{tl{tl{tl{tl{tl{tl{'l}}}}}}} <--> nth{'l; 6}
interactive_rw lib_hdtl_7 : hd{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}} <--> nth{'l; 7}
interactive_rw lib_hdtl_8 : hd{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}} <--> nth{'l; 8}
interactive_rw lib_hdtl_9 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}} <--> nth{'l; 9}
interactive_rw lib_hdtl_10 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}} <--> nth{'l; 10}
interactive_rw lib_hdtl_11 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}} <--> nth{'l; 11}
interactive_rw lib_hdtl_12 : hd{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{tl{'l}}}}}}}}}}}}} <--> nth{'l; 12}

interactive lib_bdepth_bindk :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- 'k = bdepth{bind{'k; l. 'x}} in int }

interactive_rw l5_bits_ty : tc5m{bfalse; 0; nil; l5_bits} <--> inl{ty_arrow{ty_int; ty_arrow5{ty_int; venc{1}; ty_int}}}
