(*
 * O95 VIR L5, the MetaPRL arm: the static semantics |-5 of L1' (DECLARATIONS-L5 G3 + A1).  A NEW total checker
 * tc5m{m; n; dl; t}: every L2 clause of virl2_typing's tc2m re-stated (no virl1_* .. virl4_* file is edited), plus:
 *    e_retl{a; ds}                     ds are capability variables whose names are EXACTLY Delta (as a set: same length,
 *                                      each in Delta, no repeat); a cap-free, its type the result
 *    e_call1{t2; f; a; c1; x, y1. e}   f : arrow5{t1; 1; t2'}, a : t1, t2' = t2 cap-free; c1's name in Delta, removed;
 *                                      x : t2 (a_tvar), y1 a fresh name n; counter n+1
 *    e_call2{...; c1; c2; x, y1, y2. e} the same with two DISTINCT names, fresh n, n+1; counter n+2
 *    lam1 / lam2 / fix1 / fix2          cap-free t1, t2; the body at Delta = the k fresh names (n ..), its type t2;
 *                                      the fix's self variable is a_tvar at the annotated arrow; type arrow5{t1; venc{k}; t2}
 * Types: L2's plus ty_arrow5.  ty_eq5 is ty_eq2 with arrow5 (k compared by vdec), recursive; no_cap5 lets arrow5 through
 * when its ends are cap-free.  ty_arrow and ty_arrow5{..; 0; ..} are different types (no k = 0 former exists, A1).
 * A3: e_retl is typed ty_lent{t; |ds|} (internal; not in l5src_ops); a lam_k / fix_k body must have type ty_lent{t2; k},
 * so a body that drops a lent capability (l5n1) or ends with a plain ret (l5n4) is rejected; L2's let refuses a ty_lent e1.
 * The order of a lending return's ds against the lent positions is a fact of the logic (L5-E1 (5)): store renames a
 * capability, so no type can track which name descends from which lent position.
 *)
extends Virl5_sig
extends Virl2_typing

open Basic_tactics

define unfold_ty_eq5 : ty_eq5{'t1; 't2} <-->
   fix{q. lambda{t1. lambda{t2. dest_bterm{'t1; l1, r1. bfalse; d1, o1, s1.
      dest_bterm{'t2; l2, r2. bfalse; d2, o2, s2.
         ifthenelse{is_same_op{'o1; int_op}; is_same_op{'o2; int_op};
         ifthenelse{is_same_op{'o1; bool_op}; is_same_op{'o2; bool_op};
         ifthenelse{is_same_op{'o1; unit_op}; is_same_op{'o2; unit_op};
         ifthenelse{is_same_op{'o1; cap_op}; is_same_op{'o2; cap_op};
         ifthenelse{is_same_op{'o1; arrow_op};
            band{is_same_op{'o2; arrow_op}; band{'q hd{'s1} hd{'s2}; 'q hd{tl{'s1}} hd{tl{'s2}}}};
         ifthenelse{is_same_op{'o1; arrow5_op};
            band{is_same_op{'o2; arrow5_op}; band{'q hd{'s1} hd{'s2};
               band{beq_int{vdec{hd{tl{'s1}}}; vdec{hd{tl{'s2}}}}; 'q hd{tl{tl{'s1}}} hd{tl{tl{'s2}}}}}};
         ifthenelse{is_same_op{'o1; lent_op};
            band{is_same_op{'o2; lent_op}; band{'q hd{'s1} hd{'s2}; beq_int{vdec{hd{tl{'s1}}}; vdec{hd{tl{'s2}}}}}};
         bfalse}}}}}}}}}}}} 't1 't2

(* cap occurs nowhere in a type (an annotated arrow carries capabilities only by its count). *)
define unfold_no_cap5 : no_cap5{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{bor{is_same_op{'o; int_op}; bor{is_same_op{'o; bool_op}; is_same_op{'o; unit_op}}}; btrue;
      ifthenelse{is_same_op{'o; arrow_op}; band{'q hd{'s}; 'q hd{tl{'s}}};
      ifthenelse{is_same_op{'o; arrow5_op}; band{'q hd{'s}; 'q hd{tl{tl{'s}}}}; bfalse}}}}}} 't

(* L2's application: a plain arrow only. *)
define unfold_tc_arrow5 : tc_arrow5{'tfun; 'targ} <-->
   dest_bterm{'tfun; l2, r2. inr{it}; d2, o2, s2.
      ifthenelse{band{is_same_op{'o2; arrow_op}; ty_eq5{hd{'s2}; 'targ}}; inl{hd{tl{'s2}}}; inr{it}}}

(* A call at k lent capabilities: an annotated arrow whose count is k. *)
define unfold_tc_arrow5k : tc_arrow5k{'tfun; 'k; 'targ} <-->
   dest_bterm{'tfun; l2, r2. inr{it}; d2, o2, s2.
      ifthenelse{band{is_same_op{'o2; arrow5_op}; band{beq_int{vdec{hd{tl{'s2}}}; 'k}; ty_eq5{hd{'s2}; 'targ}}};
         inl{hd{tl{tl{'s2}}}}; inr{it}}}

(* The capability names of a list of atoms (inr if one is not a capability variable); sub-list and no-repeat tests. *)
(* Is a type the lending return's (A3)? *)
define unfold_is_lent : is_lent{'t} <--> dest_bterm{'t; l, r. bfalse; d, o, s. is_same_op{'o; lent_op}}

define unfold_cnames : cnames{'xs} <-->
   list_ind{'xs; inl{nil}; h, t, r. decide{cvar_name{'h}; k. decide{'r; ks. inl{'k :: 'ks}; x. inr{it}}; x. inr{it}}}
define unfold_lsub : lsub{'ks; 'l} <--> list_ind{'ks; btrue; h, t, r. band{lmem{'h; 'l}; 'r}}
define unfold_nodup : nodup{'ks} <--> list_ind{'ks; btrue; h, t, r. band{bnot{lmem{'h; 't}}; 'r}}

define unfold_tc5m : tc5m{'m; 'n; 'dl; 't} <-->
   fix{c. lambda{m. lambda{n. lambda{dl. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
   ifthenelse{'m;
      (* expressions *)
      ifthenelse{is_same_op{'op; ret_op};
         decide{cvar_name{hd{'st}};
            k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
            x. ifthenelse{beq_int{length{'dl}; 0}; 'c bfalse 'n nil hd{'st}; inr{it}}};
      ifthenelse{is_same_op{'op; let_op};
         decide{'c btrue ('n +@ 1) lfilt{hd{tl{'st}}; 'dl} hd{tl{'st}}; t1.
            ifthenelse{band{ty_eq5{'t1; hd{'st}}; bnot{is_lent{'t1}}};
               ifthenelse{ty_eq5{'t1; ty_cap};
                  'c btrue ('n +@ 1) append{lfiltn{hd{tl{'st}}; 'dl}; 'n :: nil} subst{hd{tl{tl{'st}}}; a_cvar{'n}};
                  'c btrue ('n +@ 1) lfiltn{hd{tl{'st}}; 'dl} subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}};
               inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; retl_op};
         decide{argl{hd{tl{'st}}}; xs. decide{cnames{'xs}; ks.
            ifthenelse{band{beq_int{length{'ks}; length{'dl}}; band{lsub{'ks; 'dl}; nodup{'ks}}};
               decide{'c bfalse 'n nil hd{'st}; tv. ifthenelse{no_cap5{'tv}; inl{ty_lent{'tv; venc{length{'ks}}}}; inr{it}}; x. inr{it}};
               inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; call1_op};
         ifthenelse{no_cap5{hd{'st}};
         decide{cvar_name{hd{tl{tl{tl{'st}}}}}; k. ifthenelse{lmem{'k; 'dl};
            decide{'c bfalse 'n nil hd{tl{'st}}; tf. decide{'c bfalse 'n nil hd{tl{tl{'st}}}; tv.
            decide{tc_arrow5k{'tf; 1; 'tv}; tr. ifthenelse{ty_eq5{'tr; hd{'st}};
               'c btrue ('n +@ 1) append{lrem{'k; 'dl}; 'n :: nil}
                  subst{subst{hd{tl{tl{tl{tl{'st}}}}}; a_tvar{hd{'st}}}; a_cvar{'n}};
               inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}};
      ifthenelse{is_same_op{'op; call2_op};
         ifthenelse{no_cap5{hd{'st}};
         decide{cvar_name{hd{tl{tl{tl{'st}}}}}; k1. decide{cvar_name{hd{tl{tl{tl{tl{'st}}}}}}; k2.
         ifthenelse{band{lmem{'k1; 'dl}; band{lmem{'k2; 'dl}; bnot{beq_int{'k1; 'k2}}}};
            decide{'c bfalse 'n nil hd{tl{'st}}; tf. decide{'c bfalse 'n nil hd{tl{tl{'st}}}; tv.
            decide{tc_arrow5k{'tf; 2; 'tv}; tr. ifthenelse{ty_eq5{'tr; hd{'st}};
               'c btrue ('n +@ 2) append{lrem{'k2; lrem{'k1; 'dl}}; 'n :: ('n +@ 1) :: nil}
                  subst{subst{subst{hd{tl{tl{tl{tl{tl{'st}}}}}}; a_tvar{hd{'st}}}; a_cvar{'n}}; a_cvar{'n +@ 1}};
               inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}}; x. inr{it}};
         inr{it}};
      ifthenelse{is_same_op{'op; app_op};
         ifthenelse{beq_int{length{'dl}; 0};
            decide{'c bfalse 'n nil hd{'st}; tfun. decide{'c bfalse 'n nil hd{tl{'st}}; targ.
               tc_arrow5{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{'c bfalse 'n nil hd{'st}; tb. decide{'c btrue 'n 'dl hd{tl{'st}}; t1. decide{'c btrue 'n 'dl hd{tl{tl{'st}}}; t2.
            ifthenelse{band{ty_eq5{'tb; ty_bool}; ty_eq5{'t1; 't2}}; inl{'t1}; inr{it}};
            x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
         decide{argl{hd{tl{tl{'st}}}}; xs.
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq5{hd{'st}; ty_cap}};
               decide{'c bfalse 'n nil hd{'xs}; targ0. ifthenelse{ty_eq5{'targ0; ty_int};
                  'c btrue ('n +@ 1) append{'dl; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq5{hd{'st}; ty_int}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. ifthenelse{ty_eq5{'tidx; ty_int};
                     'c btrue ('n +@ 1) 'dl subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_int}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq5{hd{'st}; ty_cap}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. decide{'c bfalse 'n nil hd{tl{tl{'xs}}}; tval.
                     ifthenelse{band{ty_eq5{'tidx; ty_int}; ty_eq5{'tval; ty_int}};
                        'c btrue ('n +@ 1) append{lrem{'k; 'dl}; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq5{hd{'st}; ty_unit}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  'c btrue ('n +@ 1) lrem{'k; 'dl} subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_unit}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}}; x. inr{it}}};
      inr{it}}}}}}}}};
      (* atoms *)
      ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}};
      ifthenelse{is_num_op{'op}; inl{ty_int};
      ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool};
      ifthenelse{is_same_op{'op; unit_val_op}; inl{ty_unit};
      ifthenelse{is_same_op{'op; lam_op};
         ifthenelse{no_cap5{hd{'st}};
            decide{'c btrue 'n nil subst{hd{tl{'st}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{no_cap5{'t2}; inl{ty_arrow{hd{'st}; 't2}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; fix_op};
         ifthenelse{band{no_cap5{hd{'st}}; no_cap5{hd{tl{'st}}}};
            decide{'c btrue 'n nil subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{ty_eq5{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; lam1_op};
         ifthenelse{band{no_cap5{hd{'st}}; no_cap5{hd{tl{'st}}}};
            decide{'c btrue ('n +@ 1) ('n :: nil) subst{subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}; a_cvar{'n}}; tb.
               ifthenelse{ty_eq5{'tb; ty_lent{hd{tl{'st}}; venc{1}}}; inl{ty_arrow5{hd{'st}; venc{1}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; lam2_op};
         ifthenelse{band{no_cap5{hd{'st}}; no_cap5{hd{tl{'st}}}};
            decide{'c btrue ('n +@ 2) ('n :: ('n +@ 1) :: nil)
               subst{subst{subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}; a_cvar{'n}}; a_cvar{'n +@ 1}}; tb.
               ifthenelse{ty_eq5{'tb; ty_lent{hd{tl{'st}}; venc{2}}}; inl{ty_arrow5{hd{'st}; venc{2}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; fix1_op};
         ifthenelse{band{no_cap5{hd{'st}}; no_cap5{hd{tl{'st}}}};
            decide{'c btrue ('n +@ 1) ('n :: nil)
               subst{subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow5{hd{'st}; venc{1}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; a_cvar{'n}}; tb.
               ifthenelse{ty_eq5{'tb; ty_lent{hd{tl{'st}}; venc{1}}}; inl{ty_arrow5{hd{'st}; venc{1}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; fix2_op};
         ifthenelse{band{no_cap5{hd{'st}}; no_cap5{hd{tl{'st}}}};
            decide{'c btrue ('n +@ 2) ('n :: ('n +@ 1) :: nil)
               subst{subst{subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow5{hd{'st}; venc{2}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; a_cvar{'n}}; a_cvar{'n +@ 1}}; tb.
               ifthenelse{ty_eq5{'tb; ty_lent{hd{tl{'st}}; venc{2}}}; inl{ty_arrow5{hd{'st}; venc{2}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; prim_op};
         dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1.
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{'c bfalse 'n nil hd{'as1}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{'c bfalse 'n nil hd{'as2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}};
      inr{it}}}}}}}}}}}}}}}}}}} 'm 'n 'dl 't


define unfold_tc5 : tc5{'n; 'dl; 'e} <--> tc5m{btrue; 'n; 'dl; 'e}

(* ty_eq5 and no_cap5, one equation per pair of type forms. *)
interactive_rw ty_eq5_int_int {| reduce |} : ty_eq5{ty_int; ty_int} <--> btrue
interactive_rw ty_eq5_int_bool {| reduce |} : ty_eq5{ty_int; ty_bool} <--> bfalse
interactive_rw ty_eq5_int_unit {| reduce |} : ty_eq5{ty_int; ty_unit} <--> bfalse
interactive_rw ty_eq5_int_cap {| reduce |} : ty_eq5{ty_int; ty_cap} <--> bfalse
interactive_rw ty_eq5_int_arrow {| reduce |} : ty_eq5{ty_int; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_int_arrow5 {| reduce |} : ty_eq5{ty_int; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_bool_int {| reduce |} : ty_eq5{ty_bool; ty_int} <--> bfalse
interactive_rw ty_eq5_bool_bool {| reduce |} : ty_eq5{ty_bool; ty_bool} <--> btrue
interactive_rw ty_eq5_bool_unit {| reduce |} : ty_eq5{ty_bool; ty_unit} <--> bfalse
interactive_rw ty_eq5_bool_cap {| reduce |} : ty_eq5{ty_bool; ty_cap} <--> bfalse
interactive_rw ty_eq5_bool_arrow {| reduce |} : ty_eq5{ty_bool; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_bool_arrow5 {| reduce |} : ty_eq5{ty_bool; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_unit_int {| reduce |} : ty_eq5{ty_unit; ty_int} <--> bfalse
interactive_rw ty_eq5_unit_bool {| reduce |} : ty_eq5{ty_unit; ty_bool} <--> bfalse
interactive_rw ty_eq5_unit_unit {| reduce |} : ty_eq5{ty_unit; ty_unit} <--> btrue
interactive_rw ty_eq5_unit_cap {| reduce |} : ty_eq5{ty_unit; ty_cap} <--> bfalse
interactive_rw ty_eq5_unit_arrow {| reduce |} : ty_eq5{ty_unit; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_unit_arrow5 {| reduce |} : ty_eq5{ty_unit; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_cap_int {| reduce |} : ty_eq5{ty_cap; ty_int} <--> bfalse
interactive_rw ty_eq5_cap_bool {| reduce |} : ty_eq5{ty_cap; ty_bool} <--> bfalse
interactive_rw ty_eq5_cap_unit {| reduce |} : ty_eq5{ty_cap; ty_unit} <--> bfalse
interactive_rw ty_eq5_cap_cap {| reduce |} : ty_eq5{ty_cap; ty_cap} <--> btrue
interactive_rw ty_eq5_cap_arrow {| reduce |} : ty_eq5{ty_cap; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_cap_arrow5 {| reduce |} : ty_eq5{ty_cap; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_arrow_int {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_int} <--> bfalse
interactive_rw ty_eq5_arrow_bool {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_bool} <--> bfalse
interactive_rw ty_eq5_arrow_unit {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_unit} <--> bfalse
interactive_rw ty_eq5_arrow_cap {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_cap} <--> bfalse
interactive_rw ty_eq5_arrow_arrow {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_arrow{'c; 'd}} <--> band{ty_eq5{'a; 'c}; ty_eq5{'b; 'd}}
interactive_rw ty_eq5_arrow_arrow5 {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_arrow5_int {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_int} <--> bfalse
interactive_rw ty_eq5_arrow5_bool {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_bool} <--> bfalse
interactive_rw ty_eq5_arrow5_unit {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_unit} <--> bfalse
interactive_rw ty_eq5_arrow5_cap {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_cap} <--> bfalse
interactive_rw ty_eq5_arrow5_arrow {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_arrow5_arrow5 {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_arrow5{'c; 'j; 'd}} <--> band{ty_eq5{'a; 'c}; band{beq_int{vdec{'k}; vdec{'j}}; ty_eq5{'b; 'd}}}
interactive_rw no_cap5_int {| reduce |} : no_cap5{ty_int} <--> btrue
interactive_rw no_cap5_bool {| reduce |} : no_cap5{ty_bool} <--> btrue
interactive_rw no_cap5_unit {| reduce |} : no_cap5{ty_unit} <--> btrue
interactive_rw no_cap5_cap {| reduce |} : no_cap5{ty_cap} <--> bfalse
interactive_rw no_cap5_arrow {| reduce |} : no_cap5{ty_arrow{'a; 'b}} <--> band{no_cap5{'a}; no_cap5{'b}}
interactive_rw no_cap5_arrow5 {| reduce |} : no_cap5{ty_arrow5{'a; 'k; 'b}} <--> band{no_cap5{'a}; no_cap5{'b}}
interactive_rw ty_eq5_int_lent {| reduce |} : ty_eq5{ty_int; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_bool_lent {| reduce |} : ty_eq5{ty_bool; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_unit_lent {| reduce |} : ty_eq5{ty_unit; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_cap_lent {| reduce |} : ty_eq5{ty_cap; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_arrow_lent {| reduce |} : ty_eq5{ty_arrow{'a; 'b}; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_arrow5_lent {| reduce |} : ty_eq5{ty_arrow5{'a; 'k; 'b}; ty_lent{'c; 'j}} <--> bfalse
interactive_rw ty_eq5_lent_int {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_int} <--> bfalse
interactive_rw ty_eq5_lent_bool {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_bool} <--> bfalse
interactive_rw ty_eq5_lent_unit {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_unit} <--> bfalse
interactive_rw ty_eq5_lent_cap {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_cap} <--> bfalse
interactive_rw ty_eq5_lent_arrow {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq5_lent_arrow5 {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_arrow5{'c; 'j; 'd}} <--> bfalse
interactive_rw ty_eq5_lent_lent {| reduce |} : ty_eq5{ty_lent{'a; 'k}; ty_lent{'c; 'j}} <--> band{ty_eq5{'a; 'c}; beq_int{vdec{'k}; vdec{'j}}}
interactive_rw no_cap5_lent {| reduce |} : no_cap5{ty_lent{'a; 'k}} <--> bfalse
interactive_rw is_lent_int {| reduce |} : is_lent{ty_int} <--> bfalse
interactive_rw is_lent_bool {| reduce |} : is_lent{ty_bool} <--> bfalse
interactive_rw is_lent_unit {| reduce |} : is_lent{ty_unit} <--> bfalse
interactive_rw is_lent_cap {| reduce |} : is_lent{ty_cap} <--> bfalse
interactive_rw is_lent_arrow {| reduce |} : is_lent{ty_arrow{'a; 'b}} <--> bfalse
interactive_rw is_lent_arrow5 {| reduce |} : is_lent{ty_arrow5{'a; 'k; 'b}} <--> bfalse
interactive_rw is_lent_lent {| reduce |} : is_lent{ty_lent{'a; 'k}} <--> btrue
interactive_rw tc_arrow5_arrow {| reduce |} : tc_arrow5{ty_arrow{'a; 'b}; 't} <--> ifthenelse{ty_eq5{'a; 't}; inl{'b}; inr{it}}
interactive_rw tc_arrow5k_arrow5 {| reduce |} :
   tc_arrow5k{ty_arrow5{'a; 'j; 'b}; 'k; 't} <--> ifthenelse{band{beq_int{vdec{'j}; 'k}; ty_eq5{'a; 't}}; inl{'b}; inr{it}}
interactive_rw cnames_nil {| reduce |} : cnames{nil} <--> inl{nil}
interactive_rw cnames_cons {| reduce |} :
   cnames{'h :: 't} <--> decide{cvar_name{'h}; k. decide{cnames{'t}; ks. inl{'k :: 'ks}; x. inr{it}}; x. inr{it}}

(* tc5, one equation per form: L2's re-stated, then the new ones. *)
interactive_rw tc5_def {| reduce |} : tc5{'n; 'dl; 'e} <--> tc5m{btrue; 'n; 'dl; 'e}

interactive_rw tc5_ret {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_ret{'a}} <-->
   decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc5m{bfalse; 'n; nil; 'a}; inr{it}}}

interactive_rw tc5_let {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_let{'ty; 'e1; x. 'e2['x]}} <-->
   decide{tc5m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{band{ty_eq5{'t1; 'ty}; bnot{is_lent{'t1}}};
         ifthenelse{ty_eq5{'t1; ty_cap};
            tc5m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{bind{x. 'e2['x]}; a_cvar{'n}}};
            tc5m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{bind{x. 'e2['x]}; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}}

interactive_rw tc5_app {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_app{'a1; 'a2}} <-->
   ifthenelse{beq_int{length{'dl}; 0};
      decide{tc5m{bfalse; 'n; nil; 'a1}; tfun. decide{tc5m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow5{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc5_if {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_if{'a; 'e1; 'e2}} <-->
   decide{tc5m{bfalse; 'n; nil; 'a}; tb. decide{tc5m{btrue; 'n; 'dl; 'e1}; t1. decide{tc5m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq5{'tb; ty_bool}; ty_eq5{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw tc5_alloc {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_eff{'ty; alloc_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq5{'ty; ty_cap}};
         decide{tc5m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq5{'targ0; ty_int};
            tc5m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc5_load {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_eff{'ty; load_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq5{'ty; ty_int}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc5m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq5{'tidx; ty_int};
               tc5m{btrue; 'n +@ 1; 'dl; subst{bind{x. 'e['x]}; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc5_store {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_eff{'ty; store_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq5{'ty; ty_cap}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc5m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc5m{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
               ifthenelse{band{ty_eq5{'tidx; ty_int}; ty_eq5{'tval; ty_int}};
                  tc5m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}};
               x. inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc5_free {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_eff{'ty; free_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq5{'ty; ty_unit}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            tc5m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{bind{x. 'e['x]}; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc5_tvar {| reduce |} : tc5m{bfalse; 'n; 'dl; a_tvar{'ty}} <--> inl{'ty}
interactive_rw tc5_num_z {| reduce |} : tc5m{bfalse; 'n; 'dl; num_z} <--> inl{ty_int}
interactive_rw tc5_num_b0 {| reduce |} : tc5m{bfalse; 'n; 'dl; num_b0{'m}} <--> inl{ty_int}
interactive_rw tc5_num_b1 {| reduce |} : tc5m{bfalse; 'n; 'dl; num_b1{'m}} <--> inl{ty_int}
interactive_rw tc5_num_neg {| reduce |} : tc5m{bfalse; 'n; 'dl; num_neg{'m}} <--> inl{ty_int}
interactive_rw tc5_true {| reduce |} : tc5m{bfalse; 'n; 'dl; a_true} <--> inl{ty_bool}
interactive_rw tc5_false {| reduce |} : tc5m{bfalse; 'n; 'dl; a_false} <--> inl{ty_bool}
interactive_rw tc5_unit {| reduce |} : tc5m{bfalse; 'n; 'dl; a_unit} <--> inl{ty_unit}
interactive_rw tc5_cvar {| reduce |} : tc5m{bfalse; 'n; 'dl; a_cvar{'k}} <--> inr{it}
interactive_rw tc5_lam {| reduce |} :
   tc5m{bfalse; 'n; 'dl; a_lam{'ty; x. 'e['x]}} <-->
   ifthenelse{no_cap5{'ty};
      decide{tc5m{btrue; 'n; nil; subst{bind{x. 'e['x]}; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap5{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc5_fix {| reduce |} :
   tc5m{bfalse; 'n; 'dl; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <-->
   ifthenelse{band{no_cap5{'ty1}; no_cap5{'ty2}};
      decide{tc5m{btrue; 'n; nil; subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq5{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc5_prim2 {| reduce |} :
   ('p in Operator) -->
   tc5m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}} <-->
   decide{tc5m{bfalse; 'n; nil; 'a1}; t1. decide{tc5m{bfalse; 'n; nil; 'a2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; x. inr{it}}
interactive_rw tc5_prim1 {| reduce |} :
   ('p in Operator) -->
   tc5m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_nil}}} <-->
   decide{tc5m{bfalse; 'n; nil; 'a1}; t1. pty1{'p; 't1}; x. inr{it}}


interactive_rw tc5_retl {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_retl{'a; 'ds}} <-->
   decide{argl{'ds}; xs. decide{cnames{'xs}; ks.
      ifthenelse{band{beq_int{length{'ks}; length{'dl}}; band{lsub{'ks; 'dl}; nodup{'ks}}};
         decide{tc5m{bfalse; 'n; nil; 'a}; tv. ifthenelse{no_cap5{'tv}; inl{ty_lent{'tv; venc{length{'ks}}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw tc5_call1 {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_call1{'t2; 'f; 'a; 'c1; x, y1. 'e['x; 'y1]}} <-->
   ifthenelse{no_cap5{'t2};
   decide{cvar_name{'c1}; k. ifthenelse{lmem{'k; 'dl};
      decide{tc5m{bfalse; 'n; nil; 'f}; tf. decide{tc5m{bfalse; 'n; nil; 'a}; tv.
      decide{tc_arrow5k{'tf; 1; 'tv}; tr. ifthenelse{ty_eq5{'tr; 't2};
         tc5m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{subst{bind{x. bind{y1. 'e['x; 'y1]}}; a_tvar{'t2}}; a_cvar{'n}}};
         inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
      inr{it}}; x. inr{it}};
   inr{it}}

interactive_rw tc5_call2 {| reduce |} :
   tc5m{btrue; 'n; 'dl; e_call2{'t2; 'f; 'a; 'c1; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}} <-->
   ifthenelse{no_cap5{'t2};
   decide{cvar_name{'c1}; k1. decide{cvar_name{'c2}; k2.
   ifthenelse{band{lmem{'k1; 'dl}; band{lmem{'k2; 'dl}; bnot{beq_int{'k1; 'k2}}}};
      decide{tc5m{bfalse; 'n; nil; 'f}; tf. decide{tc5m{bfalse; 'n; nil; 'a}; tv.
      decide{tc_arrow5k{'tf; 2; 'tv}; tr. ifthenelse{ty_eq5{'tr; 't2};
         tc5m{btrue; 'n +@ 2; append{lrem{'k2; lrem{'k1; 'dl}}; 'n :: ('n +@ 1) :: nil};
            subst{subst{subst{bind{x. bind{y1. bind{y2. 'e['x; 'y1; 'y2]}}}; a_tvar{'t2}}; a_cvar{'n}}; a_cvar{'n +@ 1}}};
         inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
      inr{it}}; x. inr{it}}; x. inr{it}};
   inr{it}}

interactive_rw tc5_lam1 {| reduce |} :
   tc5m{bfalse; 'n; 'dl; e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]}} <-->
   ifthenelse{band{no_cap5{'t1}; no_cap5{'t2}};
      decide{tc5m{btrue; 'n +@ 1; 'n :: nil; subst{subst{bind{x. bind{d1. 'e['x; 'd1]}}; a_tvar{'t1}}; a_cvar{'n}}}; tb.
         ifthenelse{ty_eq5{'tb; ty_lent{'t2; venc{1}}}; inl{ty_arrow5{'t1; venc{1}; 't2}}; inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc5_lam2 {| reduce |} :
   tc5m{bfalse; 'n; 'dl; e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]}} <-->
   ifthenelse{band{no_cap5{'t1}; no_cap5{'t2}};
      decide{tc5m{btrue; 'n +@ 2; 'n :: ('n +@ 1) :: nil;
            subst{subst{subst{bind{x. bind{d1. bind{d2. 'e['x; 'd1; 'd2]}}}; a_tvar{'t1}}; a_cvar{'n}}; a_cvar{'n +@ 1}}}; tb.
         ifthenelse{ty_eq5{'tb; ty_lent{'t2; venc{2}}}; inl{ty_arrow5{'t1; venc{2}; 't2}}; inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc5_fix1 {| reduce |} :
   tc5m{bfalse; 'n; 'dl; e_fix1{'t1; 't2; f, x, d1. 'e['f; 'x; 'd1]}} <-->
   ifthenelse{band{no_cap5{'t1}; no_cap5{'t2}};
      decide{tc5m{btrue; 'n +@ 1; 'n :: nil;
            subst{subst{subst{bind{f. bind{x. bind{d1. 'e['f; 'x; 'd1]}}}; a_tvar{ty_arrow5{'t1; venc{1}; 't2}}}; a_tvar{'t1}}; a_cvar{'n}}}; tb.
         ifthenelse{ty_eq5{'tb; ty_lent{'t2; venc{1}}}; inl{ty_arrow5{'t1; venc{1}; 't2}}; inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc5_fix2 {| reduce |} :
   tc5m{bfalse; 'n; 'dl; e_fix2{'t1; 't2; f, x, d1, d2. 'e['f; 'x; 'd1; 'd2]}} <-->
   ifthenelse{band{no_cap5{'t1}; no_cap5{'t2}};
      decide{tc5m{btrue; 'n +@ 2; 'n :: ('n +@ 1) :: nil;
            subst{subst{subst{subst{bind{f. bind{x. bind{d1. bind{d2. 'e['f; 'x; 'd1; 'd2]}}}}; a_tvar{ty_arrow5{'t1; venc{2}; 't2}}}; a_tvar{'t1}}; a_cvar{'n}}; a_cvar{'n +@ 1}}}; tb.
         ifthenelse{ty_eq5{'tb; ty_lent{'t2; venc{2}}}; inl{ty_arrow5{'t1; venc{2}; 't2}}; inr{it}}; x. inr{it}}; inr{it}}

(* Typing tests.
 *    l5f1  lam1 (i : int) [d]. d2 <- store(d, i, 7); retl () [d2]               typed arrow5{int; 1; unit}
 *    l5p1  c <- alloc(1); x, c2 <= call1 l5f1 0 [c]; free c2; ret 0             typed int
 *    l5n1  lam1 (i : int) [d]. u <- free(d); retl () []                         REJECTED (a lent capability is not returned)
 *    l5n2  c <- alloc(1); u <- free(c); x, c2 <= call1 l5f1 0 [c]; ret 0        REJECTED (c is not in Delta)
 *    l5n3  c <- alloc(1); x, c2 <= call1 l5f1 0 [c]; ret 0                      REJECTED (c2 leaks)
 *    l5n4  lam1 (i : int) [d]. u <- free(d); ret ()                              REJECTED (plain ret: not ty_lent, A3) *)
define unfold_l5f1 : l5f1 <-->
   e_lam1{ty_int; ty_unit; i, d.
      e_eff{ty_cap; store_op; args_cons{'d; args_cons{'i; args_cons{lit7; args_nil}}}; d2. e_retl{a_unit; args_cons{'d2; args_nil}}}}
define unfold_l5p1 : l5p1 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_call1{ty_unit; l5f1; lit0; 'c; x, c2.
   e_eff{ty_unit; free_op; args_cons{'c2; args_nil}; u. e_ret{lit0}}}}
define unfold_l5n1 : l5n1 <-->
   e_lam1{ty_int; ty_unit; i, d. e_eff{ty_unit; free_op; args_cons{'d; args_nil}; u. e_retl{a_unit; args_nil}}}
define unfold_l5n4 : l5n4 <-->
   e_lam1{ty_int; ty_unit; i, d. e_eff{ty_unit; free_op; args_cons{'d; args_nil}; u. e_ret{a_unit}}}
define unfold_l5n2 : l5n2 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_unit; free_op; args_cons{'c; args_nil}; u.
   e_call1{ty_unit; l5f1; lit0; 'c; x, c2. e_ret{lit0}}}}
define unfold_l5n3 : l5n3 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_call1{ty_unit; l5f1; lit0; 'c; x, c2. e_ret{lit0}}}

interactive_rw l5f1_ty : tc5m{bfalse; 0; nil; l5f1} <--> inl{ty_arrow5{ty_int; venc{1}; ty_unit}}
interactive_rw l5p1_ty : tc5{0; nil; l5p1} <--> inl{ty_int}
interactive_rw l5n1_ty : tc5m{bfalse; 0; nil; l5n1} <--> inr{it}
interactive_rw l5n2_ty : tc5{0; nil; l5n2} <--> inr{it}
interactive_rw l5n3_ty : tc5{0; nil; l5n3} <--> inr{it}
interactive_rw l5n4_ty : tc5m{bfalse; 0; nil; l5n4} <--> inr{it}
