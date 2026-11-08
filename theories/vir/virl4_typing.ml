(*
 * O95 VIR L4, the MetaPRL arm: the static semantics |-4 (DECLARATIONS-L4 F3).  A NEW total checker
 * tc4m{m; n; dl; t}: every L2 clause of virl2_typing's tc2m re-stated (no virl2_* file is edited), plus four:
 *    let l:lock <- newlock(c, i) in e   i : int (the invariant index, F13); k = c's name in Delta; k removed; l an ordinary lock variable
 *    let d:cap <- acquire(l) in e    l : lock; d gets a fresh name added to Delta
 *    let u:unit <- release(l, c) in e  l : lock; c's name in Delta, removed
 *    par{t1; t2; e1; e2; x1, x2. e}  Delta1 = the names occurring in e1, Delta2 = those in e2; inr if a name occurs
 *                                    in both (L4-E3's N2); each side at its own Delta, its type the annotation; the
 *                                    body at the rest, plus a fresh name per cap-typed binder (n, n+1); counter n+2.
 * Types: L2's plus ty_lock.  ty_eq4 is ty_eq2 with lock, recursive through arrows; no_cap4 keeps cap (and only cap) out of
 * lam / fix types: F12 LIFTED on vir's ruling 2026-11-08 07:25 (OBJECT-L2 s4 excludes cap by name; lock is non-linear).
 * |-4 checks that newlock's index is an int and reads no invariant.
 *)
extends Virl4_tot
extends Virl2_typing

open Basic_tactics

define unfold_ty_lock : ty_lock <--> mk_term{lock_op; nil}

define unfold_ty_eq4 : ty_eq4{'t1; 't2} <-->
   fix{q. lambda{t1. lambda{t2. dest_bterm{'t1; l1, r1. bfalse; d1, o1, s1.
      dest_bterm{'t2; l2, r2. bfalse; d2, o2, s2.
         ifthenelse{is_same_op{'o1; int_op}; is_same_op{'o2; int_op};
         ifthenelse{is_same_op{'o1; bool_op}; is_same_op{'o2; bool_op};
         ifthenelse{is_same_op{'o1; unit_op}; is_same_op{'o2; unit_op};
         ifthenelse{is_same_op{'o1; cap_op}; is_same_op{'o2; cap_op};
         ifthenelse{is_same_op{'o1; lock_op}; is_same_op{'o2; lock_op};
         ifthenelse{is_same_op{'o1; arrow_op};
            band{is_same_op{'o2; arrow_op}; band{'q hd{'s1} hd{'s2}; 'q hd{tl{'s1}} hd{tl{'s2}}}};
         bfalse}}}}}}}}}}} 't1 't2

(* cap occurs nowhere in a type; lock may (vir's ruling 2026-11-08 07:25 on F12: OBJECT-L2 s4 excludes cap by name). *)
define unfold_no_cap4 : no_cap4{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{bor{is_same_op{'o; int_op}; bor{is_same_op{'o; bool_op}; bor{is_same_op{'o; unit_op}; is_same_op{'o; lock_op}}}}; btrue;
      ifthenelse{is_same_op{'o; arrow_op}; band{'q hd{'s}; 'q hd{tl{'s}}}; bfalse}}}}} 't

define unfold_tc_arrow4 : tc_arrow4{'tfun; 'targ} <-->
   dest_bterm{'tfun; l2, r2. inr{it}; d2, o2, s2.
      ifthenelse{band{is_same_op{'o2; arrow_op}; ty_eq4{hd{'s2}; 'targ}}; inl{hd{tl{'s2}}}; inr{it}}}

(* A binder's fresh name joins Delta exactly when its type is cap (never an append of nil). *)
define unfold_dl_add : dl_add{'b; 'k; 'l} <--> ifthenelse{'b; append{'l; 'k :: nil}; 'l}

define unfold_tc4m : tc4m{'m; 'n; 'dl; 't} <-->
   fix{c. lambda{m. lambda{n. lambda{dl. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
   ifthenelse{'m;
      (* expressions *)
      ifthenelse{is_same_op{'op; ret_op};
         decide{cvar_name{hd{'st}};
            k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
            x. ifthenelse{beq_int{length{'dl}; 0}; 'c bfalse 'n nil hd{'st}; inr{it}}};
      ifthenelse{is_same_op{'op; let_op};
         decide{'c btrue ('n +@ 1) lfilt{hd{tl{'st}}; 'dl} hd{tl{'st}}; t1.
            ifthenelse{ty_eq4{'t1; hd{'st}};
               ifthenelse{ty_eq4{'t1; ty_cap};
                  'c btrue ('n +@ 1) append{lfiltn{hd{tl{'st}}; 'dl}; 'n :: nil} subst{hd{tl{tl{'st}}}; a_cvar{'n}};
                  'c btrue ('n +@ 1) lfiltn{hd{tl{'st}}; 'dl} subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}};
               inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; par_op};
         ifthenelse{is_nil{lfilt{hd{tl{tl{tl{'st}}}}; lfilt{hd{tl{tl{'st}}}; 'dl}}};
         decide{'c btrue ('n +@ 2) lfilt{hd{tl{tl{'st}}}; 'dl} hd{tl{tl{'st}}}; t1.
         decide{'c btrue ('n +@ 2) lfilt{hd{tl{tl{tl{'st}}}}; 'dl} hd{tl{tl{tl{'st}}}}; t2.
            ifthenelse{band{ty_eq4{'t1; hd{'st}}; ty_eq4{'t2; hd{tl{'st}}}};
               'c btrue ('n +@ 2)
                  dl_add{ty_eq4{'t2; ty_cap}; 'n +@ 1; dl_add{ty_eq4{'t1; ty_cap}; 'n;
                     lfiltn{hd{tl{tl{tl{'st}}}}; lfiltn{hd{tl{tl{'st}}}; 'dl}}}}
                  subst{subst{hd{tl{tl{tl{tl{'st}}}}};
                     ifthenelse{ty_eq4{'t1; ty_cap}; a_cvar{'n}; a_tvar{'t1}}};
                     ifthenelse{ty_eq4{'t2; ty_cap}; a_cvar{'n +@ 1}; a_tvar{'t2}}};
               inr{it}};
         x. inr{it}}; x. inr{it}};
         inr{it}};
      ifthenelse{is_same_op{'op; app_op};
         ifthenelse{beq_int{length{'dl}; 0};
            decide{'c bfalse 'n nil hd{'st}; tfun. decide{'c bfalse 'n nil hd{tl{'st}}; targ.
               tc_arrow4{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{'c bfalse 'n nil hd{'st}; tb. decide{'c btrue 'n 'dl hd{tl{'st}}; t1. decide{'c btrue 'n 'dl hd{tl{tl{'st}}}; t2.
            ifthenelse{band{ty_eq4{'tb; ty_bool}; ty_eq4{'t1; 't2}}; inl{'t1}; inr{it}};
            x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
         decide{argl{hd{tl{tl{'st}}}}; xs.
         ifthenelse{is_same_op{'o; newlock_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{hd{'st}; ty_lock}};
               decide{'c bfalse 'n nil hd{tl{'xs}}; ti. ifthenelse{ty_eq4{'ti; ty_int};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  'c btrue ('n +@ 1) lrem{'k; 'dl} subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_lock}}; inr{it}}; x. inr{it}};
               inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; acquire_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{hd{'st}; ty_cap}};
               decide{'c bfalse 'n nil hd{'xs}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
                  'c btrue ('n +@ 1) append{'dl; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; release_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{hd{'st}; ty_unit}};
               decide{'c bfalse 'n nil hd{'xs}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
                  decide{cvar_name{hd{tl{'xs}}}; k. ifthenelse{lmem{'k; 'dl};
                     'c btrue ('n +@ 1) lrem{'k; 'dl} subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_unit}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{hd{'st}; ty_cap}};
               decide{'c bfalse 'n nil hd{'xs}; targ0. ifthenelse{ty_eq4{'targ0; ty_int};
                  'c btrue ('n +@ 1) append{'dl; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{hd{'st}; ty_int}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. ifthenelse{ty_eq4{'tidx; ty_int};
                     'c btrue ('n +@ 1) 'dl subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_int}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq4{hd{'st}; ty_cap}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. decide{'c bfalse 'n nil hd{tl{tl{'xs}}}; tval.
                     ifthenelse{band{ty_eq4{'tidx; ty_int}; ty_eq4{'tval; ty_int}};
                        'c btrue ('n +@ 1) append{lrem{'k; 'dl}; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{hd{'st}; ty_unit}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  'c btrue ('n +@ 1) lrem{'k; 'dl} subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_unit}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}}}}}; x. inr{it}}};
      inr{it}}}}}}};
      (* atoms *)
      ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}};
      ifthenelse{is_num_op{'op}; inl{ty_int};
      ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool};
      ifthenelse{is_same_op{'op; unit_val_op}; inl{ty_unit};
      ifthenelse{is_same_op{'op; lam_op};
         ifthenelse{no_cap4{hd{'st}};
            decide{'c btrue 'n nil subst{hd{tl{'st}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{no_cap4{'t2}; inl{ty_arrow{hd{'st}; 't2}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; fix_op};
         ifthenelse{band{no_cap4{hd{'st}}; no_cap4{hd{tl{'st}}}};
            decide{'c btrue 'n nil subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{ty_eq4{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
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
      inr{it}}}}}}}}}}}}}}} 'm 'n 'dl 't

define unfold_tc4 : tc4{'n; 'dl; 'e} <--> tc4m{btrue; 'n; 'dl; 'e}


(* ty_eq4 and no_cap4, one equation per pair of type forms. *)
interactive_rw ty_eq4_int_int {| reduce |} : ty_eq4{ty_int; ty_int} <--> btrue
interactive_rw ty_eq4_int_bool {| reduce |} : ty_eq4{ty_int; ty_bool} <--> bfalse
interactive_rw ty_eq4_int_unit {| reduce |} : ty_eq4{ty_int; ty_unit} <--> bfalse
interactive_rw ty_eq4_int_cap {| reduce |} : ty_eq4{ty_int; ty_cap} <--> bfalse
interactive_rw ty_eq4_int_lock {| reduce |} : ty_eq4{ty_int; ty_lock} <--> bfalse
interactive_rw ty_eq4_int_arrow {| reduce |} : ty_eq4{ty_int; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq4_bool_int {| reduce |} : ty_eq4{ty_bool; ty_int} <--> bfalse
interactive_rw ty_eq4_bool_bool {| reduce |} : ty_eq4{ty_bool; ty_bool} <--> btrue
interactive_rw ty_eq4_bool_unit {| reduce |} : ty_eq4{ty_bool; ty_unit} <--> bfalse
interactive_rw ty_eq4_bool_cap {| reduce |} : ty_eq4{ty_bool; ty_cap} <--> bfalse
interactive_rw ty_eq4_bool_lock {| reduce |} : ty_eq4{ty_bool; ty_lock} <--> bfalse
interactive_rw ty_eq4_bool_arrow {| reduce |} : ty_eq4{ty_bool; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq4_unit_int {| reduce |} : ty_eq4{ty_unit; ty_int} <--> bfalse
interactive_rw ty_eq4_unit_bool {| reduce |} : ty_eq4{ty_unit; ty_bool} <--> bfalse
interactive_rw ty_eq4_unit_unit {| reduce |} : ty_eq4{ty_unit; ty_unit} <--> btrue
interactive_rw ty_eq4_unit_cap {| reduce |} : ty_eq4{ty_unit; ty_cap} <--> bfalse
interactive_rw ty_eq4_unit_lock {| reduce |} : ty_eq4{ty_unit; ty_lock} <--> bfalse
interactive_rw ty_eq4_unit_arrow {| reduce |} : ty_eq4{ty_unit; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq4_cap_int {| reduce |} : ty_eq4{ty_cap; ty_int} <--> bfalse
interactive_rw ty_eq4_cap_bool {| reduce |} : ty_eq4{ty_cap; ty_bool} <--> bfalse
interactive_rw ty_eq4_cap_unit {| reduce |} : ty_eq4{ty_cap; ty_unit} <--> bfalse
interactive_rw ty_eq4_cap_cap {| reduce |} : ty_eq4{ty_cap; ty_cap} <--> btrue
interactive_rw ty_eq4_cap_lock {| reduce |} : ty_eq4{ty_cap; ty_lock} <--> bfalse
interactive_rw ty_eq4_cap_arrow {| reduce |} : ty_eq4{ty_cap; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq4_lock_int {| reduce |} : ty_eq4{ty_lock; ty_int} <--> bfalse
interactive_rw ty_eq4_lock_bool {| reduce |} : ty_eq4{ty_lock; ty_bool} <--> bfalse
interactive_rw ty_eq4_lock_unit {| reduce |} : ty_eq4{ty_lock; ty_unit} <--> bfalse
interactive_rw ty_eq4_lock_cap {| reduce |} : ty_eq4{ty_lock; ty_cap} <--> bfalse
interactive_rw ty_eq4_lock_lock {| reduce |} : ty_eq4{ty_lock; ty_lock} <--> btrue
interactive_rw ty_eq4_lock_arrow {| reduce |} : ty_eq4{ty_lock; ty_arrow{'c; 'd}} <--> bfalse
interactive_rw ty_eq4_arrow_int {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_int} <--> bfalse
interactive_rw ty_eq4_arrow_bool {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_bool} <--> bfalse
interactive_rw ty_eq4_arrow_unit {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_unit} <--> bfalse
interactive_rw ty_eq4_arrow_cap {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_cap} <--> bfalse
interactive_rw ty_eq4_arrow_lock {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_lock} <--> bfalse
interactive_rw ty_eq4_arrow_arrow {| reduce |} : ty_eq4{ty_arrow{'a; 'b}; ty_arrow{'c; 'd}} <--> band{ty_eq4{'a; 'c}; ty_eq4{'b; 'd}}
interactive_rw no_cap4_int {| reduce |} : no_cap4{ty_int} <--> btrue
interactive_rw no_cap4_bool {| reduce |} : no_cap4{ty_bool} <--> btrue
interactive_rw no_cap4_unit {| reduce |} : no_cap4{ty_unit} <--> btrue
interactive_rw no_cap4_cap {| reduce |} : no_cap4{ty_cap} <--> bfalse
interactive_rw no_cap4_lock {| reduce |} : no_cap4{ty_lock} <--> btrue
interactive_rw no_cap4_arrow {| reduce |} : no_cap4{ty_arrow{'a; 'b}} <--> band{no_cap4{'a}; no_cap4{'b}}
interactive_rw tc_arrow4_arrow {| reduce |} : tc_arrow4{ty_arrow{'a; 'b}; 't} <--> ifthenelse{ty_eq4{'a; 't}; inl{'b}; inr{it}}

(* tc4, one equation per form: L2's re-stated, then the four new ones. *)
interactive_rw tc4_def {| reduce |} : tc4{'n; 'dl; 'e} <--> tc4m{btrue; 'n; 'dl; 'e}

interactive_rw tc4_ret {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_ret{'a}} <-->
   decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc4m{bfalse; 'n; nil; 'a}; inr{it}}}

interactive_rw tc4_let {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_let{'ty; 'e1; x. 'e2['x]}} <-->
   decide{tc4m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq4{'t1; 'ty};
         ifthenelse{ty_eq4{'t1; ty_cap};
            tc4m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{bind{x. 'e2['x]}; a_cvar{'n}}};
            tc4m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{bind{x. 'e2['x]}; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_app {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_app{'a1; 'a2}} <-->
   ifthenelse{beq_int{length{'dl}; 0};
      decide{tc4m{bfalse; 'n; nil; 'a1}; tfun. decide{tc4m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow4{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc4_if {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_if{'a; 'e1; 'e2}} <-->
   decide{tc4m{bfalse; 'n; nil; 'a}; tb. decide{tc4m{btrue; 'n; 'dl; 'e1}; t1. decide{tc4m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq4{'tb; ty_bool}; ty_eq4{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw tc4_alloc {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; alloc_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_cap}};
         decide{tc4m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq4{'targ0; ty_int};
            tc4m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_load {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; load_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_int}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq4{'tidx; ty_int};
               tc4m{btrue; 'n +@ 1; 'dl; subst{bind{x. 'e['x]}; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_store {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; store_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq4{'ty; ty_cap}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc4m{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
               ifthenelse{band{ty_eq4{'tidx; ty_int}; ty_eq4{'tval; ty_int}};
                  tc4m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}};
               x. inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_free {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; free_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_unit}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{bind{x. 'e['x]}; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_tvar {| reduce |} : tc4m{bfalse; 'n; 'dl; a_tvar{'ty}} <--> inl{'ty}
interactive_rw tc4_num_z {| reduce |} : tc4m{bfalse; 'n; 'dl; num_z} <--> inl{ty_int}
interactive_rw tc4_num_b0 {| reduce |} : tc4m{bfalse; 'n; 'dl; num_b0{'m}} <--> inl{ty_int}
interactive_rw tc4_num_b1 {| reduce |} : tc4m{bfalse; 'n; 'dl; num_b1{'m}} <--> inl{ty_int}
interactive_rw tc4_num_neg {| reduce |} : tc4m{bfalse; 'n; 'dl; num_neg{'m}} <--> inl{ty_int}
interactive_rw tc4_true {| reduce |} : tc4m{bfalse; 'n; 'dl; a_true} <--> inl{ty_bool}
interactive_rw tc4_false {| reduce |} : tc4m{bfalse; 'n; 'dl; a_false} <--> inl{ty_bool}
interactive_rw tc4_unit {| reduce |} : tc4m{bfalse; 'n; 'dl; a_unit} <--> inl{ty_unit}
interactive_rw tc4_cvar {| reduce |} : tc4m{bfalse; 'n; 'dl; a_cvar{'k}} <--> inr{it}
interactive_rw tc4_lam {| reduce |} :
   tc4m{bfalse; 'n; 'dl; a_lam{'ty; x. 'e['x]}} <-->
   ifthenelse{no_cap4{'ty};
      decide{tc4m{btrue; 'n; nil; subst{bind{x. 'e['x]}; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap4{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc4_fix {| reduce |} :
   tc4m{bfalse; 'n; 'dl; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <-->
   ifthenelse{band{no_cap4{'ty1}; no_cap4{'ty2}};
      decide{tc4m{btrue; 'n; nil; subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq4{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc4_prim2 {| reduce |} :
   ('p in Operator) -->
   tc4m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}} <-->
   decide{tc4m{bfalse; 'n; nil; 'a1}; t1. decide{tc4m{bfalse; 'n; nil; 'a2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; x. inr{it}}
interactive_rw tc4_prim1 {| reduce |} :
   ('p in Operator) -->
   tc4m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_nil}}} <-->
   decide{tc4m{bfalse; 'n; nil; 'a1}; t1. pty1{'p; 't1}; x. inr{it}}


interactive_rw tc4_newlock {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; newlock_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_lock}};
         decide{tc4m{bfalse; 'n; nil; hd{tl{'xs}}}; ti. ifthenelse{ty_eq4{'ti; ty_int};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{bind{x. 'e['x]}; a_tvar{ty_lock}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_acquire {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; acquire_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq4{'ty; ty_cap}};
         decide{tc4m{bfalse; 'n; nil; hd{'xs}}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
            tc4m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_release {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_eff{'ty; release_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq4{'ty; ty_unit}};
         decide{tc4m{bfalse; 'n; nil; hd{'xs}}; tl0. ifthenelse{ty_eq4{'tl0; ty_lock};
            decide{cvar_name{hd{tl{'xs}}}; k. ifthenelse{lmem{'k; 'dl};
               tc4m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{bind{x. 'e['x]}; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc4_par {| reduce |} :
   tc4m{btrue; 'n; 'dl; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}} <-->
   ifthenelse{is_nil{lfilt{'e2; lfilt{'e1; 'dl}}};
   decide{tc4m{btrue; 'n +@ 2; lfilt{'e1; 'dl}; 'e1}; u1.
   decide{tc4m{btrue; 'n +@ 2; lfilt{'e2; 'dl}; 'e2}; u2.
      ifthenelse{band{ty_eq4{'u1; 't1}; ty_eq4{'u2; 't2}};
         tc4m{btrue; 'n +@ 2;
            dl_add{ty_eq4{'u2; ty_cap}; 'n +@ 1; dl_add{ty_eq4{'u1; ty_cap}; 'n; lfiltn{'e2; lfiltn{'e1; 'dl}}}};
            subst{subst{bind{x1. bind{x2. 'e['x1; 'x2]}}; ifthenelse{ty_eq4{'u1; ty_cap}; a_cvar{'n}; a_tvar{'u1}}};
               ifthenelse{ty_eq4{'u2; ty_cap}; a_cvar{'n +@ 1}; a_tvar{'u2}}}};
         inr{it}};
   x. inr{it}}; x. inr{it}};
   inr{it}}

(* Typing tests (none is an N-program; N1-N4 are virl4_prog's rows).
 *    l4p1  c <- alloc(1); l <- newlock(c, 0); d <- acquire(l); u <- release(l, d); ret 0          typed int
 *    l4p2  c <- alloc(1); d <- alloc(1); x1, x2 <= par (ret c) (ret d); free x1; free x2; ret 0  typed int
 *    l4n1  c <- alloc(1); l <- newlock(c, 0); d <- acquire(l); ret 0       REJECTED (d leaks: Delta non-empty)
 *    l4n2  c <- alloc(1); l <- newlock(c, 0); v <- load(c, 0); ret v       REJECTED (newlock consumed c) *)
define unfold_l4p1 : l4p1 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_lock; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
   e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d.
   e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d; args_nil}}; u. e_ret{lit0}}}}}
define unfold_l4p2 : l4p2 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; d.
   e_par{ty_cap; ty_cap; e_ret{'c}; e_ret{'d}; x1, x2.
   e_eff{ty_unit; free_op; args_cons{'x1; args_nil}; u1.
   e_eff{ty_unit; free_op; args_cons{'x2; args_nil}; u2. e_ret{lit0}}}}}}
define unfold_l4n1 : l4n1 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_lock; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
   e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_ret{lit0}}}}
define unfold_l4n2 : l4n2 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_lock; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
   e_eff{ty_int; load_op; args_cons{'c; args_cons{lit0; args_nil}}; v. e_ret{'v}}}}

interactive_rw l4p1_ty : tc4{0; nil; l4p1} <--> inl{ty_int}
interactive_rw l4p2_ty : tc4{0; nil; l4p2} <--> inl{ty_int}
interactive_rw l4n1_ty : tc4{0; nil; l4n1} <--> inr{it}
interactive_rw l4n2_ty : tc4{0; nil; l4n2} <--> inr{it}
(* F12 lifted: a function over a lock is typed (it was rejected before vir's 07:25 ruling). *)
interactive_rw l4f1_ty : tc4m{bfalse; 0; nil; a_lam{ty_lock; l. e_ret{lit0}}} <--> inl{ty_arrow{ty_lock; ty_int}}
