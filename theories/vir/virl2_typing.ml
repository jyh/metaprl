(*
 * O95 VIR L2, the MetaPRL arm: the static semantics with a linear context (OBJECT-L2 s4; DECLARATIONS-L2 D3).
 *
 * ENCODING, declared (D3): typing is a TOTAL FUNCTION tc2m{m; n; dl; t} : BTerm + unit, in the style of L1's tc
 * (mode m: btrue = expression, bfalse = atom).  dl is the linear context Delta, a list of capability NAMES (nat);
 * n is the fresh-name counter (every name in dl is < n, so n is fresh; every recursive call passes n + 1).
 * An ordinary bound variable is entered by L1's typed token a_tvar{ty}; a capability variable by the NAMED
 * placeholder a_cvar{k}.  The judgement Gamma ; Delta |- e : ty is tc2{n; dl; e[tokens]} = inl{ty}.
 * The clauses, OBJECT-L2 s4 literally:
 *    ret a      a = a_cvar{k}: Delta = [k], type cap.  Otherwise Delta = nil and a's atom type.
 *    let        Delta1 = the names of Delta occurring in e1 (lfilt), Delta2 = the rest (lfiltn); e1 at Delta1, its
 *               type the annotation; the body at Delta2, plus a fresh name for x when the type is cap.
 *    app        Delta = nil (an atom carries no capability).      if   both branches at Delta.
 *    alloc(a)   a : int; x : cap gets a fresh name added to Delta.
 *    load(c,a)  c = a_cvar{k}, k in Delta, a : int; Delta unchanged; x : int.
 *    store(c,a,b)  k in Delta, a b : int; k replaced by a fresh name, which x names; x : cap.
 *    free(c)    k in Delta; k removed; x : unit.
 *    atoms      L1's; () : unit; a_cvar is NOT an atom (only an O2 operand, or ret's whole atom); lam and fix bodies
 *               at Delta = nil, and cap may not occur in their parameter or result types (no_cap).
 * Types: L1's plus ty_unit, ty_cap; type equality is ty_eq2 (L1's ty_eq is not edited; it is false on unit).
 *)
extends Virl2_step
extends Virl1_typing

open Basic_tactics

declare l2_cvar{'k}
define unfold_cvar_op : cvar_op <--> operator[(l2_cvar{it}):op]
define unfold_a_cvar : a_cvar{'k} <--> mk_term{cvar_op; venc{'k} :: nil}
define unfold_cvar_name : cvar_name{'c} <-->
   dest_bterm{'c; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; cvar_op}; ifthenelse{is_num{hd{'st}}; inl{vdec{hd{'st}}}; inr{it}}; inr{it}}}

define unfold_ty_unit : ty_unit <--> mk_term{unit_op; nil}
define unfold_ty_cap : ty_cap <--> mk_term{cap_op; nil}

define unfold_ty_eq2 : ty_eq2{'t1; 't2} <-->
   fix{q. lambda{t1. lambda{t2. dest_bterm{'t1; l1, r1. bfalse; d1, o1, s1.
      dest_bterm{'t2; l2, r2. bfalse; d2, o2, s2.
         ifthenelse{is_same_op{'o1; int_op}; is_same_op{'o2; int_op};
         ifthenelse{is_same_op{'o1; bool_op}; is_same_op{'o2; bool_op};
         ifthenelse{is_same_op{'o1; unit_op}; is_same_op{'o2; unit_op};
         ifthenelse{is_same_op{'o1; cap_op}; is_same_op{'o2; cap_op};
         ifthenelse{is_same_op{'o1; arrow_op};
            band{is_same_op{'o2; arrow_op}; band{'q hd{'s1} hd{'s2}; 'q hd{tl{'s1}} hd{tl{'s2}}}};
         bfalse}}}}}}}}}} 't1 't2

(* cap occurs nowhere in a type. *)
define unfold_no_cap : no_cap{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{bor{is_same_op{'o; int_op}; bor{is_same_op{'o; bool_op}; is_same_op{'o; unit_op}}}; btrue;
      ifthenelse{is_same_op{'o; arrow_op}; band{'q hd{'s}; 'q hd{tl{'s}}}; bfalse}}}}} 't

define unfold_tc_arrow2 : tc_arrow2{'tfun; 'targ} <-->
   dest_bterm{'tfun; l2, r2. inr{it}; d2, o2, s2.
      ifthenelse{band{is_same_op{'o2; arrow_op}; ty_eq2{hd{'s2}; 'targ}}; inl{hd{tl{'s2}}}; inr{it}}}

(* Does the capability name k occur in t (as a placeholder a_cvar{k})? *)
define unfold_occ : occ{'k; 't} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. bfalse; d, op, st.
      ifthenelse{is_same_op{'op; cvar_op}; ifthenelse{is_num{hd{'st}}; beq_int{vdec{hd{'st}}; 'k}; bfalse};
         list_ind{'st; bfalse; h, tl, r. bor{'f 'h; 'r}}}}}} 't

(* Lists of names: membership, removal, and the split by occurrence. *)
define unfold_lmem : lmem{'k; 'l} <--> list_ind{'l; bfalse; h, t, r. bor{beq_int{'h; 'k}; 'r}}
define unfold_lrem : lrem{'k; 'l} <--> list_ind{'l; nil; h, t, r. ifthenelse{beq_int{'h; 'k}; 'r; 'h :: 'r}}
define unfold_lfilt : lfilt{'e; 'l} <--> list_ind{'l; nil; h, t, r. ifthenelse{occ{'h; 'e}; 'h :: 'r; 'r}}
define unfold_lfiltn : lfiltn{'e; 'l} <--> list_ind{'l; nil; h, t, r. ifthenelse{occ{'h; 'e}; 'r; 'h :: 'r}}

(* An argument list args_cons{a1; ... args_nil} as a list of atoms (unevaluated). *)
define unfold_argl : argl{'al} <-->
   fix{f. lambda{al. dest_bterm{'al; l, r. inr{it}; d, c, st.
      ifthenelse{is_same_op{'c; nil_op}; inl{nil};
      ifthenelse{is_same_op{'c; cons_op}; decide{'f hd{tl{'st}}; xs. inl{hd{'st} :: 'xs}; x. inr{it}}; inr{it}}}}}} 'al

define unfold_tc2m : tc2m{'m; 'n; 'dl; 't} <-->
   fix{c. lambda{m. lambda{n. lambda{dl. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
   ifthenelse{'m;
      (* expressions *)
      ifthenelse{is_same_op{'op; ret_op};
         decide{cvar_name{hd{'st}};
            k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
            x. ifthenelse{beq_int{length{'dl}; 0}; 'c bfalse 'n nil hd{'st}; inr{it}}};
      ifthenelse{is_same_op{'op; let_op};
         decide{'c btrue ('n +@ 1) lfilt{hd{tl{'st}}; 'dl} hd{tl{'st}}; t1.
            ifthenelse{ty_eq2{'t1; hd{'st}};
               ifthenelse{ty_eq2{'t1; ty_cap};
                  'c btrue ('n +@ 1) append{lfiltn{hd{tl{'st}}; 'dl}; 'n :: nil} subst{hd{tl{tl{'st}}}; a_cvar{'n}};
                  'c btrue ('n +@ 1) lfiltn{hd{tl{'st}}; 'dl} subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}};
               inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; app_op};
         ifthenelse{beq_int{length{'dl}; 0};
            decide{'c bfalse 'n nil hd{'st}; tfun. decide{'c bfalse 'n nil hd{tl{'st}}; targ.
               tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{'c bfalse 'n nil hd{'st}; tb. decide{'c btrue 'n 'dl hd{tl{'st}}; t1. decide{'c btrue 'n 'dl hd{tl{tl{'st}}}; t2.
            ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
            x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
         decide{argl{hd{tl{tl{'st}}}}; xs.
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{hd{'st}; ty_cap}};
               decide{'c bfalse 'n nil hd{'xs}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
                  'c btrue ('n +@ 1) append{'dl; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{hd{'st}; ty_int}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
                     'c btrue ('n +@ 1) 'dl subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_int}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{hd{'st}; ty_cap}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. decide{'c bfalse 'n nil hd{tl{tl{'xs}}}; tval.
                     ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
                        'c btrue ('n +@ 1) append{lrem{'k; 'dl}; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{hd{'st}; ty_unit}};
               decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  'c btrue ('n +@ 1) lrem{'k; 'dl} subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_unit}}; inr{it}}; x. inr{it}};
               inr{it}};
         inr{it}}}}}; x. inr{it}}};
      inr{it}}}}}};
      (* atoms *)
      ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}};
      ifthenelse{is_num_op{'op}; inl{ty_int};
      ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool};
      ifthenelse{is_same_op{'op; unit_val_op}; inl{ty_unit};
      ifthenelse{is_same_op{'op; lam_op};
         ifthenelse{no_cap{hd{'st}};
            decide{'c btrue 'n nil subst{hd{tl{'st}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{no_cap{'t2}; inl{ty_arrow{hd{'st}; 't2}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'op; fix_op};
         ifthenelse{band{no_cap{hd{'st}}; no_cap{hd{tl{'st}}}};
            decide{'c btrue 'n nil subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; t2.
               ifthenelse{ty_eq2{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st}; hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}};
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

define unfold_tc2 : tc2{'n; 'dl; 'e} <--> tc2m{btrue; 'n; 'dl; 'e}

(* Typing tests (OBJECT-L2 s4 on five programs). l2p1: alloc, store 7, load, free, ret the int — typed int.
 * l2p2 returns the capability — typed cap.  REJECTED: l2n1 leaks its region (ret with Delta non-empty); l2n2 frees
 * twice (l2p3, freeing once, is typed int); l2n3 loads through c after store consumed it (the rebinding c2 is the live name). *)
define unfold_l2p1 : l2p1 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_cap; store_op; args_cons{'c; args_cons{lit0; args_cons{lit7; args_nil}}}; c2.
   e_eff{ty_int; load_op; args_cons{'c2; args_cons{lit0; args_nil}}; v.
   e_eff{ty_unit; free_op; args_cons{'c2; args_nil}; u. e_ret{'v}}}}}
define unfold_l2p2 : l2p2 <--> e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c. e_ret{'c}}
define unfold_l2p3 : l2p3 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_unit; free_op; args_cons{'c; args_nil}; u. e_ret{lit0}}}
(* The let split: l2p4 moves c into d by a let (Delta1 = [c]) and frees d — typed int; l2n4 frees c after the
 * move (c is in Delta1, so not in the body's Delta) — rejected. *)
define unfold_l2p4 : l2p4 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_let{ty_cap; e_ret{'c}; d. e_eff{ty_unit; free_op; args_cons{'d; args_nil}; u. e_ret{lit0}}}}
define unfold_l2n4 : l2n4 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_let{ty_cap; e_ret{'c}; d. e_eff{ty_unit; free_op; args_cons{'c; args_nil}; u. e_ret{lit0}}}}
define unfold_l2n1 : l2n1 <--> e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c. e_ret{lit0}}
define unfold_l2n2 : l2n2 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_unit; free_op; args_cons{'c; args_nil}; u.
   e_eff{ty_unit; free_op; args_cons{'c; args_nil}; u2. e_ret{lit0}}}}
define unfold_l2n3 : l2n3 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_cap; store_op; args_cons{'c; args_cons{lit0; args_cons{lit7; args_nil}}}; c2.
   e_eff{ty_int; load_op; args_cons{'c; args_cons{lit0; args_nil}}; v.
   e_eff{ty_unit; free_op; args_cons{'c2; args_nil}; u. e_ret{'v}}}}}

(* Type equality and the cap-free test, one equation per form. *)
interactive_rw ty_eq2_int_int {| reduce |} : ty_eq2{ty_int; ty_int} <--> btrue
interactive_rw ty_eq2_int_bool {| reduce |} : ty_eq2{ty_int; ty_bool} <--> bfalse
interactive_rw ty_eq2_int_unit {| reduce |} : ty_eq2{ty_int; ty_unit} <--> bfalse
interactive_rw ty_eq2_int_cap {| reduce |} : ty_eq2{ty_int; ty_cap} <--> bfalse
interactive_rw ty_eq2_int_arrow {| reduce |} : ty_eq2{ty_int; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq2_arrow_int {| reduce |} : ty_eq2{ty_arrow{'a; 'b}; ty_int} <--> bfalse
interactive_rw ty_eq2_bool_int {| reduce |} : ty_eq2{ty_bool; ty_int} <--> bfalse
interactive_rw ty_eq2_bool_bool {| reduce |} : ty_eq2{ty_bool; ty_bool} <--> btrue
interactive_rw ty_eq2_bool_unit {| reduce |} : ty_eq2{ty_bool; ty_unit} <--> bfalse
interactive_rw ty_eq2_bool_cap {| reduce |} : ty_eq2{ty_bool; ty_cap} <--> bfalse
interactive_rw ty_eq2_bool_arrow {| reduce |} : ty_eq2{ty_bool; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq2_arrow_bool {| reduce |} : ty_eq2{ty_arrow{'a; 'b}; ty_bool} <--> bfalse
interactive_rw ty_eq2_unit_int {| reduce |} : ty_eq2{ty_unit; ty_int} <--> bfalse
interactive_rw ty_eq2_unit_bool {| reduce |} : ty_eq2{ty_unit; ty_bool} <--> bfalse
interactive_rw ty_eq2_unit_unit {| reduce |} : ty_eq2{ty_unit; ty_unit} <--> btrue
interactive_rw ty_eq2_unit_cap {| reduce |} : ty_eq2{ty_unit; ty_cap} <--> bfalse
interactive_rw ty_eq2_unit_arrow {| reduce |} : ty_eq2{ty_unit; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq2_arrow_unit {| reduce |} : ty_eq2{ty_arrow{'a; 'b}; ty_unit} <--> bfalse
interactive_rw ty_eq2_cap_int {| reduce |} : ty_eq2{ty_cap; ty_int} <--> bfalse
interactive_rw ty_eq2_cap_bool {| reduce |} : ty_eq2{ty_cap; ty_bool} <--> bfalse
interactive_rw ty_eq2_cap_unit {| reduce |} : ty_eq2{ty_cap; ty_unit} <--> bfalse
interactive_rw ty_eq2_cap_cap {| reduce |} : ty_eq2{ty_cap; ty_cap} <--> btrue
interactive_rw ty_eq2_cap_arrow {| reduce |} : ty_eq2{ty_cap; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq2_arrow_cap {| reduce |} : ty_eq2{ty_arrow{'a; 'b}; ty_cap} <--> bfalse
interactive_rw ty_eq2_arrow_arrow {| reduce |} :
   ty_eq2{ty_arrow{'a; 'b}; ty_arrow{'c; 'd}} <--> band{ty_eq2{'a; 'c}; ty_eq2{'b; 'd}}
interactive_rw no_cap_int {| reduce |} : no_cap{ty_int} <--> btrue
interactive_rw no_cap_bool {| reduce |} : no_cap{ty_bool} <--> btrue
interactive_rw no_cap_unit {| reduce |} : no_cap{ty_unit} <--> btrue
interactive_rw no_cap_cap {| reduce |} : no_cap{ty_cap} <--> bfalse
interactive_rw no_cap_arrow {| reduce |} : no_cap{ty_arrow{'a; 'b}} <--> band{no_cap{'a}; no_cap{'b}}
interactive_rw tc_arrow2_arrow {| reduce |} : tc_arrow2{ty_arrow{'a; 'b}; 't} <--> ifthenelse{ty_eq2{'a; 't}; inl{'b}; inr{it}}

(* A capability placeholder's name; every other atom form has none. *)
interactive_rw cvar_name_cvar {| reduce |} : ('k in nat) --> cvar_name{a_cvar{'k}} <--> inl{'k}
interactive_rw cvar_name_tvar {| reduce |} : cvar_name{a_tvar{'ty}} <--> inr{it}
interactive_rw cvar_name_num_z {| reduce |} : cvar_name{num_z} <--> inr{it}
interactive_rw cvar_name_num_b0 {| reduce |} : cvar_name{num_b0{'m}} <--> inr{it}
interactive_rw cvar_name_num_b1 {| reduce |} : cvar_name{num_b1{'m}} <--> inr{it}
interactive_rw cvar_name_num_neg {| reduce |} : cvar_name{num_neg{'m}} <--> inr{it}
interactive_rw cvar_name_true {| reduce |} : cvar_name{a_true} <--> inr{it}
interactive_rw cvar_name_false {| reduce |} : cvar_name{a_false} <--> inr{it}
interactive_rw cvar_name_unit {| reduce |} : cvar_name{a_unit} <--> inr{it}
interactive_rw cvar_name_lam {| reduce |} : cvar_name{a_lam{'ty; x. 'e['x]}} <--> inr{it}
interactive_rw cvar_name_fix {| reduce |} : cvar_name{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> inr{it}
interactive_rw cvar_name_prim {| reduce |} : ('p in Operator) --> cvar_name{a_prim{'p; 'al}} <--> inr{it}

interactive_rw argl_nil {| reduce |} : argl{args_nil} <--> inl{nil}
interactive_rw argl_cons {| reduce |} : argl{args_cons{'a; 'r}} <--> decide{argl{'r}; xs. inl{'a :: 'xs}; x. inr{it}}

(* occ on the forms the split tests reach. *)
interactive_rw occ_cvar {| reduce |} : ('j in int) --> occ{'k; a_cvar{'j}} <--> beq_int{'j; 'k}
interactive_rw occ_ret {| reduce |} : occ{'k; e_ret{'a}} <--> bor{occ{'k; 'a}; bfalse}
interactive_rw occ_num_z {| reduce |} : occ{'k; num_z} <--> bfalse
interactive_rw occ_num_b0 {| reduce |} : occ{'k; num_b0{'m}} <--> bor{occ{'k; 'm}; bfalse}
interactive_rw occ_num_b1 {| reduce |} : occ{'k; num_b1{'m}} <--> bor{occ{'k; 'm}; bfalse}

(* The checker, one equation per form (OBJECT-L2 s4). *)
interactive_rw tc2_def {| reduce |} : tc2{'n; 'dl; 'e} <--> tc2m{btrue; 'n; 'dl; 'e}

interactive_rw tc2_ret {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_ret{'a}} <-->
   decide{cvar_name{'a};
      k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2m{bfalse; 'n; nil; 'a}; inr{it}}}

interactive_rw tc2_let {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_let{'ty; 'e1; x. 'e2['x]}} <-->
   decide{tc2m{btrue; 'n +@ 1; lfilt{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2m{btrue; 'n +@ 1; append{lfiltn{'e1; 'dl}; 'n :: nil}; subst{bind{x. 'e2['x]}; a_cvar{'n}}};
            tc2m{btrue; 'n +@ 1; lfiltn{'e1; 'dl}; subst{bind{x. 'e2['x]}; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}}

interactive_rw tc2_app {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_app{'a1; 'a2}} <-->
   ifthenelse{beq_int{length{'dl}; 0};
      decide{tc2m{bfalse; 'n; nil; 'a1}; tfun. decide{tc2m{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}}

interactive_rw tc2_if {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_if{'a; 'e1; 'e2}} <-->
   decide{tc2m{bfalse; 'n; nil; 'a}; tb. decide{tc2m{btrue; 'n; 'dl; 'e1}; t1. decide{tc2m{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw tc2_alloc {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_eff{'ty; alloc_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}};
         decide{tc2m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
            tc2m{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc2_load {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_eff{'ty; load_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
               tc2m{btrue; 'n +@ 1; 'dl; subst{bind{x. 'e['x]}; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc2_store {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_eff{'ty; store_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2m{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
               ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
                  tc2m{btrue; 'n +@ 1; append{lrem{'k; 'dl}; 'n :: nil}; subst{bind{x. 'e['x]}; a_cvar{'n}}}; inr{it}};
               x. inr{it}}; x. inr{it}};
            inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc2_free {| reduce |} :
   tc2m{btrue; 'n; 'dl; e_eff{'ty; free_op; 'al; x. 'e['x]}} <-->
   decide{argl{'al}; xs.
      ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_unit}};
         decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
            tc2m{btrue; 'n +@ 1; lrem{'k; 'dl}; subst{bind{x. 'e['x]}; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}}

interactive_rw tc2_tvar {| reduce |} : tc2m{bfalse; 'n; 'dl; a_tvar{'ty}} <--> inl{'ty}
interactive_rw tc2_num_z {| reduce |} : tc2m{bfalse; 'n; 'dl; num_z} <--> inl{ty_int}
interactive_rw tc2_num_b0 {| reduce |} : tc2m{bfalse; 'n; 'dl; num_b0{'m}} <--> inl{ty_int}
interactive_rw tc2_num_b1 {| reduce |} : tc2m{bfalse; 'n; 'dl; num_b1{'m}} <--> inl{ty_int}
interactive_rw tc2_num_neg {| reduce |} : tc2m{bfalse; 'n; 'dl; num_neg{'m}} <--> inl{ty_int}
interactive_rw tc2_true {| reduce |} : tc2m{bfalse; 'n; 'dl; a_true} <--> inl{ty_bool}
interactive_rw tc2_false {| reduce |} : tc2m{bfalse; 'n; 'dl; a_false} <--> inl{ty_bool}
interactive_rw tc2_unit {| reduce |} : tc2m{bfalse; 'n; 'dl; a_unit} <--> inl{ty_unit}
interactive_rw tc2_cvar {| reduce |} : tc2m{bfalse; 'n; 'dl; a_cvar{'k}} <--> inr{it}
interactive_rw tc2_lam {| reduce |} :
   tc2m{bfalse; 'n; 'dl; a_lam{'ty; x. 'e['x]}} <-->
   ifthenelse{no_cap{'ty};
      decide{tc2m{btrue; 'n; nil; subst{bind{x. 'e['x]}; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc2_fix {| reduce |} :
   tc2m{bfalse; 'n; 'dl; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <-->
   ifthenelse{band{no_cap{'ty1}; no_cap{'ty2}};
      decide{tc2m{btrue; 'n; nil; subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq2{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}}
interactive_rw tc2_prim2 {| reduce |} :
   ('p in Operator) -->
   tc2m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}} <-->
   decide{tc2m{bfalse; 'n; nil; 'a1}; t1. decide{tc2m{bfalse; 'n; nil; 'a2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; x. inr{it}}
interactive_rw tc2_prim1 {| reduce |} :
   ('p in Operator) -->
   tc2m{bfalse; 'n; 'dl; a_prim{'p; args_cons{'a1; args_nil}}} <-->
   decide{tc2m{bfalse; 'n; nil; 'a1}; t1. pty1{'p; 't1}; x. inr{it}}

interactive_rw l2p1_ty : tc2{0; nil; l2p1} <--> inl{ty_int}
interactive_rw l2p2_ty : tc2{0; nil; l2p2} <--> inl{ty_cap}
interactive_rw l2p3_ty : tc2{0; nil; l2p3} <--> inl{ty_int}
interactive_rw l2n1_ty : tc2{0; nil; l2n1} <--> inr{it}
interactive_rw l2n2_ty : tc2{0; nil; l2n2} <--> inr{it}
interactive_rw l2n3_ty : tc2{0; nil; l2n3} <--> inr{it}
interactive_rw l2p4_ty : tc2{0; nil; l2p4} <--> inl{ty_int}
interactive_rw l2n4_ty : tc2{0; nil; l2n4} <--> inr{it}
