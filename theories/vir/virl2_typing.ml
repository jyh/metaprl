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
define unfold_a_cvar : a_cvar{'k} <--> mk_term{cvar_op; vencn{'k} :: nil}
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
