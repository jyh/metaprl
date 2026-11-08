(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 1, LOCAL UNCOUNTED DRAFT.  Route (A), vir-ruled 2026-11-04 03:12:
 * the RUNTIME checker tc2r is L2's checker tc2m with one change: a capability name is read by cn2, which
 * accepts the source placeholder a_cvar{k} AND the runtime value capv{k} (so occ2/lfilt2/lfiltn2 split a
 * let's names over both).  tc2m is untouched.  tc2r reads NO store fact; liveness enters only through
 * the invariant (virl2_sem), never index bounds (vir's guard).
 *)
extends Virl2_cons1

open Basic_tactics

(* A capability name: a source placeholder a_cvar{k} or a runtime capability capv{k}. *)
define unfold_cn2 : cn2{'c} <--> decide{cvar_name{'c}; k. inl{'k}; x. capbase{'c}}

(* Whether the name k occurs in t, as a placeholder or as a runtime capability. *)
define unfold_occ2 : occ2{'k; 't} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. bfalse; d, op, st.
      ifthenelse{bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}};
         list_ind{'st; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'k}; bfalse}};
         list_ind{map{x. 'f 'x; 'st}; bfalse; h, tl, r. bor{'h; 'r}}}}}} 't

define unfold_lfilt2 : lfilt2{'e; 'l} <--> list_ind{'l; nil; h, t, r. ifthenelse{occ2{'h; 'e}; 'h :: 'r; 'r}}
define unfold_lfiltn2 : lfiltn2{'e; 'l} <--> list_ind{'l; nil; h, t, r. ifthenelse{occ2{'h; 'e}; 'r; 'h :: 'r}}

(* The runtime checker: tc2m's text with cvar_name -> cn2, lfilt -> lfilt2, lfiltn -> lfiltn2. *)
define unfold_tc2r : tc2r{'m; 'n; 'dl; 't} <-->
   fix{c. lambda{m. lambda{n. lambda{dl. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
   ifthenelse{'m;
      (* expressions *)
      ifthenelse{is_same_op{'op; ret_op};
         decide{cn2{hd{'st}};
            k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
            x. ifthenelse{beq_int{length{'dl}; 0}; 'c bfalse 'n nil hd{'st}; inr{it}}};
      ifthenelse{is_same_op{'op; let_op};
         decide{'c btrue ('n +@ 1) lfilt2{hd{tl{'st}}; 'dl} hd{tl{'st}}; t1.
            ifthenelse{ty_eq2{'t1; hd{'st}};
               ifthenelse{ty_eq2{'t1; ty_cap};
                  'c btrue ('n +@ 1) append{lfiltn2{hd{tl{'st}}; 'dl}; 'n :: nil} subst{hd{tl{tl{'st}}}; a_cvar{'n}};
                  'c btrue ('n +@ 1) lfiltn2{hd{tl{'st}}; 'dl} subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}};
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
         decide{Virl2_typing!argl{hd{tl{tl{'st}}}}; xs.
         ifthenelse{is_same_op{'o; alloc_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{hd{'st}; ty_cap}};
               decide{'c bfalse 'n nil hd{'xs}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
                  'c btrue ('n +@ 1) append{'dl; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; load_op};
            ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{hd{'st}; ty_int}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
                     'c btrue ('n +@ 1) 'dl subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_int}}; inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; store_op};
            ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{hd{'st}; ty_cap}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
                  decide{'c bfalse 'n nil hd{tl{'xs}}; tidx. decide{'c bfalse 'n nil hd{tl{tl{'xs}}}; tval.
                     ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
                        'c btrue ('n +@ 1) append{lrem{'k; 'dl}; 'n :: nil} subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}; inr{it}};
                     x. inr{it}}; x. inr{it}};
                  inr{it}}; x. inr{it}};
               inr{it}};
         ifthenelse{is_same_op{'o; free_op};
            ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{hd{'st}; ty_unit}};
               decide{cn2{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl};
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

define unfold_tc2rt : tc2rt{'n; 'dl; 'e} <--> tc2r{btrue; 'n; 'dl; 'e}

(* Well-formedness of the name readers and the let split. *)
interactive cvar_name_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- cvar_name{'c} in int + unit }

interactive cn2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- cn2{'c} in int + unit }

interactive occ2_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ2{'k; 't} in bool }

interactive occ2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ2{'k; 't} in bool }

interactive lfilt2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lfilt2{'e; 'l} in list{int} }

interactive lfiltn2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lfiltn2{'e; 'l} in list{int} }

(* The two name forms. *)
interactive_rw cn2_cvar {| reduce |} : ('k in nat) --> cn2{a_cvar{'k}} <--> inl{'k}
interactive_rw cvar_name_capv {| reduce |} : cvar_name{capv{'p}} <--> inr{it}
interactive_rw cn2_capv {| reduce |} : ('p in int) --> cn2{capv{'p}} <--> inl{'p}
