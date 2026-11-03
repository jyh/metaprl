(*
 * O95 VIR L1, the MetaPRL arm, step 4: the static semantics of OBJECT-L1 s4
 * (vir dc44f150).
 *
 * ENCODING, declared: typing is a FUNCTION tc{m; t} : BTerm + unit (fix +
 * dest_bterm) with a mode m (btrue = expression, bfalse = atom), so an atom
 * is never accepted where an expression is required.  A binder is entered by
 * substituting a TYPED TOKEN tvar{ty} (an auxiliary term outside L1's
 * grammar, typed ty in atom mode): Gamma |- e : ty is tc{btrue; e[tokens of
 * Gamma]} = inl{ty}.  Uniqueness holds by construction (a function).  P1's
 * arities and O's typing are in pty / the eff clause (O1 = nil: no instance).
 *)
extends Virl1_den

open Basic_tactics

declare l1_tvar{'ty}
define unfold_tvar_op : tvar_op <--> operator[(l1_tvar{it}):op]
define unfold_a_tvar : a_tvar{'ty} <--> mk_term{tvar_op; 'ty :: nil}

(* Type equality, on type terms. *)
define unfold_ty_eq : ty_eq{'t1; 't2} <-->
   fix{q. lambda{t1. lambda{t2. dest_bterm{'t1; l1, r1. bfalse; d1, o1, s1.
      dest_bterm{'t2; l2, r2. bfalse; d2, o2, s2.
         ifthenelse{is_same_op{'o1; int_op}; is_same_op{'o2; int_op};
         ifthenelse{is_same_op{'o1; bool_op}; is_same_op{'o2; bool_op};
         ifthenelse{is_same_op{'o1; arrow_op};
            band{is_same_op{'o2; arrow_op}; band{'q hd{'s1} hd{'s2}; 'q hd{tl{'s1}} hd{tl{'s2}}}};
         bfalse}}}}}}}} 't1 't2

(* P1's arities: the result type when both argument types fit. *)
define unfold_pty : pty{'p; 't1; 't2} <-->
   ifthenelse{bor{is_same_op{'p; add_op}; bor{is_same_op{'p; sub_op}; is_same_op{'p; mul_op}}};
      ifthenelse{band{ty_eq{'t1; ty_int}; ty_eq{'t2; ty_int}}; inl{ty_int}; inr{it}};
   ifthenelse{bor{is_same_op{'p; lt_op}; bor{is_same_op{'p; le_op}; is_same_op{'p; eq_op}}};
      ifthenelse{band{ty_eq{'t1; ty_int}; ty_eq{'t2; ty_int}}; inl{ty_bool}; inr{it}};
   ifthenelse{bor{is_same_op{'p; and_op}; is_same_op{'p; or_op}};
      ifthenelse{band{ty_eq{'t1; ty_bool}; ty_eq{'t2; ty_bool}}; inl{ty_bool}; inr{it}};
   inr{it}}}}

define unfold_pty1 : pty1{'p; 't1} <-->
   ifthenelse{band{is_same_op{'p; not_op}; ty_eq{'t1; ty_bool}}; inl{ty_bool}; inr{it}}

(* Application's typing: the function type's domain must be the argument's. *)
define unfold_tc_arrow : tc_arrow{'tfun; 'targ} <-->
   dest_bterm{'tfun; l2, r2. inr{it}; d2, o2, s2.
      ifthenelse{band{is_same_op{'o2; arrow_op}; ty_eq{hd{'s2}; 'targ}}; inl{hd{tl{'s2}}}; inr{it}}}

(* The checker. *)
(* The prim branch checks that its argument node is args_cons and its rest node
   args_nil or args_cons (2026-11-02 19:4x): without the checks, a_prim{p; args_nil}
   (a member of L1Lang) reached hd{nil} = undefined and was STUCK, so the function
   was not total on BTerm.  Every malformed atom now gives inr. *)
define unfold_tc : tc{'m; 't} <-->
   fix{c. lambda{m. lambda{t. dest_bterm{'t; l, r. inr{it}; d, op, st.
   ifthenelse{'m;
      (* expressions *)
      ifthenelse{is_same_op{'op; ret_op}; 'c bfalse hd{'st};
      ifthenelse{is_same_op{'op; let_op};
         decide{'c btrue hd{tl{'st}}; t1.
            ifthenelse{ty_eq{'t1; hd{'st}}; 'c btrue subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}; inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; app_op};
         decide{'c bfalse hd{'st}; tfun. decide{'c bfalse hd{tl{'st}}; targ.
            tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{'c bfalse hd{'st}; tb. decide{'c btrue hd{tl{'st}}; t1. decide{'c btrue hd{tl{tl{'st}}}; t2.
            ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}};
            x. inr{it}}; x. inr{it}}; x. inr{it}};
      inr{it}}}}};
      (* atoms *)
      ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}};
      ifthenelse{is_num_op{'op}; inl{ty_int};
      ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool};
      ifthenelse{is_same_op{'op; lam_op};
         decide{'c btrue subst{hd{tl{'st}}; a_tvar{hd{'st}}}; t2. inl{ty_arrow{hd{'st}; 't2}}; x. inr{it}};
      ifthenelse{is_same_op{'op; fix_op};
         decide{'c btrue subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st}; hd{tl{'st}}}}}; a_tvar{hd{'st}}}; t2.
            ifthenelse{ty_eq{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st}; hd{tl{'st}}}}; inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; prim_op};
         dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1.
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{'c bfalse hd{'as1}; t1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{'c bfalse hd{'as2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}};
      inr{it}}}}}}}}}}}} 'm 't

(* One equation per form. *)
interactive_rw ty_eq_int_int {| reduce |} : ty_eq{ty_int; ty_int} <--> btrue
interactive_rw ty_eq_bool_bool {| reduce |} : ty_eq{ty_bool; ty_bool} <--> btrue
interactive_rw ty_eq_int_bool {| reduce |} : ty_eq{ty_int; ty_bool} <--> bfalse
interactive_rw ty_eq_bool_int {| reduce |} : ty_eq{ty_bool; ty_int} <--> bfalse
interactive_rw ty_eq_int_arrow {| reduce |} : ty_eq{ty_int; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq_bool_arrow {| reduce |} : ty_eq{ty_bool; ty_arrow{'a; 'b}} <--> bfalse
interactive_rw ty_eq_arrow_int {| reduce |} : ty_eq{ty_arrow{'a; 'b}; ty_int} <--> bfalse
interactive_rw ty_eq_arrow_bool {| reduce |} : ty_eq{ty_arrow{'a; 'b}; ty_bool} <--> bfalse
interactive_rw ty_eq_arrow_arrow {| reduce |} :
   ty_eq{ty_arrow{'a; 'b}; ty_arrow{'c; 'd}} <--> band{ty_eq{'a; 'c}; ty_eq{'b; 'd}}

interactive_rw tc_ret {| reduce |} : tc{btrue; e_ret{'a}} <--> tc{bfalse; 'a}
interactive_rw tc_let {| reduce |} :
   tc{btrue; e_let{'ty; 'e1; x. 'e2['x]}} <-->
   decide{tc{btrue; 'e1}; t1. ifthenelse{ty_eq{'t1; 'ty}; tc{btrue; subst{bind{x. 'e2['x]}; a_tvar{'ty}}}; inr{it}}; x. inr{it}}
interactive_rw tc_app {| reduce |} :
   tc{btrue; e_app{'a1; 'a2}} <-->
   decide{tc{bfalse; 'a1}; tfun. decide{tc{bfalse; 'a2}; targ. tc_arrow{'tfun; 'targ}; x. inr{it}}; x. inr{it}}
interactive_rw tc_if {| reduce |} :
   tc{btrue; e_if{'a; 'e1; 'e2}} <-->
   decide{tc{bfalse; 'a}; tb. decide{tc{btrue; 'e1}; t1. decide{tc{btrue; 'e2}; t2.
      ifthenelse{band{ty_eq{'tb; ty_bool}; ty_eq{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}
interactive_rw tc_tvar {| reduce |} : tc{bfalse; a_tvar{'ty}} <--> inl{'ty}
interactive_rw tc_num_z {| reduce |} : tc{bfalse; num_z} <--> inl{ty_int}
interactive_rw tc_num_b0 {| reduce |} : tc{bfalse; num_b0{'n}} <--> inl{ty_int}
interactive_rw tc_num_b1 {| reduce |} : tc{bfalse; num_b1{'n}} <--> inl{ty_int}
interactive_rw tc_num_neg {| reduce |} : tc{bfalse; num_neg{'n}} <--> inl{ty_int}
interactive_rw tc_true {| reduce |} : tc{bfalse; a_true} <--> inl{ty_bool}
interactive_rw tc_false {| reduce |} : tc{bfalse; a_false} <--> inl{ty_bool}
interactive_rw tc_lam {| reduce |} :
   tc{bfalse; a_lam{'ty; x. 'e['x]}} <-->
   decide{tc{btrue; subst{bind{x. 'e['x]}; a_tvar{'ty}}}; t2. inl{ty_arrow{'ty; 't2}}; x. inr{it}}
interactive_rw tc_fix {| reduce |} :
   tc{bfalse; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <-->
   decide{tc{btrue; subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
      ifthenelse{ty_eq{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}
interactive_rw tc_prim2 {| reduce |} :
   ('p in Operator) -->
   tc{bfalse; a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}} <-->
   decide{tc{bfalse; 'a1}; t1. decide{tc{bfalse; 'a2}; t2. pty{'p; 't1; 't2}; x. inr{it}}; x. inr{it}}
interactive_rw tc_prim1 {| reduce |} :
   ('p in Operator) -->
   tc{bfalse; a_prim{'p; args_cons{'a1; args_nil}}} <-->
   decide{tc{bfalse; 'a1}; t1. pty1{'p; 't1}; x. inr{it}}
interactive_rw tc_arrow_arrow {| reduce |} : tc_arrow{ty_arrow{'a; 'b}; 't} <--> ifthenelse{ty_eq{'a; 't}; inl{'b}; inr{it}}
interactive_rw tc_arrow_int {| reduce |} : tc_arrow{ty_int; 't} <--> inr{it}
interactive_rw tc_arrow_bool {| reduce |} : tc_arrow{ty_bool; 't} <--> inr{it}

(* s7: each program's typing. *)
interactive_rw ty_k1 : tc{btrue; k1} <--> inl{ty_int}
interactive_rw ty_k2 : tc{btrue; k2} <--> inl{ty_int}
interactive_rw ty_k3 : tc{btrue; k3} <--> inl{ty_int}
interactive_rw ty_k4 : tc{btrue; k4} <--> inl{ty_int}
interactive_rw ty_k5 : tc{btrue; k5} <--> inl{ty_int}
