(*
 * O95 VIR L3, the MetaPRL arm: R1 and R7 (DECLARATIONS-L3 E4), by evaluating L2's checker tc2 with virl2_typing's
 * own reduce rewrites (E3: virl2_typing only; no virl2_sem*, virl2_cons*, virl2_adq1).
 * R1: (w:cap) ; {w} |-2 F : cap, and the same for U, read as tc2{1; 0 :: nil; subst{X; a_cvar{0}}} = inl{ty_cap}
 *     (stated here as the computational equality <-->, which gives the = form).
 * R7: tc2{1; 0 :: nil; subst{F7; a_cvar{0}}} = inr{it}, ill-typed: the world is not returned.
 *)
extends Virl3_prog

open Basic_tactics

(* occ on the forms L3's programs carry and virl2_typing's occ rewrites do not cover (prims over a_tvar, the args
 * list, the type atoms); each on occ_ret's template (unfold occ on both sides, reduce, compare).  Derived, 0 prims. *)
interactive_rw l3_occ_tvar {| reduce |} : occ{'k; a_tvar{'ty}} <--> bor{occ{'k; 'ty}; bfalse}
interactive_rw l3_occ_int {| reduce |} : occ{'k; ty_int} <--> bfalse
interactive_rw l3_occ_cap {| reduce |} : occ{'k; ty_cap} <--> bfalse
interactive_rw l3_occ_args_nil {| reduce |} : occ{'k; args_nil} <--> bfalse
interactive_rw l3_occ_args_cons {| reduce |} : occ{'k; args_cons{'a; 'r}} <--> bor{occ{'k; 'a}; bor{occ{'k; 'r}; bfalse}}
interactive_rw l3_occ_prim {| reduce |} : occ{'k; a_prim{'p; 'al}} <--> bor{occ{'k; mk_term{'p; nil}}; bor{occ{'k; 'al}; bfalse}}
interactive_rw l3_occ_add {| reduce |} : occ{'k; mk_term{add_op; nil}} <--> bfalse
interactive_rw l3_occ_sub {| reduce |} : occ{'k; mk_term{sub_op; nil}} <--> bfalse
interactive_rw l3_occ_mul {| reduce |} : occ{'k; mk_term{mul_op; nil}} <--> bfalse
interactive_rw l3_occ_lt {| reduce |} : occ{'k; mk_term{lt_op; nil}} <--> bfalse
interactive_rw l3_occ_le {| reduce |} : occ{'k; mk_term{le_op; nil}} <--> bfalse
interactive_rw l3_occ_eq {| reduce |} : occ{'k; mk_term{eq_op; nil}} <--> bfalse
interactive_rw l3_occ_and {| reduce |} : occ{'k; mk_term{and_op; nil}} <--> bfalse

(* pty on the seven prims L3's programs use (virl1_typing defines pty and states no rewrite for it).  Derived. *)
interactive_rw l3_pty_add {| reduce |} : pty{add_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l3_pty_sub {| reduce |} : pty{sub_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l3_pty_mul {| reduce |} : pty{mul_op; ty_int; ty_int} <--> inl{ty_int}
interactive_rw l3_pty_lt {| reduce |} : pty{lt_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw l3_pty_le {| reduce |} : pty{le_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw l3_pty_eq {| reduce |} : pty{eq_op; ty_int; ty_int} <--> inl{ty_bool}
interactive_rw l3_pty_and {| reduce |} : pty{and_op; ty_bool; ty_bool} <--> inl{ty_bool}

interactive_rw r1_F : tc2{1; 0 :: nil; subst{l3_F; a_cvar{0}}} <--> inl{ty_cap}
interactive_rw r1_U : tc2{1; 0 :: nil; subst{l3_U; a_cvar{0}}} <--> inl{ty_cap}
interactive_rw r7_F7 : tc2{1; 0 :: nil; subst{l3_F7; a_cvar{0}}} <--> inr{it}
