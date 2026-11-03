(*
 * O95 VIR L1, the MetaPRL arm, step 1-2: the terms of OBJECT-L1 s2 as
 * reflected terms (constructors over virl1_sig's operators), their display
 * forms in the object's concrete syntax, and the five programs K1-K5 of
 * inputs/L1-programs.md (vir dc44f150).
 *
 * A binder is a reflected binder: l1_lam's body is bind{x. e[x]}, and fix's
 * is bind{f. bind{x. e[f; x]}} (two binders).  Every binder carries its type
 * as a type term.  A program is closed: it is in BTerm{0}.
 *)
extends Virl1_sig
extends Virl1_bridge
extends Itt_hoas_bterm_wf
extends Itt_hoas_sequent_term_wf
extends Itt_hoas_normalize
extends Virl1_vars

open Basic_tactics

(* Types. *)
define unfold_ty_int : ty_int <--> mk_term{int_op; nil}
define unfold_ty_bool : ty_bool <--> mk_term{bool_op; nil}
define unfold_ty_arrow : ty_arrow{'t1; 't2} <--> mk_term{arrow_op; 't1 :: 't2 :: nil}

(* Integer literals (binary). *)
define unfold_num_z : num_z <--> mk_term{num_z_op; nil}
define unfold_num_b0 : num_b0{'n} <--> mk_term{num_b0_op; 'n :: nil}
define unfold_num_b1 : num_b1{'n} <--> mk_term{num_b1_op; 'n :: nil}
define unfold_num_neg : num_neg{'n} <--> mk_term{num_neg_op; 'n :: nil}

(* Atoms. *)
define unfold_a_true : a_true <--> mk_term{true_op; nil}
define unfold_a_false : a_false <--> mk_term{false_op; nil}
define unfold_args_nil : args_nil <--> mk_term{nil_op; nil}
define unfold_args_cons : args_cons{'a; 'r} <--> mk_term{cons_op; 'a :: 'r :: nil}
define unfold_a_prim : a_prim{'p; 'args} <--> mk_term{prim_op; mk_term{'p; nil} :: 'args :: nil}
define unfold_a_lam : a_lam{'ty; x. 'e['x]} <--> mk_term{lam_op; 'ty :: bind{x. 'e['x]} :: nil}
define unfold_a_fix : a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]} <-->
   mk_term{fix_op; 'ty1 :: 'ty2 :: bind{f. bind{x. 'e['f; 'x]}} :: nil}

(* Expressions. *)
define unfold_e_ret : e_ret{'a} <--> mk_term{ret_op; 'a :: nil}
define unfold_e_let : e_let{'ty; 'e1; x. 'e2['x]} <--> mk_term{let_op; 'ty :: 'e1 :: bind{x. 'e2['x]} :: nil}
define unfold_e_eff : e_eff{'ty; 'o; 'args; x. 'e['x]} <-->
   mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'args :: bind{x. 'e['x]} :: nil}
define unfold_e_app : e_app{'a1; 'a2} <--> mk_term{app_op; 'a1 :: 'a2 :: nil}
define unfold_e_if : e_if{'a; 'e1; 'e2} <--> mk_term{if_op; 'a :: 'e1 :: 'e2 :: nil}

(* Convenience: a binary pure-operator application p(a1, a2) and a unary one. *)
define unfold_a_prim2 : a_prim2{'p; 'a1; 'a2} <--> a_prim{'p; args_cons{'a1; args_cons{'a2; args_nil}}}
define unfold_a_prim1 : a_prim1{'p; 'a1} <--> a_prim{'p; args_cons{'a1; args_nil}}

(* Small literals used by K1-K5. *)
define unfold_lit0 : lit0 <--> num_z
define unfold_lit1 : lit1 <--> num_b1{num_z}
define unfold_lit2 : lit2 <--> num_b0{lit1}
define unfold_lit3 : lit3 <--> num_b1{lit1}
define unfold_lit4 : lit4 <--> num_b0{lit2}
define unfold_lit5 : lit5 <--> num_b1{lit2}
define unfold_lit7 : lit7 <--> num_b1{lit3}
define unfold_lit8 : lit8 <--> num_b0{lit4}
define unfold_lit10 : lit10 <--> num_b0{lit5}
define unfold_lit40 : lit40 <--> num_b0{num_b0{num_b0{lit5}}}

(* The five acceptance programs, inputs/L1-programs.md, verbatim in shape. *)
define unfold_k1 : k1 <-->
   e_let{ty_arrow{ty_int; ty_int};
         e_ret{a_fix{ty_int; ty_int; fact, n.
            e_if{a_prim2{le_op; 'n; lit0};
                 e_ret{lit1};
                 e_let{ty_int; e_app{'fact; a_prim2{sub_op; 'n; lit1}}; r.
                    e_ret{a_prim2{mul_op; 'n; 'r}}}}}};
         fact. e_app{'fact; lit5}}

define unfold_k2 : k2 <-->
   e_app{a_fix{ty_int; ty_int; loop, x. e_app{'loop; 'x}}; lit0}

define unfold_k3 : k3 <-->
   e_let{ty_arrow{ty_arrow{ty_int; ty_int}; ty_arrow{ty_int; ty_int}};
         e_ret{a_lam{ty_arrow{ty_int; ty_int}; f.
            e_ret{a_lam{ty_int; x. e_let{ty_int; e_app{'f; 'x}; y. e_app{'f; 'y}}}}}};
         twice. e_let{ty_arrow{ty_int; ty_int};
                      e_app{'twice; a_lam{ty_int; z. e_ret{a_prim2{add_op; 'z; lit1}}}};
                      g. e_app{'g; lit40}}}

define unfold_k4 : k4 <-->
   e_if{a_prim2{and_op; a_prim2{lt_op; lit1; lit2}; a_prim1{not_op; a_prim2{eq_op; lit3; lit4}}};
        e_ret{lit7};
        e_ret{lit8}}

define unfold_k5 : k5 <-->
   e_let{ty_arrow{ty_int; ty_arrow{ty_int; ty_int}};
         e_ret{a_fix{ty_int; ty_arrow{ty_int; ty_int}; sum, n.
            e_ret{a_lam{ty_int; acc.
               e_if{a_prim2{le_op; 'n; lit0};
                    e_ret{'acc};
                    e_let{ty_arrow{ty_int; ty_int}; e_app{'sum; a_prim2{sub_op; 'n; lit1}}; k.
                       e_app{'k; a_prim2{add_op; 'acc; 'n}}}}}}}};
         sum. e_let{ty_arrow{ty_int; ty_int}; e_app{'sum; lit10}; s. e_app{'s; lit0}}}

(* Display forms: OBJECT-L1 s2's concrete syntax. *)
dform ty_int_df : ty_int = `"int"
dform ty_bool_df : ty_bool = `"bool"
dform ty_arrow_df : ty_arrow{'t1; 't2} = `"(" slot{'t1} `" -> " slot{'t2} `")"
dform num_z_df : num_z = `"0b"
dform num_b0_df : num_b0{'n} = slot{'n} `"0"
dform num_b1_df : num_b1{'n} = slot{'n} `"1"
dform num_neg_df : num_neg{'n} = `"-" slot{'n}
dform a_true_df : a_true = `"true"
dform a_false_df : a_false = `"false"
dform a_prim2_df : a_prim2{'p; 'a1; 'a2} = slot{'p} `"(" slot{'a1} `", " slot{'a2} `")"
dform a_prim1_df : a_prim1{'p; 'a1} = slot{'p} `"(" slot{'a1} `")"
dform a_lam_df : a_lam{'ty; x. 'e} = `"(λ(" slot{'x} `":" slot{'ty} `"). " slot{'e} `")"
dform a_fix_df : a_fix{'ty1; 'ty2; f, x. 'e} =
   `"(fix " slot{'f} `"(" slot{'x} `":" slot{'ty1} `"):" slot{'ty2} `". " slot{'e} `")"
dform e_ret_df : e_ret{'a} = `"ret " slot{'a}
dform e_let_df : e_let{'ty; 'e1; x. 'e2} = `"let " slot{'x} `":" slot{'ty} `" = " slot{'e1} `" in " slot{'e2}
dform e_eff_df : e_eff{'ty; 'o; 'args; x. 'e} =
   `"let " slot{'x} `":" slot{'ty} `" <- " slot{'o} `"(" slot{'args} `") in " slot{'e}
dform e_app_df : e_app{'a1; 'a2} = slot{'a1} `" " slot{'a2}
dform e_if_df : e_if{'a; 'e1; 'e2} = `"if " slot{'a} `" then " slot{'e1} `" else " slot{'e2}
dform le_op_df : le_op = `"le"
dform lt_op_df : lt_op = `"lt"
dform eq_op_df : eq_op = `"eq"
dform add_op_df : add_op = `"add"
dform sub_op_df : sub_op = `"sub"
dform mul_op_df : mul_op = `"mul"
dform and_op_df : and_op = `"and"
dform or_op_df : or_op = `"or"
dform not_op_df : not_op = `"not"
dform lit0_df : lit0 = `"0"
dform lit1_df : lit1 = `"1"
dform lit2_df : lit2 = `"2"
dform lit3_df : lit3 = `"3"
dform lit4_df : lit4 = `"4"
dform lit5_df : lit5 = `"5"
dform lit7_df : lit7 = `"7"
dform lit8_df : lit8 = `"8"
dform lit10_df : lit10 = `"10"
dform lit40_df : lit40 = `"40"

(* Step 2: each program is a closed reflected term, and a term of L1's
   language over Sigma1. *)
interactive k1_closed {| intro [] |} : sequent { <H> >- k1 in BTerm{0} }
interactive k2_closed {| intro [] |} : sequent { <H> >- k2 in BTerm{0} }
interactive k3_closed {| intro [] |} : sequent { <H> >- k3 in BTerm{0} }
interactive k4_closed {| intro [] |} : sequent { <H> >- k4 in BTerm{0} }
interactive k5_closed {| intro [] |} : sequent { <H> >- k5 in BTerm{0} }
