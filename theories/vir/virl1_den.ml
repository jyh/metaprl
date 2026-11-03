(*
 * O95 VIR L1, the MetaPRL arm, step 6: the denotation of OBJECT-L1 s6
 * (vir dc44f150), one least fixed point over one value domain.
 *
 * Values are syntax (design A), so the domain is BTerm and the partial
 * results are bar{BTerm} (itt_bar, with adm_bterm from itt_bar_bterm).
 * den = fix{E. lambda{e. Phi(E)(e)}}: Phi unfolds the language one level, as
 * the object's table: ret a is <a>; let is STRICT (den{e1} must be a value
 * before it is substituted); application unrolls lambda and fix; if selects.
 * Undefined is divergence (l1bot).  The unfolding equation den = Phi(den) is
 * computational: fix{f. b[f]} ~ b[fix{f. b[f]}], no side condition.
 *)
extends Virl1_step
extends Itt_bar_bterm

open Basic_tactics

define unfold_l1bot : l1bot <--> fix{x. 'x}

define unfold_is_fun : is_fun{'v} <-->
   dest_bterm{'v; l, r. bfalse; d, op, st. bor{is_same_op{'op; lam_op}; is_same_op{'op; fix_op}}}

define unfold_is_val : is_val{'v} <--> bor{is_num{'v}; bor{is_bool{'v}; is_fun{'v}}}

(* Phi, with E for the meaning of a smaller (or unrolled) expression. *)
define unfold_l1phi : l1phi{'E; 'e} <-->
   dest_bterm{'e; l, r. l1bot; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; decide{aeval{hd{'st}}; v. 'v; x. l1bot};
      ifthenelse{is_same_op{'op; let_op};
         weak_dest_terms{'E hd{tl{'st}}; 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}; y. 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v.
            dest_bterm{'f; l2, r2. l1bot; d2, op2, st2.
               ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'v};
               ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'f}; 'v};
               l1bot}}};
            x. l1bot}; x. l1bot};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval{hd{'st}}; v.
            ifthenelse{is_true{'v}; 'E hd{tl{'st}};
            ifthenelse{is_false{'v}; 'E hd{tl{tl{'st}}}; l1bot}}; x. l1bot};
      l1bot}}}}}

(* The meaning: the least fixed point of Phi. *)
define unfold_den : den{'e} <--> fix{E. lambda{e. l1phi{'E; 'e}}} 'e

(* Applying a function value inside the meaning (equations only). *)
define unfold_dapp : dapp{'f; 'v} <-->
   dest_bterm{'f; l, r. l1bot; d, op, st.
      ifthenelse{is_same_op{'op; lam_op}; den{subst{hd{tl{'st}}; 'v}};
      ifthenelse{is_same_op{'op; fix_op}; den{subst{subst{hd{tl{tl{'st}}}; 'f}; 'v}};
      l1bot}}}

(* Strict sequencing, for the let clause (OBJECT-L1 s6: E(e1) >>= v -> E(e2[v/x])): w is forced to weak head
   normal form by ONE weak_dest_terms (Itt_hoas_base: a decide on the bterm, which is inr{pair} when closed), then
   substituted.  Until
   2026-11-03 04:4x this was ifthenelse{is_val{w}; ...; l1bot}, which inspects a partial result through the whole
   reflection encoding and so could not be typed in bar without a strictness rule per eliminator; the force needs
   one (bar_decide, itt_bar_strict).  Its equations still fire only on a value. *)
define unfold_den_seq : den_seq{'w; 'b} <--> weak_dest_terms{'w; den{subst{'b; 'w}}; y. den{subst{'b; 'w}}}

(* Selection, for the if clause: its equations fire only on a decided boolean,
   so a computation never reduces the meaning of the branch not taken. *)
define unfold_den_sel : den_sel{'r; 'e1; 'e2} <-->
   decide{'r; v. ifthenelse{is_true{'v}; den{'e1}; ifthenelse{is_false{'v}; den{'e2}; l1bot}}; x. l1bot}

(* THE UNFOLDING EQUATION, at every expression: den{e} ~ Phi(den)(e). *)
interactive_rw den_unfold : den{'e} <--> l1phi{lambda{e. den{'e}}; 'e}

(* Phi's clauses as equations on the meaning. *)
interactive_rw den_ret {| reduce |} : den{e_ret{'a}} <--> decide{aeval{'a}; v. 'v; x. l1bot}
interactive_rw den_let {| reduce |} :
   den{e_let{'ty; 'e1; x. 'e2['x]}} <--> den_seq{den{'e1}; bind{x. 'e2['x]}}
interactive_rw den_app {| reduce |} :
   den{e_app{'a1; 'a2}} <-->
   decide{aeval{'a1}; f. decide{aeval{'a2}; v. dapp{'f; 'v}; x. l1bot}; x. l1bot}
interactive_rw dapp_lam {| reduce |} :
   dapp{a_lam{'ty; x. 'e['x]}; 'v} <--> den{subst{bind{x. 'e['x]}; 'v}}
interactive_rw dapp_fix {| reduce |} :
   dapp{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}; 'v} <-->
   den{subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}; 'v}}
interactive_rw den_if {| reduce |} :
   den{e_if{'a; 'e1; 'e2}} <--> den_sel{aeval{'a}; 'e1; 'e2}
interactive_rw den_sel_true {| reduce |} : den_sel{inl{a_true}; 'e1; 'e2} <--> den{'e1}
interactive_rw den_sel_false {| reduce |} : den_sel{inl{a_false}; 'e1; 'e2} <--> den{'e2}

interactive_rw is_val_venc {| reduce |} : ('i in int) --> is_val{venc{'i}} <--> btrue
interactive_rw is_val_true {| reduce |} : is_val{a_true} <--> btrue
interactive_rw is_val_false {| reduce |} : is_val{a_false} <--> btrue
interactive_rw is_val_lam {| reduce |} : is_val{a_lam{'ty; x. 'e['x]}} <--> btrue
interactive_rw is_val_fix {| reduce |} : is_val{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> btrue

interactive_rw den_seq_venc {| reduce |} : ('i in int) --> den_seq{venc{'i}; 'b} <--> den{subst{'b; venc{'i}}}
interactive_rw den_seq_num_z {| reduce |} : den_seq{num_z; 'b} <--> den{subst{'b; num_z}}
interactive_rw den_seq_num_b0 {| reduce |} : den_seq{num_b0{'n}; 'b} <--> den{subst{'b; num_b0{'n}}}
interactive_rw den_seq_num_b1 {| reduce |} : den_seq{num_b1{'n}; 'b} <--> den{subst{'b; num_b1{'n}}}
interactive_rw den_seq_num_neg {| reduce |} : den_seq{num_neg{'n}; 'b} <--> den{subst{'b; num_neg{'n}}}
interactive_rw den_seq_true {| reduce |} : den_seq{a_true; 'b} <--> den{subst{'b; a_true}}
interactive_rw den_seq_false {| reduce |} : den_seq{a_false; 'b} <--> den{subst{'b; a_false}}
interactive_rw den_seq_lam {| reduce |} : den_seq{a_lam{'ty; x. 'e['x]}; 'b} <--> den{subst{'b; a_lam{'ty; x. 'e['x]}}}
interactive_rw den_seq_fix {| reduce |} : den_seq{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}; 'b} <--> den{subst{'b; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}}

(* W5: the meanings of the terminating programs. *)
interactive_rw k4_den : den{k4} <--> lit7
interactive_rw k3_den : den{k3} <--> venc{42}
interactive_rw k1_den : den{k1} <--> venc{120}
interactive_rw k5_den : den{k5} <--> venc{55}
