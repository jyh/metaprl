(*
 * O95 VIR L1, the MetaPRL arm, step 3: the call-by-value small-step
 * semantics of OBJECT-L1 s3 (vir dc44f150) on closed expressions.
 *
 * ENCODING, declared: the six rules are the clauses of a step FUNCTION
 * l1step{e} : BTerm + unit (fix + dest_bterm, as aeval), and the relation is
 * DEFINED from it: e --> e' iff l1step{e} = inl{e'}.  It is defined, never
 * primitive; determinism holds by construction (a function), and each rule
 * of the object is one reduction equation below (step_let_ret ... step_if_f).
 * e -->* e' is DEFINED as: some n iterations of l1step reach inl{e'}.
 *)
extends Virl1_eval

open Basic_tactics

(* Applying a function value to a value: [app-lam] and [app-fix]. *)
define unfold_app_val : app_val{'f; 'v} <-->
   dest_bterm{'f; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lam_op}; inl{subst{hd{tl{'st}}; 'v}};
      ifthenelse{is_same_op{'op; fix_op}; inl{subst{subst{hd{tl{tl{'st}}}; 'f}; 'v}};
      inr{it}}}}

define unfold_l1step : l1step{'e} <-->
   fix{s. lambda{e. dest_bterm{'e; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval{hd{'st1}}; v. inl{subst{hd{tl{tl{'st}}}; 'v}}; x. inr{it}};
               decide{'s hd{tl{'st}}; e1. inl{mk_term{let_op; hd{'st} :: 'e1 :: hd{tl{tl{'st}}} :: nil}}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v. app_val{'f; 'v}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{hd{tl{'st}}};
            ifthenelse{is_false{'v}; inl{hd{tl{tl{'st}}}}; inr{it}}}; x. inr{it}};
      inr{it}}}}}}} 'e

(* n steps from e. *)
define unfold_l1iter : l1iter{'n; 'e} <-->
   ind{'n; inl{'e}; k, r. decide{'r; e1. ifthenelse{is_terminal{'e1}; inl{'e1}; l1step{'e1}}; x. inr{it}}}

define unfold_is_terminal : is_terminal{'e} <-->
   dest_bterm{'e; l, r. bfalse; d, op, st. is_same_op{'op; ret_op}}

(* The value a reached ret returns. *)
define unfold_retval : retval{'e} <-->
   dest_bterm{'e; l, r. inr{it}; d, op, st. ifthenelse{is_same_op{'op; ret_op}; aeval{hd{'st}}; inr{it}}}

define unfold_l1run : l1run{'n; 'e} <--> decide{l1iter{'n; 'e}; e1. retval{'e1}; x. inr{it}}

(* The rules, one equation each. *)
interactive_rw step_ret {| reduce |} : l1step{e_ret{'a}} <--> inr{it}

interactive_rw step_let_ret {| reduce |} :
   l1step{e_let{'ty; e_ret{'a}; x. 'e2['x]}} <-->
   decide{aeval{'a}; v. inl{subst{bind{x. 'e2['x]}; 'v}}; x. inr{it}}

interactive_rw step_let_let {| reduce |} :
   l1step{e_let{'ty; e_let{'ty1; 'e1; y. 'e3['y]}; x. 'e2['x]}} <-->
   decide{l1step{e_let{'ty1; 'e1; y. 'e3['y]}}; e. inl{e_let{'ty; 'e; x. 'e2['x]}}; x. inr{it}}

interactive_rw step_let_app {| reduce |} :
   l1step{e_let{'ty; e_app{'a1; 'a2}; x. 'e2['x]}} <-->
   decide{l1step{e_app{'a1; 'a2}}; e. inl{e_let{'ty; 'e; x. 'e2['x]}}; x. inr{it}}

interactive_rw step_let_if {| reduce |} :
   l1step{e_let{'ty; e_if{'a; 'e1; 'e3}; x. 'e2['x]}} <-->
   decide{l1step{e_if{'a; 'e1; 'e3}}; e. inl{e_let{'ty; 'e; x. 'e2['x]}}; x. inr{it}}

interactive_rw step_app {| reduce |} :
   l1step{e_app{'a1; 'a2}} <-->
   decide{aeval{'a1}; f. decide{aeval{'a2}; v. app_val{'f; 'v}; x. inr{it}}; x. inr{it}}

interactive_rw app_val_lam {| reduce |} :
   app_val{a_lam{'ty; x. 'e['x]}; 'v} <--> inl{subst{bind{x. 'e['x]}; 'v}}

interactive_rw app_val_fix {| reduce |} :
   app_val{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}; 'v} <-->
   inl{subst{subst{bind{f. bind{x. 'e['f; 'x]}}; a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}; 'v}}

interactive_rw step_if {| reduce |} :
   l1step{e_if{'a; 'e1; 'e2}} <-->
   decide{aeval{'a}; v. ifthenelse{is_true{'v}; inl{'e1}; ifthenelse{is_false{'v}; inl{'e2}; inr{it}}}; x. inr{it}}

interactive_rw is_true_true {| reduce |} : is_true{a_true} <--> btrue
interactive_rw is_true_false {| reduce |} : is_true{a_false} <--> bfalse
interactive_rw is_false_false {| reduce |} : is_false{a_false} <--> btrue

interactive_rw is_false_true {| reduce |} : is_false{a_true} <--> bfalse
interactive_rw is_num_z {| reduce |} : is_num{num_z} <--> btrue
interactive_rw is_num_b0 {| reduce |} : is_num{num_b0{'n}} <--> btrue
interactive_rw is_num_b1 {| reduce |} : is_num{num_b1{'n}} <--> btrue
interactive_rw is_num_neg {| reduce |} : is_num{num_neg{'n}} <--> btrue
interactive_rw is_bool_true {| reduce |} : is_bool{a_true} <--> btrue
interactive_rw is_bool_false {| reduce |} : is_bool{a_false} <--> btrue

(* The round trip as rewrites, for computing traces. *)
interactive_rw vdec_venc_sq {| reduce |} : ('i in int) --> vdec{venc{'i}} <--> 'i

interactive_rw is_num_vencn : ('n in nat) --> is_num{vencn{'n}} <--> btrue

interactive_rw is_num_venc {| reduce |} : ('i in int) --> is_num{venc{'i}} <--> btrue

interactive_rw is_terminal_ret {| reduce |} : is_terminal{e_ret{'a}} <--> btrue
interactive_rw is_terminal_let {| reduce |} : is_terminal{e_let{'ty; 'e1; x. 'e2['x]}} <--> bfalse
interactive_rw is_terminal_app {| reduce |} : is_terminal{e_app{'a1; 'a2}} <--> bfalse
interactive_rw is_terminal_if {| reduce |} : is_terminal{e_if{'a; 'e1; 'e2}} <--> bfalse
interactive_rw retval_ret {| reduce |} : retval{e_ret{'a}} <--> aeval{'a}

interactive_rw aeval_vencn : ('n in nat) --> aeval{vencn{'n}} <--> inl{vencn{'n}}
interactive_rw aeval_venc {| reduce |} : ('i in int) --> aeval{venc{'i}} <--> inl{venc{'i}}

(* K4, the first trace: one step to ret 7. *)
interactive_rw k4_steps1 : l1iter{1; k4} <--> inl{e_ret{lit7}}
interactive_rw k4_run : l1run{3; k4} <--> inl{lit7}
interactive_rw k3_run : l1run{10; k3} <--> inl{venc{42}}
interactive_rw k5_run : l1run{80; k5} <--> inl{venc{55}}
interactive_rw k1_run : l1run{40; k1} <--> inl{venc{120}}
