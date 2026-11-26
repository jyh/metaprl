(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1 (part 1): A-normal form for L2
 * (seat brief 2026-11-25-mojave-O95-iii-S1-design.md; fork S1-F0 (b)).
 *
 * anf{e} flattens every bound expression that is itself a binder:
 *    let x <- (let y <- e1 in e3) in e2     ==>  let y <- e1 in (let x <- e3 in e2)
 *    let x <- (y <- o(args); e3) in e2      ==>  y <- o(args); (let x <- e3 in e2)
 * and recurses into let bodies, effect continuations, both arms of an if, and the
 * bodies of lam / fix atoms in ret and app positions (a function's body is
 * reached by an application step, so it must already be flat).  Every other
 * atom is left as it is.  The y-binder moves outward; e2 does not mention y, and
 * in this HOAS encoding bind{y. ...} places e2 under the new binder unchanged.
 *
 * anfk{k; t} is one fix for both sorts: k = 0 an expression, k = 1 an atom.
 *
 * THE THEOREM OF THIS PART (stated before its proof): anf is a LOCKSTEP
 * simulation of -->2 on configurations, so a let-flattened program takes
 * exactly the same steps as its source:
 *    l2step{(e, s)} = inl{(e1, s1)}  ==>  l2step{(anf{e}, s)} = inl{(anf{e1}, s1)}
 *    l2step{(e, s)} = inr{it}        ==>  l2step{(anf{e}, s)} = inr{it}
 * under fo2 (C2 (a)), on closed configurations.  It rests on one commutation
 * lemma: anf{t[v/x]} = anf{t}[anfv{v}/x] for a value v.
 *)
extends Virl2_step

open Basic_tactics

(* Weakening for the rotations (S1-F4 (a), head 185): wk{d; t} inserts one unused binder at position d. A depth-d type
 * becomes depth d+1 with a new innermost binder; a depth-(d+1) let body becomes depth d+2 with the new binder just
 * outside its own. It is structural (a variable outside the insertion point keeps its index l and gains one on its right;
 * one inside moves to l + 1), so every lemma about wk is a structural induction. *)
define unfold_wk : wk{'d; 't} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. ifthenelse{lt_bool{'l; 'd}; var{'l; 'r +@ 1}; var{'l +@ 1; 'r}};
      d1, op, st. mk_bterm{'d1 +@ 1; 'op; map{x. 'f 'x; 'st}}}}} 't

(* anfk is DEPTH-AWARE (S1-F4 (a), finding M-S1-2): it recurses on a child bterm at that child's own depth, never
 * by substituting a meta-variable, rebuilds with mk_bterm at the node's depth d, and returns a variable unchanged.
 * So the output of a BTerm{n} is a BTerm{n} (no stuck anfk at a bound leaf). *)
(* S1-F7 (a), M-S1-6: anf is a CONGRUENCE. Every child not treated specially gets anfk{1}, and a node whose op is not an
 * expression op (let, eff, if, ret, app) takes the atom branch at EITHER sort, so anfk{0; v} ~ anfk{1; v} at every atom
 * node. The atom branch is written twice (once under k = 1, once as the expression sort's default) so that the case
 * structure is the S1-F6 one: the test on k comes first. *)
define unfold_is_eop : is_eop{'op} <-->
   bor{is_same_op{'op; let_op}; bor{is_same_op{'op; eff_op}; bor{is_same_op{'op; if_op}; bor{is_same_op{'op; ret_op}; is_same_op{'op; app_op}}}}}

define unfold_anfk : anfk{'k; 't} <-->
   fix{f. lambda{k. lambda{t. dest_bterm{'t; l, r. 't; d, op, st.
   ifthenelse{beq_int{'k; 1};
      ifthenelse{is_same_op{'op; lam_op};
            mk_bterm{'d; lam_op; ('f 1) hd{'st} :: ('f 0) hd{tl{'st}} :: nil};
         ifthenelse{is_same_op{'op; fix_op};
            mk_bterm{'d; fix_op; ('f 1) hd{'st} :: ('f 1) hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil};
            mk_bterm{'d; 'op; map{x. ('f 1) 'x; 'st}}}};
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. mk_bterm{'d; let_op; ('f 1) hd{'st} :: hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; let_op};
               ('f 0) mk_bterm{'d; let_op; hd{'st1} :: hd{tl{'st1}} ::
                  mk_bterm{'d +@ 1; let_op; wk{'d; hd{'st}} :: hd{tl{tl{'st1}}} :: wk{'d; hd{tl{tl{'st}}}} :: nil} :: nil};
            ifthenelse{is_same_op{'op1; eff_op};
               ('f 0) mk_bterm{'d; eff_op; hd{'st1} :: hd{tl{'st1}} :: hd{tl{tl{'st1}}} ::
                  mk_bterm{'d +@ 1; let_op; wk{'d; hd{'st}} :: hd{tl{tl{tl{'st1}}}} :: wk{'d; hd{tl{tl{'st}}}} :: nil} :: nil};
               mk_bterm{'d; let_op; ('f 1) hd{'st} :: ('f 0) hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil}}}};
      ifthenelse{is_same_op{'op; eff_op};
         mk_bterm{'d; eff_op; ('f 1) hd{'st} :: ('f 1) hd{tl{'st}} :: ('f 1) hd{tl{tl{'st}}} :: ('f 0) hd{tl{tl{tl{'st}}}} :: nil};
      ifthenelse{is_same_op{'op; if_op};
         mk_bterm{'d; if_op; ('f 1) hd{'st} :: ('f 0) hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil};
      ifthenelse{is_same_op{'op; ret_op};
         mk_bterm{'d; ret_op; ('f 1) hd{'st} :: nil};
      ifthenelse{is_same_op{'op; app_op};
         mk_bterm{'d; app_op; ('f 1) hd{'st} :: ('f 1) hd{tl{'st}} :: nil};
      ifthenelse{is_same_op{'op; lam_op};
            mk_bterm{'d; lam_op; ('f 1) hd{'st} :: ('f 0) hd{tl{'st}} :: nil};
         ifthenelse{is_same_op{'op; fix_op};
            mk_bterm{'d; fix_op; ('f 1) hd{'st} :: ('f 1) hd{tl{'st}} :: ('f 0) hd{tl{tl{'st}}} :: nil};
            mk_bterm{'d; 'op; map{x. ('f 1) 'x; 'st}}}}}}}}}}}}}} 'k 't

define unfold_anf : anf{'e} <--> anfk{0; 'e}
define unfold_anfv : anfv{'a} <--> anfk{1; 'a}

(* mk_term is mk_bterm at depth 0 (a HOAS program reaches the depth-general equations through it). *)
interactive_rw anf_mkt : mk_term{'op; 'st} <--> mk_bterm{0; 'op; 'st}

interactive_rw wkd_var {| reduce |} :
   ('l in nat) --> ('r in nat) -->
   wk{'d; var{'l; 'r}} <--> ifthenelse{lt_bool{'l; 'd}; var{'l; 'r +@ 1}; var{'l +@ 1; 'r}}

interactive_rw wkd_mk {| reduce |} :
   ('d1 in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d1; shape{'op}; 'st}) -->
   wk{'d; mk_bterm{'d1; 'op; 'st}} <--> mk_bterm{'d1 +@ 1; 'op; map{x. wk{'d; 'x}; 'st}}

(* A HOAS binder over a node is that node one level deeper (explicit child lists, so a child may mention x), and the
 * HOAS identity binder is the variable var{0; 0}. *)
interactive_rw anf_hbv : bind{x. 'x} <--> var{0; 0}
interactive_rw anf_hbv1 : bind{x. bind{y. 'x}} <--> var{0; 1}
interactive_rw anf_hb0 : ('n in nat) --> bind{x. mk_bterm{'n; 'op; nil}} <--> mk_bterm{'n +@ 1; 'op; nil}
interactive_rw anf_hb1 : ('n in nat) -->
   bind{x. mk_bterm{'n; 'op; 'a1['x] :: nil}} <--> mk_bterm{'n +@ 1; 'op; bind{x. 'a1['x]} :: nil}
interactive_rw anf_hb2 : ('n in nat) -->
   bind{x. mk_bterm{'n; 'op; 'a1['x] :: 'a2['x] :: nil}} <--> mk_bterm{'n +@ 1; 'op; bind{x. 'a1['x]} :: bind{x. 'a2['x]} :: nil}
interactive_rw anf_hb3 : ('n in nat) -->
   bind{x. mk_bterm{'n; 'op; 'a1['x] :: 'a2['x] :: 'a3['x] :: nil}} <-->
   mk_bterm{'n +@ 1; 'op; bind{x. 'a1['x]} :: bind{x. 'a2['x]} :: bind{x. 'a3['x]} :: nil}
interactive_rw anf_hb4 : ('n in nat) -->
   bind{x. mk_bterm{'n; 'op; 'a1['x] :: 'a2['x] :: 'a3['x] :: 'a4['x] :: nil}} <-->
   mk_bterm{'n +@ 1; 'op; bind{x. 'a1['x]} :: bind{x. 'a2['x]} :: bind{x. 'a3['x]} :: bind{x. 'a4['x]} :: nil}

(************************************************************************
 * anf by equations at ANY depth d (S1-F4 (a)): one per form, over mk_bterm{d; op; ...}.
 * A HOAS form reaches these through bind_mkbterm (bind{x. mk_bterm{n; op; l}} = mk_bterm{n+1; op; bind_list l}).
 *)
interactive_rw anfd_var {| reduce |} :
   ('l in nat) --> ('r in nat) -->
   anfk{'k; var{'l; 'r}} <--> var{'l; 'r}

interactive_rw anfd_ret {| reduce |} :
   ('d in nat) --> ('a :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{ret_op}; 'a :: nil}) -->
   anfk{0; mk_bterm{'d; ret_op; 'a :: nil}} <--> mk_bterm{'d; ret_op; anfk{1; 'a} :: nil}

interactive_rw anfd_app {| reduce |} :
   ('d in nat) --> ('a1 :: 'a2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{app_op}; 'a1 :: 'a2 :: nil}) -->
   anfk{0; mk_bterm{'d; app_op; 'a1 :: 'a2 :: nil}} <--> mk_bterm{'d; app_op; anfk{1; 'a1} :: anfk{1; 'a2} :: nil}

interactive_rw anfd_if {| reduce |} :
   ('d in nat) --> ('a :: 'e1 :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{if_op}; 'a :: 'e1 :: 'e2 :: nil}) -->
   anfk{0; mk_bterm{'d; if_op; 'a :: 'e1 :: 'e2 :: nil}} <--> mk_bterm{'d; if_op; anfk{1; 'a} :: anfk{0; 'e1} :: anfk{0; 'e2} :: nil}

interactive_rw anfd_eff {| reduce |} :
   ('d in nat) --> ('ty :: 'o :: 'al :: 'c :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{eff_op}; 'ty :: 'o :: 'al :: 'c :: nil}) -->
   anfk{0; mk_bterm{'d; eff_op; 'ty :: 'o :: 'al :: 'c :: nil}} <--> mk_bterm{'d; eff_op; anfk{1; 'ty} :: anfk{1; 'o} :: anfk{1; 'al} :: anfk{0; 'c} :: nil}

interactive_rw anfd_let_let {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; let_op; 'ty1 :: 'e1 :: 'e3 :: nil} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; let_op; 'ty1 :: 'e1 :: 'e3 :: nil} :: 'e2 :: nil}) -->
   ('ty1 :: 'e1 :: 'e3 :: nil in list{BTerm}) --> (compatible_shapes{'d1; shape{let_op}; 'ty1 :: 'e1 :: 'e3 :: nil}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; let_op; 'ty1 :: 'e1 :: 'e3 :: nil} :: 'e2 :: nil}} <-->
   anfk{0; mk_bterm{'d; let_op; 'ty1 :: 'e1 :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e3 :: wk{'d; 'e2} :: nil} :: nil}}

interactive_rw anfd_let_eff {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; eff_op; 'ty1 :: 'o :: 'al :: 'e3 :: nil} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; eff_op; 'ty1 :: 'o :: 'al :: 'e3 :: nil} :: 'e2 :: nil}) -->
   ('ty1 :: 'o :: 'al :: 'e3 :: nil in list{BTerm}) --> (compatible_shapes{'d1; shape{eff_op}; 'ty1 :: 'o :: 'al :: 'e3 :: nil}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; eff_op; 'ty1 :: 'o :: 'al :: 'e3 :: nil} :: 'e2 :: nil}} <-->
   anfk{0; mk_bterm{'d; eff_op; 'ty1 :: 'o :: 'al :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e3 :: wk{'d; 'e2} :: nil} :: nil}}

interactive_rw anfd_let_ret {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; ret_op; 'st1} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; ret_op; 'st1} :: 'e2 :: nil}) -->
   ('st1 in list{BTerm}) --> (compatible_shapes{'d1; shape{ret_op}; 'st1}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; ret_op; 'st1} :: 'e2 :: nil}} <-->
   mk_bterm{'d; let_op; anfk{1; 'ty} :: anfk{0; mk_bterm{'d1; ret_op; 'st1}} :: anfk{0; 'e2} :: nil}

interactive_rw anfd_let_app {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; app_op; 'st1} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; app_op; 'st1} :: 'e2 :: nil}) -->
   ('st1 in list{BTerm}) --> (compatible_shapes{'d1; shape{app_op}; 'st1}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; app_op; 'st1} :: 'e2 :: nil}} <-->
   mk_bterm{'d; let_op; anfk{1; 'ty} :: anfk{0; mk_bterm{'d1; app_op; 'st1}} :: anfk{0; 'e2} :: nil}

interactive_rw anfd_let_if {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; if_op; 'st1} :: 'e2 :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; if_op; 'st1} :: 'e2 :: nil}) -->
   ('st1 in list{BTerm}) --> (compatible_shapes{'d1; shape{if_op}; 'st1}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; if_op; 'st1} :: 'e2 :: nil}} <-->
   mk_bterm{'d; let_op; anfk{1; 'ty} :: anfk{0; mk_bterm{'d1; if_op; 'st1}} :: anfk{0; 'e2} :: nil}

interactive_rw anfdv_lam {| reduce |} :
   ('d in nat) --> ('ty :: 'b :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{lam_op}; 'ty :: 'b :: nil}) -->
   anfk{1; mk_bterm{'d; lam_op; 'ty :: 'b :: nil}} <--> mk_bterm{'d; lam_op; anfk{1; 'ty} :: anfk{0; 'b} :: nil}

interactive_rw anfdv_fix {| reduce |} :
   ('d in nat) --> ('ty1 :: 'ty2 :: 'b :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{fix_op}; 'ty1 :: 'ty2 :: 'b :: nil}) -->
   anfk{1; mk_bterm{'d; fix_op; 'ty1 :: 'ty2 :: 'b :: nil}} <--> mk_bterm{'d; fix_op; anfk{1; 'ty1} :: anfk{1; 'ty2} :: anfk{0; 'b} :: nil}

interactive_rw anfdv_cons {| reduce |} :
   ('d in nat) --> ('a :: 'l :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{cons_op}; 'a :: 'l :: nil}) -->
   anfk{1; mk_bterm{'d; cons_op; 'a :: 'l :: nil}} <--> mk_bterm{'d; cons_op; anfk{1; 'a} :: anfk{1; 'l} :: nil}

interactive_rw anfdv_prim {| reduce |} :
   ('d in nat) --> ('p :: 'al :: nil in list{BTerm}) --> (compatible_shapes{'d; shape{prim_op}; 'p :: 'al :: nil}) -->
   anfk{1; mk_bterm{'d; prim_op; 'p :: 'al :: nil}} <--> mk_bterm{'d; prim_op; anfk{1; 'p} :: anfk{1; 'al} :: nil}

interactive_rw anfdv_num_z {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{num_z_op}; 'st}) -->
   anfk{1; mk_bterm{'d; num_z_op; 'st}} <--> mk_bterm{'d; num_z_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_num_b0 {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{num_b0_op}; 'st}) -->
   anfk{1; mk_bterm{'d; num_b0_op; 'st}} <--> mk_bterm{'d; num_b0_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_num_b1 {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{num_b1_op}; 'st}) -->
   anfk{1; mk_bterm{'d; num_b1_op; 'st}} <--> mk_bterm{'d; num_b1_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_num_neg {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{num_neg_op}; 'st}) -->
   anfk{1; mk_bterm{'d; num_neg_op; 'st}} <--> mk_bterm{'d; num_neg_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_true {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{true_op}; 'st}) -->
   anfk{1; mk_bterm{'d; true_op; 'st}} <--> mk_bterm{'d; true_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_false {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{false_op}; 'st}) -->
   anfk{1; mk_bterm{'d; false_op; 'st}} <--> mk_bterm{'d; false_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_unit_val {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{unit_val_op}; 'st}) -->
   anfk{1; mk_bterm{'d; unit_val_op; 'st}} <--> mk_bterm{'d; unit_val_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_capv {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{capv_op}; 'st}) -->
   anfk{1; mk_bterm{'d; capv_op; 'st}} <--> mk_bterm{'d; capv_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_nil {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{nil_op}; 'st}) -->
   anfk{1; mk_bterm{'d; nil_op; 'st}} <--> mk_bterm{'d; nil_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_arrow {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{arrow_op}; 'st}) -->
   anfk{1; mk_bterm{'d; arrow_op; 'st}} <--> mk_bterm{'d; arrow_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_int {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{int_op}; 'st}) -->
   anfk{1; mk_bterm{'d; int_op; 'st}} <--> mk_bterm{'d; int_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_bool {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{bool_op}; 'st}) -->
   anfk{1; mk_bterm{'d; bool_op; 'st}} <--> mk_bterm{'d; bool_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_add {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{add_op}; 'st}) -->
   anfk{1; mk_bterm{'d; add_op; 'st}} <--> mk_bterm{'d; add_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_sub {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{sub_op}; 'st}) -->
   anfk{1; mk_bterm{'d; sub_op; 'st}} <--> mk_bterm{'d; sub_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_mul {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{mul_op}; 'st}) -->
   anfk{1; mk_bterm{'d; mul_op; 'st}} <--> mk_bterm{'d; mul_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_lt {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{lt_op}; 'st}) -->
   anfk{1; mk_bterm{'d; lt_op; 'st}} <--> mk_bterm{'d; lt_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_le {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{le_op}; 'st}) -->
   anfk{1; mk_bterm{'d; le_op; 'st}} <--> mk_bterm{'d; le_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_eq {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{eq_op}; 'st}) -->
   anfk{1; mk_bterm{'d; eq_op; 'st}} <--> mk_bterm{'d; eq_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_and {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{and_op}; 'st}) -->
   anfk{1; mk_bterm{'d; and_op; 'st}} <--> mk_bterm{'d; and_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_or {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{or_op}; 'st}) -->
   anfk{1; mk_bterm{'d; or_op; 'st}} <--> mk_bterm{'d; or_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_not {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{not_op}; 'st}) -->
   anfk{1; mk_bterm{'d; not_op; 'st}} <--> mk_bterm{'d; not_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_unit {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{unit_op}; 'st}) -->
   anfk{1; mk_bterm{'d; unit_op; 'st}} <--> mk_bterm{'d; unit_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_cap {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{cap_op}; 'st}) -->
   anfk{1; mk_bterm{'d; cap_op; 'st}} <--> mk_bterm{'d; cap_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_alloc {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{alloc_op}; 'st}) -->
   anfk{1; mk_bterm{'d; alloc_op; 'st}} <--> mk_bterm{'d; alloc_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_load {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{load_op}; 'st}) -->
   anfk{1; mk_bterm{'d; load_op; 'st}} <--> mk_bterm{'d; load_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_store {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{store_op}; 'st}) -->
   anfk{1; mk_bterm{'d; store_op; 'st}} <--> mk_bterm{'d; store_op; map{x. anfk{1; 'x}; 'st}}

interactive_rw anfdv_free {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{free_op}; 'st}) -->
   anfk{1; mk_bterm{'d; free_op; 'st}} <--> mk_bterm{'d; free_op; map{x. anfk{1; 'x}; 'st}}

(************************************************************************
 * Concrete checks (the definition computes as the header says).
 *)
define unfold_c1t1 : c1t1 <-->
   e_let{ty_int; e_let{ty_int; e_ret{lit1}; y. e_ret{'y}}; x. e_ret{'x}}
(* The flattening carries the bound variables unchanged (M-S1-2: the head-184 definition left anfv{y} there). *)
define unfold_c1t1f : c1t1f <-->
   e_let{ty_int; e_ret{lit1}; y. e_let{ty_int; e_ret{'y}; x. e_ret{'x}}}
define unfold_l2t1a : l2t1a <-->
   e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
   e_eff{ty_int; store_op; args_cons{'c; args_cons{lit0; args_cons{lit7; args_nil}}}; c2.
   e_eff{ty_int; load_op; args_cons{'c2; args_cons{lit0; args_nil}}; v.
   e_eff{ty_int; free_op; args_cons{'c2; args_nil}; u. e_ret{'v}}}}}

interactive c1t1_anf : sequent { <H> >- anf{c1t1} ~ c1t1f }
interactive c1t1_run : sequent { <H> >- l2run{3; (c1t1, st0)} ~ inl{lit1} }
interactive c1t1f_run : sequent { <H> >- l2run{3; (c1t1f, st0)} ~ inl{lit1} }
interactive l2t1_anf : sequent { <H> >- anf{l2t1} ~ l2t1a }

