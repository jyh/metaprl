(*
 * O95 OBJECT-COMPILER S1: lemmas about the depth-aware anf (S1-F4 (a), head 185).
 * STATED BEFORE THEIR PROOFS. wk is characterised by its two equations in Virc1_anf (wkd_var, wkd_mk),
 * so every lemma about wk here is a structural induction on its argument.
 *)
extends Virc1_anf
extends Virl1_tot4
extends Virs1_subst

open Basic_tactics

(************************************************************************
 * List plumbing for a node case of a BTerm induction: the IH arrives as all_list{st; v. f[v] in BTerm{bdepth{v} +@ k}},
 * and a membership is a type only when it holds, so the IH never moves into an antecedent. The map is read index by
 * index instead (list_of_fun, compatible_shapes1).
 *)
interactive cs_nth :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- all sh: list{nat}. all st: list{BTerm}. (compatible_shapes{'n; 'sh; 'st} =>
      (length{'st} = length{'sh} in nat & all i: Index{'st}. bdepth{nth{'st; 'i}} = nth{'sh; 'i} +@ 'n in nat)) }

interactive kids_map_wf 'sk :
   [wf] sequent { <H> >- 'sk in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; v. 'f['v] in BTerm{bdepth{'v} +@ 'sk}} } -->
   sequent { <H> >- map{x. 'f['x]; 'st} in list{BTerm} }

interactive kids_map_cs :
   [wf] sequent { <H> >- 'sk in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; v. 'f['v] in BTerm{bdepth{'v} +@ 'sk}} } -->
   sequent { <H> >- compatible_shapes{'n; 'sh; 'st} } -->
   sequent { <H> >- compatible_shapes{'n +@ 'sk; 'sh; map{x. 'f['x]; 'st}} }

(************************************************************************
 * The measure that the rotations decrease: a let counts its bound expression twice.
 *   let x <- (let y <- e1 in e3) in e2  -->  let y <- e1 in (let x <- e3 in e2)   drops by 2 mu{e1} + mu{ty1} + 1
 *   let x <- (eff ...; e3) in e2        -->  eff ...; (let x <- e3 in e2)          drops by mu{ty1} + mu{o} + mu{al} + 1
 *)
define unfold_musum : musum{'st; x. 'f['x]} <--> list_ind{'st; 0; h, tl, r. 'f['h] +@ 'r}
define unfold_mu : mu{'t} <-->
   fix{g. lambda{t. dest_bterm{'t; l, r. 1; d, op, st.
      ifthenelse{is_same_op{'op; let_op};
         1 +@ ('g hd{'st}) +@ (2 *@ ('g hd{tl{'st}})) +@ ('g hd{tl{tl{'st}}});
         1 +@ musum{'st; x. 'g 'x}}}}} 't

(************************************************************************
 * wk (structural induction on t).
 *)
interactive wk_wf :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wk{'d; 't} in BTerm{bdepth{'t} +@ 1} }

(* Plumbing for the binder lemmas: a map is fixed by its values on the list's elements, and one HOAS binder over a
 * term deepens it by one. *)
interactive map_ext_sq :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- all_list{'l; v. 'f['v] ~ 'g['v]} } -->
   sequent { <H> >- map{x. 'f['x]; 'l} ~ map{x. 'g['x]; 'l} }

interactive bind1_dwf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bind{x. 't} in BTerm{bdepth{'t} +@ 1} }

(* One outer binder shifts the insertion point by one (structural induction on t). *)
interactive wk_bind1 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wk{'d +@ 1; bind{x. 't}} ~ bind{x. wk{'d; 't}} }

(* n outer binders shift the insertion point by n. *)
interactive wk_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'd <= bdepth{'t} } -->
   sequent { <H> >- wk{'d +@ 'n; bind{'n; 't}} ~ bind{'n; wk{'d; 't}} }

(* n outer binders over a term deepen it by n (Virl2_semr's bindn_wf, which is not exported to this module). *)
interactive bindn_bt :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bind{'n; 't} in BTerm{bdepth{'t} +@ 'n} }

(* Inserting at level 0 is one outer binder; inserting at or below n outer binders' level adds one more. *)
interactive wk0_bind :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wk{0; 't} ~ bind{x. 't} }

interactive wk_bindn0 :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wk{'n; bind{'n; 't}} ~ bind{'n; wk{0; 't}} }

interactive wk_bind_lo :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'd <= 'r } -->
   sequent { <H> >- wk{'d; bind{'r; 't}} ~ bind{'r +@ 1; 't} }

(* Substituting the outermost binder commutes with inserting one further in. *)
interactive wk_subst :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 'd +@ 1 <= bdepth{'t} } -->
   sequent { <H> >- subst{wk{'d +@ 1; 't}; 'v} ~ wk{'d; subst{'t; 'v}} }

(************************************************************************
 * The measure.
 *)
interactive_rw mu_var :
   ('l in nat) --> ('r in nat) -->
   mu{var{'l; 'r}} <--> 1

interactive_rw mu_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   mu{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; let_op};
         1 +@ mu{hd{'st}} +@ (2 *@ mu{hd{tl{'st}}}) +@ mu{hd{tl{tl{'st}}}};
         1 +@ musum{'st; x. mu{'x}}}

(* musum is a sum of a mapped list, so its well-formedness is a list induction with no antecedent (a membership is a
 * type only when it holds, so an all_list of memberships never moves into a formula). *)
interactive musum_map :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- musum{'l; x. 'f['x]} ~ musum{map{x. 'f['x]; 'l}; y. 'y} }

interactive musum_nat :
   [wf] sequent { <H> >- 'l in list{nat} } -->
   sequent { <H> >- musum{'l; y. 'y} in nat }

interactive map_nat_wf :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- all_list{'st; v. 'f['v] in nat} } -->
   sequent { <H> >- map{x. 'f['x]; 'st} in list{nat} }

(* A let node has exactly three kids. *)
interactive let_len3 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'st} } -->
   sequent { <H> >- length{'st} = 3 in int }

interactive let_kids3 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- length{'st} = 3 in int } -->
   sequent { <H> >- 'st ~ (hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: nil) }

interactive mu_wf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- mu{'t} in nat }

interactive mu_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'd <= bdepth{'t} } -->
   sequent { <H> >- mu{wk{'d; 't}} = mu{'t} in int }

(************************************************************************
 * anf (induction on mu): it stays in BTerm at the same depth, commutes with outer binders and with substitution of the
 * outermost binder (flattening the substituted value), and is idempotent.
 *)
(* Generic node plumbing for the anf lemmas: a node's kid count is its operator's arity; a list of known length is its
 * heads; a term in BTerm is a variable or a node (as equalities in BTerm, which is sqsimple). *)
interactive op_len 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- length{'st} = length{shape{'op}} in int }

interactive kids1 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- length{'st} = 1 in int } -->
   sequent { <H> >- 'st ~ (hd{'st} :: nil) }

interactive kids2 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- length{'st} = 2 in int } -->
   sequent { <H> >- 'st ~ (hd{'st} :: hd{tl{'st}} :: nil) }

interactive kids4 :
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- length{'st} = 4 in int } -->
   sequent { <H> >- 'st ~ (hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: hd{tl{tl{tl{'st}}}} :: nil) }

interactive bterm_cases :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- (exst l: nat. exst r: nat. 'e = var{'l; 'r} in BTerm) or
      (exst d1: nat. exst op1: Operator. exst st1: list{BTerm}. exst c: squash{compatible_shapes{'d1; shape{'op1}; 'st1}}.
         'e = mk_bterm{'d1; 'op1; 'st1} in BTerm) }

(* anfk at a node, one step (its definition unrolled once with the recursive calls named). *)
interactive_rw anfk_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   anfk{'k; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{beq_int{'k; 1};
      ifthenelse{is_same_op{'op; lam_op};
         mk_bterm{'d; lam_op; anfk{1; hd{'st}} :: anfk{0; hd{tl{'st}}} :: nil};
      ifthenelse{is_same_op{'op; fix_op};
         mk_bterm{'d; fix_op; anfk{1; hd{'st}} :: anfk{1; hd{tl{'st}}} :: anfk{0; hd{tl{tl{'st}}}} :: nil};
         mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}}};
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. mk_bterm{'d; let_op; anfk{1; hd{'st}} :: hd{tl{'st}} :: anfk{0; hd{tl{tl{'st}}}} :: nil}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; let_op};
               anfk{0; mk_bterm{'d; let_op; hd{'st1} :: hd{tl{'st1}} ::
                  mk_bterm{'d +@ 1; let_op; wk{'d; hd{'st}} :: hd{tl{tl{'st1}}} :: wk{'d; hd{tl{tl{'st}}}} :: nil} :: nil}};
            ifthenelse{is_same_op{'op1; eff_op};
               anfk{0; mk_bterm{'d; eff_op; hd{'st1} :: hd{tl{'st1}} :: hd{tl{tl{'st1}}} ::
                  mk_bterm{'d +@ 1; let_op; wk{'d; hd{'st}} :: hd{tl{tl{tl{'st1}}}} :: wk{'d; hd{tl{tl{'st}}}} :: nil} :: nil}};
               mk_bterm{'d; let_op; anfk{1; hd{'st}} :: anfk{0; hd{tl{'st}}} :: anfk{0; hd{tl{tl{'st}}}} :: nil}}}};
      ifthenelse{is_same_op{'op; eff_op};
         mk_bterm{'d; eff_op; anfk{1; hd{'st}} :: anfk{1; hd{tl{'st}}} :: anfk{1; hd{tl{tl{'st}}}} :: anfk{0; hd{tl{tl{tl{'st}}}}} :: nil};
      ifthenelse{is_same_op{'op; if_op};
         mk_bterm{'d; if_op; anfk{1; hd{'st}} :: anfk{0; hd{tl{'st}}} :: anfk{0; hd{tl{tl{'st}}}} :: nil};
      ifthenelse{is_same_op{'op; ret_op};
         mk_bterm{'d; ret_op; anfk{1; hd{'st}} :: nil};
      ifthenelse{is_same_op{'op; app_op};
         mk_bterm{'d; app_op; anfk{1; hd{'st}} :: anfk{1; hd{tl{'st}}} :: nil};
      ifthenelse{is_same_op{'op; lam_op};
         mk_bterm{'d; lam_op; anfk{1; hd{'st}} :: anfk{0; hd{tl{'st}}} :: nil};
      ifthenelse{is_same_op{'op; fix_op};
         mk_bterm{'d; fix_op; anfk{1; hd{'st}} :: anfk{1; hd{tl{'st}}} :: anfk{0; hd{tl{tl{'st}}}} :: nil};
         mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}}}}}}}}}

(* The measure is positive. *)
interactive mu_pos :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 1 <= mu{'t} }

interactive mu_int :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- mu{'t} in int }

(* Arithmetic glue that keeps omega away from a measure whose argument it would renormalise. *)
interactive lt_pred_le 'b :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- 'b <= 'n +@ 1 } -->
   sequent { <H> >- 'a <= 'n }

(* The two rotations, on named kids: the rotated term is a BTerm at the same depth, and its measure is smaller than the
 * source's (let x <- (let y <- a; b in c) in e2, resp. let x <- (y <- a(b, c); e) in e2). *)
interactive rot_let_wf :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil} in BTerm{'d} }

interactive rot_let_mu :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}} < ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} }

interactive rot_let_mu2 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (((1 +@ mu{'a}) +@ (2 *@ mu{'b})) +@ mu{'c}))) +@ mu{'e2} <= 'n +@ 1 } -->
   sequent { <H> >- mu{mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}} <= 'n }

interactive rot_eff_wf :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil} in BTerm{'d} }

interactive rot_eff_mu :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- mu{mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}} < ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} }

interactive rot_eff_mu2 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'e} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- ((1 +@ mu{'ty}) +@ (2 *@ (1 +@ (mu{'a} +@ (mu{'b} +@ (mu{'c} +@ (mu{'e} +@ 0))))))) +@ mu{'e2} <= 'n +@ 1 } -->
   sequent { <H> >- mu{mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'e :: wk{'d; 'e2} :: nil} :: nil}} <= 'n }

(* S1-F7 (a): the congruence default rebuilds a node with anfk{1} on EVERY child, so the inductions need the induction
 * hypothesis at every child: each child's measure is below the node's. *)
interactive_rw musum_cons : musum{'h :: 't; x. 'f['x]} <--> 'f['h] +@ musum{'t; x. 'f['x]}

interactive musum_mu_nat :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- musum{'l; x. mu{'x}} in nat }

interactive musum_le :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- all_list{'l; v. mu{'v} <= musum{'l; x. mu{'x}}} }

interactive mu_kids :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; v. mu{'v} < mu{mk_bterm{'d; 'op; 'st}}} }

(* The mu-IH at every child, for any property: the map leaves of anf_bindn, anf_subst1 and anf_idem_k. *)
interactive mu_ih_kids 'm 'd 'op :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => 'P['t]) } -->
   sequent { <H> >- all_list{'st; v. 'P['v]} }

interactive anf_map_wf 'n :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'n +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'n => all k: int. anfk{'k; 't} in BTerm{bdepth{'t}}) } -->
   sequent { <H> >- mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}} in BTerm{'d} }

interactive anf_wf :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; 't} in BTerm{bdepth{'t}} }

(* n outer binders over a variable and over a node (structural plumbing for anf_bindn). *)
interactive bindn_var_sq :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- bind{'n; var{'l; 'r}} ~ var{'l +@ 'n; 'r} }

interactive bindn_mk_sq :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list } -->
   sequent { <H> >- bind{'n; mk_bterm{'d; 'op; 'st}} ~ mk_bterm{'d +@ 'n; 'op; map{z. bind{'n; 'z}; 'st}} }

(* The same two facts as conditional rewrites, so a sweep pushes binders through whatever node a case reaches. *)
interactive_rw bindn_mk_rw :
   ('n in nat) --> ('d in nat) --> ('st in list) -->
   bind{'n; mk_bterm{'d; 'op; 'st}} <--> mk_bterm{'d +@ 'n; 'op; map{z. bind{'n; 'z}; 'st}}

interactive_rw bindn_var_rw :
   ('n in nat) --> ('l in nat) --> ('r in nat) -->
   bind{'n; var{'l; 'r}} <--> var{'l +@ 'n; 'r}

(* n outer binders deepen each kid by n, so a node's shape stays compatible (list induction, shape generalised). *)
interactive bdepth_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{bind{'n; 't}} = bdepth{'t} +@ 'n in int }

interactive compat_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{int} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- compatible_shapes{'d +@ 'n; 'sh; map{z. bind{'n; 'z}; 'st}} }

(* The rotations' inner let under n outer binders (wk_bindn on its two weakened kids). *)
interactive let_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- 'd <= bdepth{'ty} } -->
   sequent { <H> >- 'd <= bdepth{'e2} } -->
   sequent { <H> >- bind{'n; mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil}} ~
      mk_bterm{('d +@ 'n) +@ 1; let_op; wk{'d +@ 'n; bind{'n; 'ty}} :: bind{'n; 'c} :: wk{'d +@ 'n; bind{'n; 'e2}} :: nil} }

interactive anf_map_bindn 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all k: int. anfk{'k; bind{'n; 't}} ~ bind{'n; anfk{'k; 't}}) } -->
   sequent { <H> >- mk_bterm{'d +@ 'n; 'op; map{x. anfk{1; 'x}; map{z. bind{'n; 'z}; 'st}}} ~ bind{'n; mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}} }

interactive anf_bindn :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; bind{'n; 't}} ~ bind{'n; anfk{'k; 't}} }

(* Three more per-form equations (the virc1_anf template). A let whose bound expression is a VARIABLE keeps it, and
 * since S1-F6 (b) its body is flattened like any other let's (no L2 expression has a variable there). A lam in a let's bound position takes the default arm, and an expression-sort anf leaves a lam as
 * it is. The M-S1-4 witness computes through them. *)
interactive_rw anfd_let_lam {| reduce |} :
   ('d in nat) --> ('d1 in nat) --> ('ty :: mk_bterm{'d1; lam_op; 'st1} :: 'e2 :: nil in list{BTerm}) -->
   (compatible_shapes{'d; shape{let_op}; 'ty :: mk_bterm{'d1; lam_op; 'st1} :: 'e2 :: nil}) -->
   ('st1 in list{BTerm}) --> (compatible_shapes{'d1; shape{lam_op}; 'st1}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: mk_bterm{'d1; lam_op; 'st1} :: 'e2 :: nil}} <-->
   mk_bterm{'d; let_op; anfk{1; 'ty} :: anfk{0; mk_bterm{'d1; lam_op; 'st1}} :: anfk{0; 'e2} :: nil}

interactive_rw anfd_let_var {| reduce |} :
   ('d in nat) --> ('l in nat) --> ('r in nat) --> ('ty :: var{'l; 'r} :: 'e2 :: nil in list{BTerm}) -->
   (compatible_shapes{'d; shape{let_op}; 'ty :: var{'l; 'r} :: 'e2 :: nil}) -->
   anfk{0; mk_bterm{'d; let_op; 'ty :: var{'l; 'r} :: 'e2 :: nil}} <--> mk_bterm{'d; let_op; anfk{1; 'ty} :: var{'l; 'r} :: anfk{0; 'e2} :: nil}

interactive_rw anfd_lam0 {| reduce |} :
   ('d in nat) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{lam_op}; 'st}) -->
   anfk{0; mk_bterm{'d; lam_op; 'st}} <--> anfk{1; mk_bterm{'d; lam_op; 'st}}

(* subst at a NUMERAL depth or level (subst_mkbterm / subst_var want 'n +@ 1). *)
interactive_rw subst_mk_num :
   ('n in nat) --> (1 <= 'n) -->
   subst{mk_bterm{'n; 'op; 'btl}; 't} <--> mk_bterm{'n -@ 1; 'op; subst_list{'btl; 't}}

interactive_rw subst_var_num :
   ('l in nat) --> ('r in nat) --> (1 <= 'l) -->
   subst{var{'l; 'r}; 't} <--> var{'l -@ 1; 'r}

(* FINDING M-S1-4 (head 186, 11-26, BEFORE any proof of anf_subst1): head 185's statement, for every v in BTerm{0},
 *    anfk{k; subst{t; v}} ~ subst{anfk{k; t}; anfk{1; v}},
 * is FALSE. A variable at an EXPRESSION position of t (cs0: let x <- y in ret x) is left alone by anfk{0} and then
 * replaced by the flattened anfk{1; v}; substituting first puts v at that position, where anfk{0} leaves a lam
 * unflattened. With v = cv0 (a lam whose body c1t1 is not flat) the two sides compute to different terms (ms4_lhs
 * carries c1t1, ms4_rhs carries c1t1f). A let or eff value would also be rotated on one side only. *)
define unfold_cs0 : cs0 <--> bind{y. e_let{ty_int; 'y; x. e_ret{'x}}}
define unfold_cv0 : cv0 <--> a_lam{ty_int; z. c1t1}
(* Under S1-F7 (a) (M-S1-6) the expression sort flattens a lam too, so ms4_lhs now computes to ms4_rhs's term; before it,
 * ms4_lhs carried c1t1 (proved at metaprl fa092d79d, branch mojave/vir-s1d). *)
interactive ms4_lhs : sequent { <H> >- anfk{0; subst{cs0; cv0}} ~ e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}} }
interactive ms4_rhs : sequent { <H> >- subst{anfk{0; cs0}; anfk{1; cv0}} ~ e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}} }

(* FINDING M-S1-5 (head 187, 11-26, BEFORE any proof of the restated anf_subst1): the S1-F5 (b) premises on v do not
 * suffice. A let whose bound expression is the substituted VARIABLE is returned whole by anfk (anfd_let_var: its body
 * is not flattened), while after the substitution the bound expression is the value v, a node, so anfk takes the
 * default arm and DOES flatten the body. With cs5 = (let x <- y in ret cv0) under y and cv5 = (lam z. ret z) (flat,
 * so it meets all three value premises), the two sides compute to different terms: ms5_lhs carries c1t1f inside
 * cv0's lam, ms5_rhs (before S1-F6 (b)) carried c1t1. *)
define unfold_cs5 : cs5 <--> bind{y. e_let{ty_int; 'y; x. e_ret{cv0}}}
define unfold_cv5 : cv5 <--> a_lam{ty_int; z. e_ret{'z}}
interactive ms5_lhs : sequent { <H> >- anfk{0; subst{cs5; cv5}} ~ e_let{ty_int; cv5; x. e_ret{a_lam{ty_int; z. c1t1f}}} }
(* Under the definition before S1-F6 (b), ms5_rhs computed to e_let{ty_int; cv5; x. e_ret{cv0}} (proved at metaprl
 * 2d9b72604, branch mojave/vir-s1d). With the let-var arm flattening the body, both sides now compute to the same term. *)
interactive ms5_rhs : sequent { <H> >- subst{anfk{0; cs5}; anfk{1; cv5}} ~ e_let{ty_int; cv5; x. e_ret{a_lam{ty_int; z. c1t1f}}} }
interactive ms5_v0 : sequent { <H> >- anfk{0; cv5} ~ cv5 }
interactive ms5_v1 : sequent { <H> >- anfk{1; cv5} ~ cv5 }

(* RESTATED (fork S1-F5, arm (b)): v is a value that anf already fixes at BOTH sorts and that no rotation fires on
 * (rotk). Every value the simulation substitutes is anfk{1; v0} for an atom v0, which meets all three. *)
define unfold_rotk : rotk{'t} <-->
   dest_bterm{'t; l, r. bfalse; d, op, st. bor{is_same_op{'op; let_op}; is_same_op{'op; eff_op}}}

interactive ms5_vr : sequent { <H> >- "assert"{bnot{rotk{cv5}}} }

(* Plumbing for anf_subst1. Every k other than 1 is the expression sort; substitution at the outer binder lowers each
 * kid's depth by one (shape compatible one level down); and the rotations' inner let commutes with it (wk_subst). *)
interactive anfk_ne1 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{bnot{beq_int{'k; 1}}} } -->
   sequent { <H> >- anfk{'k; 't} ~ anfk{0; 't} }

interactive compat_subst :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d +@ 1; 'sh; 'st} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; map{bt. subst{'bt; 'w}; 'st}} }

interactive let_subst :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 'd +@ 1 <= bdepth{'ty} } -->
   sequent { <H> >- 'd +@ 1 <= bdepth{'e2} } -->
   sequent { <H> >- subst{mk_bterm{('d +@ 1) +@ 1; let_op; wk{'d +@ 1; 'ty} :: 'c :: wk{'d +@ 1; 'e2} :: nil}; 'v} ~
      mk_bterm{'d +@ 1; let_op; wk{'d; subst{'ty; 'v}} :: subst{'c; 'v} :: wk{'d; subst{'e2; 'v}} :: nil} }

interactive map_subst_wf 'd 'sh :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- 1 <= 'd } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- map{bt. subst{'bt; 'w}; 'st} in list{BTerm} }

(* let_subst at the depth anfk_mk's rotation writes ('d +@ 1 over kids weakened at 'd). *)
interactive let_subst2 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= 'd } -->
   sequent { <H> >- 'd <= bdepth{'ty} } -->
   sequent { <H> >- 'd <= bdepth{'e2} } -->
   sequent { <H> >- subst{mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil}; 'v} ~
      mk_bterm{'d; let_op; wk{'d -@ 1; subst{'ty; 'v}} :: subst{'c; 'v} :: wk{'d -@ 1; subst{'e2; 'v}} :: nil} }

(* A value fixed by anf at both sorts is fixed at every k (k <> 1 is the expression sort). *)
interactive anfk_v :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- anfk{0; 'v} ~ 'v } -->
   sequent { <H> >- anfk{1; 'v} ~ 'v } -->
   sequent { <H> >- anfk{'k; 'v} ~ 'v }

(* subst_mk_num's depth, for compat_subst's form. *)
interactive compat_subst1 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- 1 <= 'd } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- compatible_shapes{'d -@ 1; 'sh; map{bt. subst{'bt; 'w}; 'st}} }

interactive kid_depth 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; w. 'd <= bdepth{'w}} }

interactive anf_map_subst 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 <= 'd } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => (1 <= bdepth{'t} => all k: int. anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; 'v})) } -->
   sequent { <H> >- mk_bterm{'d -@ 1; 'op; map{x. anfk{1; 'x}; map{bt. subst{'bt; 'v}; 'st}}} ~ subst{mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}; 'v} }

interactive anf_subst1 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- anfk{0; 'v} ~ 'v } -->
   sequent { <H> >- anfk{1; 'v} ~ 'v } -->
   sequent { <H> >- "assert"{bnot{rotk{'v}}} } -->
   sequent { <H> >- anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; anfk{1; 'v}} }

interactive_rw rotk_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list) -->
   rotk{mk_bterm{'d; 'op; 'st}} <--> bor{is_same_op{'op; let_op}; is_same_op{'op; eff_op}}

(* An expression-sort anf of a node that is neither a let nor an eff is not one either (plumbing for anf_idem_k). *)
interactive anfk0_rotk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   sequent { <H> >- "assert"{bnot{rotk{anfk{0; mk_bterm{'d; 'op; 'st}}}}} }

interactive anf_wf0 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; 't} in BTerm }

(* A let whose bound expression is no let or eff: anf flattens both its kids, whether the bound one is a variable
 * (the S1-F6 (b) arm; anfk of a variable is itself) or a node (the default arm). *)
interactive anfk_let_def :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- compatible_shapes{'d; shape{let_op}; 'ty :: 'x :: 'e2 :: nil} } -->
   sequent { <H> >- "assert"{bnot{rotk{'x}}} } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; let_op; 'ty :: 'x :: 'e2 :: nil}} ~ mk_bterm{'d; let_op; anfk{1; 'ty} :: anfk{0; 'x} :: anfk{0; 'e2} :: nil} }

(* The sort test as rewrites: under a split on beq_int{k; 1}, an outer anfk{k; .} is anfk{1; .} or anfk{0; .}. *)
interactive_rw anfk_1_rw :
   ('k in int) --> ("assert"{beq_int{'k; 1}}) -->
   anfk{'k; 't} <--> anfk{1; 't}

interactive_rw anfk_ne1_rw :
   ('k in int) --> ('t in BTerm) --> ("assert"{bnot{beq_int{'k; 1}}}) -->
   anfk{'k; 't} <--> anfk{0; 't}

interactive anf_map_list :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- map{x. anfk{1; 'x}; 'st} in list{BTerm} }

interactive anf_map_cs :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; map{x. anfk{1; 'x}; 'st}} }

interactive anf_map_idem 'm 'd 'op :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => all k: int. anfk{'k; anfk{'k; 't}} ~ anfk{'k; 't}) } -->
   sequent { <H> >- map{x. anfk{1; 'x}; map{x. anfk{1; 'x}; 'st}} ~ map{x. anfk{1; 'x}; 'st} }

interactive anf_idem_k :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; anfk{'k; 't}} ~ anfk{'k; 't} }
