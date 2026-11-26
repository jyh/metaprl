(*
 * O95 OBJECT-COMPILER S1: lemmas about the depth-aware anf (S1-F4 (a), head 185).
 * STATED BEFORE THEIR PROOFS. wk is characterised by its two equations in Virc1_anf (wkd_var, wkd_mk),
 * so every lemma about wk here is a structural induction on its argument.
 *)
extends Virc1_anf
extends Virl1_tot4
extends Virs1_subst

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
interactive anf_wf :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; 't} in BTerm{bdepth{'t}} }

interactive anf_bindn :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; bind{'n; 't}} ~ bind{'n; anfk{'k; 't}} }

interactive anf_subst1 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; anfk{1; 'v}} }

interactive anf_idem_k :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; anfk{'k; 't}} ~ anfk{'k; 't} }
