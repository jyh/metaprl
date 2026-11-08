(*
 * O95 VIR L2, the MetaPRL arm: CONS clause 1 (OBJECT-L1 s8.1), LOCAL UNCOUNTED DRAFT.
 * Clause 1: L1's typing is preserved verbatim.  For a closed tyok L1 program e, if L1's checker
 * types e at tau (tc{btrue; e} = inl{tau}), then L2's checker with no capability context types
 * it at tau: tc2{n; nil; e} ~ inl{tau}.  It is stated as a squiggle, which is stronger than the
 * equality and needs no typing of tc2m (L2's checker has no totality lemma, and needs none here).
 * Route: tsub's Tait induction over raw terms (bterm_induction), the binders entered by typed
 * tokens (substl), the motive also carrying that each inl result is a type term, so L2's
 * no_cap and ty_eq2 tests agree with L1 on every type the run meets.  0 new prims.
 *)
extends Virl2_adq1
extends Virl1_induct

open Basic_tactics

(* L2's prim branch, its two bodies with no capability context (virl1_atom's tcRest and tcArgs). *)
define unfold_tcRest2 : tcRest2{'p; 't1; 'n; 't} <--> dest_bterm{'t; l3, r3. inr{it}; d3, c2, as2.
   ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
   ifthenelse{is_same_op{'c2; cons_op};
      decide{tc2m{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}

define unfold_tcArgs2 : tcArgs2{'p; 'n; 't} <--> dest_bterm{'t; l2, r2. inr{it}; d2, c1, as1.
   ifthenelse{is_same_op{'c1; cons_op};
      decide{tc2m{bfalse; 'n; nil; hd{'as1}}; t1. tcRest2{'p; 't1; 'n; hd{tl{'as1}}}; x. inr{it}}; inr{it}}}

(* The motives: on a tyok term whose tokens carry type terms, every inl result of L1's checker is
   L2's with no capability context (any counter n), and is a type term. *)
define unfold_c1P : c1P{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (all_list{'tau; y. is_tyterm{'y} = btrue in bool} => all m: bool. all n: int. all R: BTerm{0}.
         (tc{'m; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => (tc2m{'m; 'n; nil; substl{'t; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool)))))

define unfold_c1Rest : c1Rest{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (all_list{'tau; y. is_tyterm{'y} = btrue in bool} => all p: Operator. all t1: BTerm{0}. all n: int. all R: BTerm{0}.
         (tcRest{'p; 't1; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => (tcRest2{'p; 't1; 'n; substl{'t; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool)))))

define unfold_c1Args : c1Args{'t} <-->
   (tyok{'t} = btrue in bool => all tau: list{BTerm{0}}.
      (length{'tau} = bdepth{'t} in int => (all_list{'tau; y. is_tyterm{'y} = btrue in bool} => all p: Operator. all n: int. all R: BTerm{0}.
         (tcArgs{'p; substl{'t; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit => (tcArgs2{'p; 'n; substl{'t; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool)))))

(* With no capability context the name lists are empty. *)
interactive_rw lfilt_nil {| reduce |} : lfilt{'e; nil} <--> nil
interactive_rw lfiltn_nil {| reduce |} : lfiltn{'e; nil} <--> nil

(* L2's checker on a node, one unrolling, in each mode. *)
interactive_rw tc2_expr_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   tc2m{btrue; 'n; 'dl; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; ret_op}; decide{cvar_name{hd{'st}}; k. ifthenelse{band{beq_int{length{'dl}; 1};
      beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}}; x. ifthenelse{beq_int{length{'dl}; 0}; tc2m{bfalse; 'n; nil;
      hd{'st}}; inr{it}}}; ifthenelse{is_same_op{'op; let_op}; decide{tc2m{btrue; 'n +@ 1; lfilt{hd{tl{'st}}; 'dl};
      hd{tl{'st}}}; t1. ifthenelse{ty_eq2{'t1; hd{'st}}; ifthenelse{ty_eq2{'t1; ty_cap}; tc2m{btrue; 'n +@ 1;
      append{lfiltn{hd{tl{'st}}; 'dl}; 'n :: nil}; subst{hd{tl{tl{'st}}}; a_cvar{'n}}}; tc2m{btrue; 'n +@ 1;
      lfiltn{hd{tl{'st}}; 'dl}; subst{hd{tl{tl{'st}}}; a_tvar{hd{'st}}}}}; inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; app_op}; ifthenelse{beq_int{length{'dl}; 0}; decide{tc2m{bfalse; 'n; nil; hd{'st}};
      tfun. decide{tc2m{bfalse; 'n; nil; hd{tl{'st}}}; targ. tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}};
      inr{it}}; ifthenelse{is_same_op{'op; if_op}; decide{tc2m{bfalse; 'n; nil; hd{'st}}; tb. decide{tc2m{btrue; 'n;
      'dl; hd{tl{'st}}}; t1. decide{tc2m{btrue; 'n; 'dl; hd{tl{tl{'st}}}}; t2. ifthenelse{band{ty_eq2{'tb; ty_bool};
      ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}; ifthenelse{is_same_op{'op;
      eff_op}; dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2. decide{Virl2_typing!argl{hd{tl{tl{'st}}}}; xs.
      ifthenelse{is_same_op{'o; alloc_op}; ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{hd{'st}; ty_cap}};
      decide{tc2m{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int}; tc2m{btrue; 'n +@ 1;
      append{'dl; 'n :: nil}; subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}}; inr{it}}; x. inr{it}}; inr{it}};
      ifthenelse{is_same_op{'o; load_op}; ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{hd{'st}; ty_int}};
      decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl}; decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx.
      ifthenelse{ty_eq2{'tidx; ty_int}; tc2m{btrue; 'n +@ 1; 'dl; subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_int}}};
      inr{it}}; x. inr{it}}; inr{it}}; x. inr{it}}; inr{it}}; ifthenelse{is_same_op{'o; store_op};
      ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{hd{'st}; ty_cap}}; decide{cvar_name{hd{'xs}}; k.
      ifthenelse{lmem{'k; 'dl}; decide{tc2m{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2m{bfalse; 'n; nil;
      hd{tl{tl{'xs}}}}; tval. ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}}; tc2m{btrue; 'n +@ 1;
      append{lrem{'k; 'dl}; 'n :: nil}; subst{hd{tl{tl{tl{'st}}}}; a_cvar{'n}}}; inr{it}}; x. inr{it}}; x. inr{it}};
      inr{it}}; x. inr{it}}; inr{it}}; ifthenelse{is_same_op{'o; free_op}; ifthenelse{band{beq_int{length{'xs}; 1};
      ty_eq2{hd{'st}; ty_unit}}; decide{cvar_name{hd{'xs}}; k. ifthenelse{lmem{'k; 'dl}; tc2m{btrue; 'n +@ 1;
      lrem{'k; 'dl}; subst{hd{tl{tl{tl{'st}}}}; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}}; inr{it}}; inr{it}}}}}; x.
      inr{it}}}; inr{it}}}}}}

interactive_rw tc2_atom_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   tc2m{bfalse; 'n; 'dl; mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; tvar_op}; inl{hd{'st}}; ifthenelse{is_num_op{'op}; inl{ty_int};
      ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; inl{ty_bool}; ifthenelse{is_same_op{'op;
      unit_val_op}; inl{ty_unit}; ifthenelse{is_same_op{'op; lam_op}; ifthenelse{no_cap{hd{'st}}; decide{tc2m{btrue;
      'n; nil; subst{hd{tl{'st}}; a_tvar{hd{'st}}}}; t2. ifthenelse{no_cap{'t2}; inl{ty_arrow{hd{'st}; 't2}};
      inr{it}}; x. inr{it}}; inr{it}}; ifthenelse{is_same_op{'op; fix_op}; ifthenelse{band{no_cap{hd{'st}};
      no_cap{hd{tl{'st}}}}; decide{tc2m{btrue; 'n; nil; subst{subst{hd{tl{tl{'st}}}; a_tvar{ty_arrow{hd{'st};
      hd{tl{'st}}}}}; a_tvar{hd{'st}}}}; t2. ifthenelse{ty_eq2{'t2; hd{tl{'st}}}; inl{ty_arrow{hd{'st};
      hd{tl{'st}}}}; inr{it}}; x. inr{it}}; inr{it}}; ifthenelse{is_same_op{'op; prim_op}; dest_bterm{hd{'st}; l1,
      r1. inr{it}; d1, p, st1. tcArgs2{'p; 'n; hd{tl{'st}}}}; inr{it}}}}}}}}

(* L2's type tests on a variable and on nodes, one unrolling each. *)
interactive_rw ty_eq2_var :
   ('l in nat) --> ('r in nat) --> ty_eq2{var{'l; 'r}; 't2} <--> bfalse

interactive_rw ty_eq2_mk_var :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   ('l in nat) --> ('r in nat) -->
   ty_eq2{mk_bterm{'d; 'op; 'st}; var{'l; 'r}} <--> bfalse

interactive_rw ty_eq2_mk_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   ('d2 in nat) --> ('op2 in Operator) --> ('st2 in list{BTerm}) --> compatible_shapes{'d2; shape{'op2}; 'st2} -->
   ty_eq2{mk_bterm{'d; 'op; 'st}; mk_bterm{'d2; 'op2; 'st2}} <-->
      ifthenelse{is_same_op{'op; int_op}; is_same_op{'op2; int_op};
      ifthenelse{is_same_op{'op; bool_op}; is_same_op{'op2; bool_op};
      ifthenelse{is_same_op{'op; unit_op}; is_same_op{'op2; unit_op};
      ifthenelse{is_same_op{'op; cap_op}; is_same_op{'op2; cap_op};
      ifthenelse{is_same_op{'op; arrow_op};
         band{is_same_op{'op2; arrow_op}; band{ty_eq2{hd{'st}; hd{'st2}}; ty_eq2{hd{tl{'st}}; hd{tl{'st2}}}}};
      bfalse}}}}}

interactive_rw no_cap_var :
   ('l in nat) --> ('r in nat) --> no_cap{var{'l; 'r}} <--> bfalse

interactive_rw no_cap_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   no_cap{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{bor{is_same_op{'op; int_op}; bor{is_same_op{'op; bool_op}; is_same_op{'op; unit_op}}}; btrue;
      ifthenelse{is_same_op{'op; arrow_op}; band{no_cap{hd{'st}}; no_cap{hd{tl{'st}}}}; bfalse}}

(* On a type term, L2's type equality is L1's, and cap occurs nowhere. *)
interactive tyterm_l2 'a :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- (all b: BTerm. ty_eq2{'a; 'b} ~ ty_eq{'a; 'b}) & (no_cap{'a} ~ btrue & ty_eq2{'a; ty_cap} ~ bfalse) }

interactive tyeq2_tyterm 'a :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq2{'a; 'b} ~ ty_eq{'a; 'b} }

interactive nocap_tyterm 'a :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- no_cap{'a} ~ btrue }

interactive tyeq2_cap 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq2{'a; ty_cap} ~ bfalse }

(* An atom L1 types is not a capability name. *)
interactive cvar_name_tc 'R :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- cvar_name{'a} ~ inr{it} }

(* P1's result types are type terms. *)
interactive is_tyterm_bool1 :
   sequent { <H> >- is_tyterm{ty_bool} = btrue in bool }

interactive pty_tyterm 'p 't1 't2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- pty{'p; 't1; 't2} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- is_tyterm{'R} = btrue in bool }

interactive pty1_tyterm 'p 't1 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- pty1{'p; 't1} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- is_tyterm{'R} = btrue in bool }

(* Extending the token types by a type term keeps them type terms. *)
interactive tyterm_snoc :
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- all_list{append{'tau; cons{'ty; nil}}; y. is_tyterm{'y} = btrue in bool} }

(* The motives, used at a child (no binder, one binder, two binders; the prim bodies). *)
interactive c1P_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- c1P{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- tc{'m; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; substl{'c; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1P_use1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- c1P{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- tc{'m; subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1P_use2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- c1P{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- is_tyterm{'ty1} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'ty2} = btrue in bool } -->
   sequent { <H> >- tc{'m; subst{subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; subst{subst{substl{'c; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1Rest_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- c1Rest{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- tcRest{'p; 't1; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tcRest2{'p; 't1; 'n; substl{'c; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1Args_use :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- c1Args{'c} } -->
   sequent { <H> >- tyok{'c} = btrue in bool } -->
   sequent { <H> >- length{'tau} = bdepth{'c} in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- tcArgs{'p; substl{'c; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tcArgs2{'p; 'n; substl{'c; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

(* A list of a known length, written out under a map. *)
interactive_rw map_eta1 :
   ('st in list) --> (length{'st} = 1 in int) -->
   map{x. 'f['x]; 'st} <--> cons{'f[hd{'st}]; nil}

interactive_rw map_eta2 :
   ('st in list) --> (length{'st} = 2 in int) -->
   map{x. 'f['x]; 'st} <--> cons{'f[hd{'st}]; cons{'f[hd{tl{'st}}]; nil}}

interactive_rw map_eta3 :
   ('st in list) --> (length{'st} = 3 in int) -->
   map{x. 'f['x]; 'st} <--> cons{'f[hd{'st}]; cons{'f[hd{tl{'st}}]; cons{'f[hd{tl{tl{'st}}}]; nil}}}

(* The motive at a node's child, the child named by its position (hd, hd tl, hd tl tl). *)
interactive c1k00 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 0} = 0 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- tc{'m; substl{hd{'st}; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; substl{hd{'st}; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1k10 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- tc{'m; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1k20 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 0 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- tc{'m; substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1k11 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 1 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- tc{'m; subst{substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; subst{substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1k21 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 1 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- is_tyterm{'ty} = btrue in bool } -->
   sequent { <H> >- tc{'m; subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1k22 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 2 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- is_tyterm{'ty1} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'ty2} = btrue in bool } -->
   sequent { <H> >- tc{'m; subst{subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc2m{'m; 'n; nil; subst{subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1kR1 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1Rest{'c}} } -->
   sequent { <H> >- tcRest{'p; 't1; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tcRest2{'p; 't1; 'n; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1kA1 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- tyok{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- all_list{'tau; y. is_tyterm{'y} = btrue in bool} } -->
   sequent { <H> >- all_list{'st; c. c1Args{'c}} } -->
   sequent { <H> >- tcArgs{'p; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tcArgs2{'p; 'n; substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1kw00 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- substl{hd{'st}; map{y. a_tvar{'y}; 'tau}} in BTerm{0} }

interactive c1kw10 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}} in BTerm{0} }

interactive c1kw20 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}} in BTerm{0} }

interactive c1kw11 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 1 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- subst{substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}} in BTerm{0} }

interactive c1kw21 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 1 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty}} in BTerm{0} }

interactive c1kw22 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 2} = 2 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- subst{subst{substl{hd{tl{tl{'st}}}; map{y. a_tvar{'y}; 'tau}}; a_tvar{'ty1}}; a_tvar{'ty2}} in BTerm{0} }

interactive c1tyk0 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- is_tyterm{hd{'st}} = btrue in bool } -->
   sequent { <H> >- is_tyterm{substl{hd{'st}; map{y. a_tvar{'y}; 'tau}}} = btrue in bool }

interactive c1tyk1 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- is_tyterm{hd{tl{'st}}} = btrue in bool } -->
   sequent { <H> >- is_tyterm{substl{hd{tl{'st}}; map{y. a_tvar{'y}; 'tau}}} = btrue in bool }

(* The checkers' endings: an inl result, a guarded result, an application, a prim node. *)
interactive c1_inl :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- inl{'a} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- inl{'a} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1_ite 'A :
   [wf] sequent { <H> >- 'c in bool } -->
   [wf] sequent { <H> >- 'A in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- ifthenelse{'c; 'A; inr{it}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{'c} => ('A = inl{'R} in BTerm{0} + unit => ('B ~ inl{'R} & is_tyterm{'R} = btrue in bool)) } -->
   sequent { <H> >- ifthenelse{'c; 'B; inr{it}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1_arrow 'tfun :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- is_tyterm{'tfun} = btrue in bool } -->
   sequent { <H> >- tc_arrow{'tfun; 'targ} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

interactive c1_prim 'k :
   [wf] sequent { <H> >- 'k in BTerm } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   sequent { <H> >- all p: Operator. (tcArgs{'p; 'a} = inl{'R} in BTerm{0} + unit => (tcArgs2{'p; 'n; 'a} ~ inl{'R} & is_tyterm{'R} = btrue in bool)) } -->
   sequent { <H> >- dest_bterm{'k; l, r. inr{it}; d, p, s. tcArgs{'p; 'a}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'k; l, r. inr{it}; d, p, s. tcArgs2{'p; 'n; 'a}} ~ inl{'R} & is_tyterm{'R} = btrue in bool }

(* A variable (its token is an entry of tau), and a node from its children (tsub's subP_mk shape). *)
interactive c1P_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- c1P{var{'l; 'r}} }

interactive c1Rest_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- c1Rest{var{'l; 'r}} }

interactive c1Args_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- c1Args{var{'l; 'r}} }

interactive c1Rest_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- c1Rest{mk_bterm{'d; 'op; 'st}} }

interactive c1Args_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- all_list{'st; c. c1Rest{'c}} } -->
   sequent { <H> >- c1Args{mk_bterm{'d; 'op; 'st}} }

interactive c1P_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. c1P{'c}} } -->
   sequent { <H> >- all_list{'st; c. c1Args{'c}} } -->
   sequent { <H> >- c1P{mk_bterm{'d; 'op; 'st}} }

(* The induction (tsub's sub_tait shape) and CONS CLAUSE 1. *)
interactive c1_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- c1P{'t} & c1Rest{'t} & c1Args{'t} }

interactive cons1 'tau :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- tc2{'n; nil; 'e} ~ inl{'tau} }
