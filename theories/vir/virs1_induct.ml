(*
 * O95 OBJECT-SURFACE-L1 §1, the MetaPRL arm: L1 induction in SURFACE syntax (virl1_syntax's forms), derived.
 * SORT MAP (the object's names; SURFACE-E1: the sorts are the CLOSED subsets, L1C{k}):
 *   L1Ty = L1C{0} · L1Num = L1C{1} · L1Atom = L1C{2} · L1Exp = L1C{3}.
 * SURFACE-E2: a_prim / e_eff take an OPERATOR; L1Op1, L1Op2, L1Eff are the operator lists themselves (ssig1's sort-5, sort-6
 * and sort-4 entries; sort 4 has none, so L1Eff is empty and the e_eff premise is vacuous).
 * The derivation (s1_strong): slang_induction at (ssig1, 2) with a motive over CLOSING substitutions, s1q dispatching on the
 * sort; then s = nil. Statements carry no mk_bterm, bdepth, recogniser or var case.
 *)
extends Virs1_subst

open Basic_tactics

doc terms

define unfold_L1Ty : L1Ty <--> L1C{0}
define unfold_L1Num : L1Num <--> L1C{1}
define unfold_L1Atom : L1Atom <--> L1C{2}
define unfold_L1Exp : L1Exp <--> L1C{3}
define unfold_L1Args : L1Args <--> L1C{10}

(* vir_l1slang's l1args, restated VERBATIM (its .mli declares no term; D-SU1, as D-S9 did for argl). *)
define unfold_s1args : s1args{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. nil; d, o, s.
      ifthenelse{is_same_op{'o; cons_op}; hd{'s} :: 'q hd{tl{'s}}; nil}}}} 't

define unfold_L1Op1 : L1Op1 <--> listmem_set{not_op :: nil; Operator}
define unfold_L1Op2 : L1Op2 <--> listmem_set{add_op :: sub_op :: mul_op :: lt_op :: le_op :: eq_op :: and_op :: or_op :: nil; Operator}
define unfold_L1Eff : L1Eff <--> listmem_set{nil; Operator}

(* The strengthened motive at sort a, of a CLOSED term u (substl of the induction's term by a closing s). *)
define unfold_s1q : s1q{'a; 'u; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} <-->
   ifthenelse{beq_int{'a; 0}; 'Pt['u];
   ifthenelse{beq_int{'a; 2}; 'Pa['u];
   ifthenelse{beq_int{'a; 3}; 'Pe['u];
   ifthenelse{beq_int{'a; 4}; void;
   ifthenelse{beq_int{'a; 5}; (exst p: L1Op1. 'u = mk_term{'p; nil} in BTerm);
   ifthenelse{beq_int{'a; 6}; (exst p: L1Op2. 'u = mk_term{'p; nil} in BTerm);
   ifthenelse{beq_int{'a; 7}; ('u = args_nil in BTerm);
   ifthenelse{beq_int{'a; 8}; (exst a1: L1Atom. ('u = args_cons{'a1; args_nil} in BTerm & 'Pa['a1]));
   ifthenelse{beq_int{'a; 9}; (exst a1: L1Atom. exst a2: L1Atom. ('u = args_cons{'a1; args_cons{'a2; args_nil}} in BTerm & ('Pa['a1] & 'Pa['a2])));
   "true"}}}}}}}}}

define unfold_s1m : s1m{'a; 't; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} <-->
   all s: {s: list{L1Atom} | length{'s} = bdepth{'t} in int}. (all_list{'s; x. 'Pa['x]} =>
      s1q{'a; substl{'t; 's}; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]})

doc rules

interactive l1atom_wf {| intro [] |} : sequent { <H> >- L1Atom Type }
interactive l1ty_wf {| intro [] |} : sequent { <H> >- L1Ty Type }
interactive l1num_wf {| intro [] |} : sequent { <H> >- L1Num Type }
interactive l1exp_wf {| intro [] |} : sequent { <H> >- L1Exp Type }
interactive l1args_t_wf {| intro [] |} : sequent { <H> >- L1Args Type }
interactive l1op1_wf {| intro [] |} : sequent { <H> >- L1Op1 Type }
interactive l1op2_wf {| intro [] |} : sequent { <H> >- L1Op2 Type }
interactive l1eff_wf {| intro [] |} : sequent { <H> >- L1Eff Type }

(* THE TARGET (OBJECT-SURFACE-L1 §1), with SURFACE-E1/E2 applied. *)
(* The operator lists' nullary terms are closed terms. *)
interactive l1op1_bterm :
   [wf] sequent { <H> >- 'p in L1Op1 } -->
   sequent { <H> >- mk_term{'p; nil} in BTerm }

interactive l1op2_bterm :
   [wf] sequent { <H> >- 'p in L1Op2 } -->
   sequent { <H> >- mk_term{'p; nil} in BTerm }

interactive l1eff_bterm :
   [wf] sequent { <H> >- 'p in L1Eff } -->
   sequent { <H> >- mk_term{'p; nil} in BTerm }

(* Argument lists of closed atoms are closed terms. *)
interactive args1_bterm :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   sequent { <H> >- args_cons{'a1; args_nil} in BTerm }

interactive args2_bterm :
   [wf] sequent { <H> >- 'a1 in L1Atom } -->
   [wf] sequent { <H> >- 'a2 in L1Atom } -->
   sequent { <H> >- args_cons{'a1; args_cons{'a2; args_nil}} in BTerm }

(* A closing substitution lands in the closed sort. *)
interactive substl_closed_l1c 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = bdepth{'t} in int } -->
   sequent { <H> >- substl{'t; 's} in L1C{'a} }

(* The motive is a type. *)
interactive s1q_wf :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'u in L1C{'a} } -->
   sequent { <H> >- s1q{'a; 'u; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} Type }

interactive s1m_wf :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   sequent { <H> >- s1m{'a; 't; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} Type }

(* Substitution through a node whose depth is exactly the substitution's length (Virl1_tot4 substl_mk_aux at k = 0). *)
interactive substl_mk_len :
   [wf] sequent { <H> >- 's in list } -->
   [wf] sequent { <H> >- 'st in list } -->
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- substl{mk_bterm{'d; 'op; 'st}; 's} ~ mk_bterm{0; 'op; map{x. substl{'x; 's}; 'st}} }

(* A depth-0 child of a node at depth d (|s| = d): its substitution is closed, and its IH holds at s. *)
interactive s1_kid0_mem 'a 'd :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in {k: SLang{ssig1; 2; 'a} | bdepth{'k} = 'd in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- substl{'t; 's} in L1C{'a} }

interactive s1_kid0 'a 'd :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in {k: SLang{ssig1; 2; 'a} | bdepth{'k} = 'd in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- all_list{'s; x. 'Pa['x]} } -->
   sequent { <H> >- s1m{'a; 't; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} } -->
   sequent { <H> >- s1q{'a; substl{'t; 's}; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} }

(* A binder child (depth d + m, m > 0) under a substitution shorter than its depth: eta, membership at the remaining depth,
   and the IH's hypothesis list extended by one atom. *)
interactive s1_eta 'a 'd 'm :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in {k: SLang{ssig1; 2; 'a} | bdepth{'k} = 'd +@ 'm in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} < 'd +@ 'm } -->
   sequent { <H> >- substl{'t; 's} ~ bind{x. substl{'t; append{'s; 'x :: nil}}} }

interactive s1_eta2 'a 'd 'm :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in {k: SLang{ssig1; 2; 'a} | bdepth{'k} = 'd +@ 'm in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} +@ 2 <= 'd +@ 'm } -->
   sequent { <H> >- substl{'t; 's} ~ bind{f. bind{x. subst{subst{substl{'t; 's}; 'f}; 'x}}} }

interactive s1_bind_mem 'a 'd 'm :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   [wf] sequent { <H> >- 't in {k: SLang{ssig1; 2; 'a} | bdepth{'k} = 'd +@ 'm in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} +@ 'r = 'd +@ 'm in int } -->
   sequent { <H> >- substl{'t; 's} in {k: L1SLang{'a} | bdepth{'k} = 'r in int} }

interactive s1_snoc :
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   sequent { <H> >- all s: list{L1Atom}. all x: L1Atom. (all_list{'s; y. 'Pa['y]} => ('Pa['x] =>
      all_list{append{'s; 'x :: nil}; y. 'Pa['y]})) }

interactive s1_kid0_e bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} 'd 'b 's :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'b in {k: SLang{ssig1; 2; 3} | bdepth{'k} = 'd in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- all_list{'s; x. 'Pa['x]} } -->
   sequent { <H> >- s1m{3; 'b; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} } -->
   sequent { <H> >- 'Pe[substl{'b; 's}] }

(* The IH of a binder child (sort 3, depth d + 1) as the premises' body hypothesis. *)
interactive s1_body1 bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} 'd 'b 's :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'b in {k: SLang{ssig1; 2; 3} | bdepth{'k} = 'd +@ 1 in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- all_list{'s; x. 'Pa['x]} } -->
   sequent { <H> >- s1m{3; 'b; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} } -->
   sequent { <H> >- all z: L1Atom. ('Pa['z] => 'Pe[substl{'b; append{'s; 'z :: nil}}]) }

interactive s1_body2 bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} 'd 'b 's :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'b in {k: SLang{ssig1; 2; 3} | bdepth{'k} = 'd +@ 2 in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- all_list{'s; x. 'Pa['x]} } -->
   sequent { <H> >- s1m{3; 'b; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]} } -->
   sequent { <H> >- all z: L1Atom. all w: L1Atom. ('Pa['z] => ('Pa['w] => 'Pe[subst{subst{substl{'b; 's}; 'z}; 'w}])) }

interactive s1_fun2 'd 'b 's :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'b in {k: SLang{ssig1; 2; 3} | bdepth{'k} = 'd +@ 2 in int} } -->
   [wf] sequent { <H> >- 's in list{L1Atom} } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- lambda{z. lambda{w. subst{subst{substl{'b; 's}; 'z}; 'w}}} in L1Atom -> L1Atom -> L1Exp }

(* Using a binder premise at a concrete term: its hypothesis "a_lam{..} in L1Atom" is a type only when it holds, so the
   premise cannot become a formula (assumT); the lemma brings the goal to the premise's own shape and matches it (nthAssumT). *)
interactive s1_use_a4 bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} bind{x. 'F['x]} 'T :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [A4] sequent { <H>; ty: L1Ty; e: L1Atom -> L1Exp; a_lam{'ty; x. 'e 'x} in L1Atom; 'Pt['ty];
                  all x: L1Atom. ('Pa['x] => 'Pe['e 'x]) >- 'Pa[a_lam{'ty; x. 'e 'x}] } -->
   [wf] sequent { <H> >- 'T in L1Ty } -->
   [wf] sequent { <H> >- lambda{x. 'F['x]} in L1Atom -> L1Exp } -->
   sequent { <H> >- mk_term{lam_op; 'T :: bind{x. 'F['x]} :: nil} in L1Atom } -->
   sequent { <H> >- 'Pt['T] } -->
   sequent { <H> >- all x: L1Atom. ('Pa['x] => 'Pe['F['x]]) } -->
   sequent { <H> >- 'Pa[mk_term{lam_op; 'T :: bind{x. 'F['x]} :: nil}] }

interactive s1_use_e2 bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} bind{x. 'F['x]} 'T 'E1 :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [E2] sequent { <H>; ty: L1Ty; e1: L1Exp; e2: L1Atom -> L1Exp; e_let{'ty; 'e1; x. 'e2 'x} in L1Exp;
                  'Pt['ty]; 'Pe['e1]; all x: L1Atom. ('Pa['x] => 'Pe['e2 'x]) >- 'Pe[e_let{'ty; 'e1; x. 'e2 'x}] } -->
   [wf] sequent { <H> >- 'T in L1Ty } -->
   [wf] sequent { <H> >- 'E1 in L1Exp } -->
   [wf] sequent { <H> >- lambda{x. 'F['x]} in L1Atom -> L1Exp } -->
   sequent { <H> >- mk_term{let_op; 'T :: 'E1 :: bind{x. 'F['x]} :: nil} in L1Exp } -->
   sequent { <H> >- 'Pt['T] } -->
   sequent { <H> >- 'Pe['E1] } -->
   sequent { <H> >- all x: L1Atom. ('Pa['x] => 'Pe['F['x]]) } -->
   sequent { <H> >- 'Pe[mk_term{let_op; 'T :: 'E1 :: bind{x. 'F['x]} :: nil}] }

interactive s1_use_a5 bind{x. 'Pt['x]} bind{x. 'Pa['x]} bind{x. 'Pe['x]} bind{f, x. 'F['f; 'x]} 'T1 'T2 :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [A5] sequent { <H>; ty1: L1Ty; ty2: L1Ty; e: L1Atom -> L1Atom -> L1Exp; a_fix{'ty1; 'ty2; f, x. 'e 'f 'x} in L1Atom;
                  'Pt['ty1]; 'Pt['ty2]; all f: L1Atom. all x: L1Atom. ('Pa['f] => 'Pa['x] => 'Pe['e 'f 'x])
                  >- 'Pa[a_fix{'ty1; 'ty2; f, x. 'e 'f 'x}] } -->
   [wf] sequent { <H> >- 'T1 in L1Ty } -->
   [wf] sequent { <H> >- 'T2 in L1Ty } -->
   [wf] sequent { <H> >- lambda{f. lambda{x. 'F['f; 'x]}} in L1Atom -> L1Atom -> L1Exp } -->
   sequent { <H> >- mk_term{fix_op; 'T1 :: 'T2 :: bind{f. bind{x. 'F['f; 'x]}} :: nil} in L1Atom } -->
   sequent { <H> >- 'Pt['T1] } -->
   sequent { <H> >- 'Pt['T2] } -->
   sequent { <H> >- all f: L1Atom. all x: L1Atom. ('Pa['f] => 'Pa['x] => 'Pe['F['f; 'x]]) } -->
   sequent { <H> >- 'Pa[mk_term{fix_op; 'T1 :: 'T2 :: bind{f. bind{x. 'F['f; 'x]}} :: nil}] }

(* THE STRENGTHENING: every sort, every term of it, every closing substitution by atoms satisfying Pa. Same premises. *)
interactive s1_strong :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [T1int] sequent { <H> >- 'Pt[ty_int] } -->
   [T1bool] sequent { <H> >- 'Pt[ty_bool] } -->
   [T2] sequent { <H>; t1: L1Ty; t2: L1Ty; 'Pt['t1]; 'Pt['t2] >- 'Pt[ty_arrow{'t1; 't2}] } -->
   [A2z] sequent { <H> >- 'Pa[num_z] } -->
   [A2b0] sequent { <H>; n: L1Num >- 'Pa[num_b0{'n}] } -->
   [A2b1] sequent { <H>; n: L1Num >- 'Pa[num_b1{'n}] } -->
   [A2neg] sequent { <H>; n: L1Num >- 'Pa[num_neg{'n}] } -->
   [A2t] sequent { <H> >- 'Pa[a_true] } -->
   [A2f] sequent { <H> >- 'Pa[a_false] } -->
   [A3u] sequent { <H>; p: L1Op1; a1: L1Atom; 'Pa['a1] >- 'Pa[a_prim1{'p; 'a1}] } -->
   [A3b] sequent { <H>; p: L1Op2; a1: L1Atom; a2: L1Atom; 'Pa['a1]; 'Pa['a2] >- 'Pa[a_prim2{'p; 'a1; 'a2}] } -->
   [A4] sequent { <H>; ty: L1Ty; e: L1Atom -> L1Exp; a_lam{'ty; x. 'e 'x} in L1Atom; 'Pt['ty];
                  all x: L1Atom. ('Pa['x] => 'Pe['e 'x]) >- 'Pa[a_lam{'ty; x. 'e 'x}] } -->
   [A5] sequent { <H>; ty1: L1Ty; ty2: L1Ty; e: L1Atom -> L1Atom -> L1Exp; a_fix{'ty1; 'ty2; f, x. 'e 'f 'x} in L1Atom;
                  'Pt['ty1]; 'Pt['ty2]; all f: L1Atom. all x: L1Atom. ('Pa['f] => 'Pa['x] => 'Pe['e 'f 'x])
                  >- 'Pa[a_fix{'ty1; 'ty2; f, x. 'e 'f 'x}] } -->
   [E1] sequent { <H>; a: L1Atom; 'Pa['a] >- 'Pe[e_ret{'a}] } -->
   [E2] sequent { <H>; ty: L1Ty; e1: L1Exp; e2: L1Atom -> L1Exp; e_let{'ty; 'e1; x. 'e2 'x} in L1Exp;
                  'Pt['ty]; 'Pe['e1]; all x: L1Atom. ('Pa['x] => 'Pe['e2 'x]) >- 'Pe[e_let{'ty; 'e1; x. 'e2 'x}] } -->
   [E3] sequent { <H>; ty: L1Ty; o: L1Eff; args: L1Args; e: L1Atom -> L1Exp; e_eff{'ty; 'o; 'args; x. 'e 'x} in L1Exp;
                  'Pt['ty]; all_list{s1args{'args}; a. 'Pa['a]}; all x: L1Atom. ('Pa['x] => 'Pe['e 'x])
                  >- 'Pe[e_eff{'ty; 'o; 'args; x. 'e 'x}] } -->
   [E4] sequent { <H>; a1: L1Atom; a2: L1Atom; 'Pa['a1]; 'Pa['a2] >- 'Pe[e_app{'a1; 'a2}] } -->
   [E5] sequent { <H>; a: L1Atom; e1: L1Exp; e2: L1Exp; 'Pa['a]; 'Pe['e1]; 'Pe['e2] >- 'Pe[e_if{'a; 'e1; 'e2}] } -->
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{s1m{'a; 't; x. 'Pt['x]; x. 'Pa['x]; x. 'Pe['x]}} }

interactive l1_surface_induction :
   [wf] sequent { <H>; t: L1Ty >- 'Pt['t] Type } -->
   [wf] sequent { <H>; t: L1Atom >- 'Pa['t] Type } -->
   [wf] sequent { <H>; t: L1Exp >- 'Pe['t] Type } -->
   [T1int] sequent { <H> >- 'Pt[ty_int] } -->
   [T1bool] sequent { <H> >- 'Pt[ty_bool] } -->
   [T2] sequent { <H>; t1: L1Ty; t2: L1Ty; 'Pt['t1]; 'Pt['t2] >- 'Pt[ty_arrow{'t1; 't2}] } -->
   [A2z] sequent { <H> >- 'Pa[num_z] } -->
   [A2b0] sequent { <H>; n: L1Num >- 'Pa[num_b0{'n}] } -->
   [A2b1] sequent { <H>; n: L1Num >- 'Pa[num_b1{'n}] } -->
   [A2neg] sequent { <H>; n: L1Num >- 'Pa[num_neg{'n}] } -->
   [A2t] sequent { <H> >- 'Pa[a_true] } -->
   [A2f] sequent { <H> >- 'Pa[a_false] } -->
   [A3u] sequent { <H>; p: L1Op1; a1: L1Atom; 'Pa['a1] >- 'Pa[a_prim1{'p; 'a1}] } -->
   [A3b] sequent { <H>; p: L1Op2; a1: L1Atom; a2: L1Atom; 'Pa['a1]; 'Pa['a2] >- 'Pa[a_prim2{'p; 'a1; 'a2}] } -->
   [A4] sequent { <H>; ty: L1Ty; e: L1Atom -> L1Exp; a_lam{'ty; x. 'e 'x} in L1Atom; 'Pt['ty];
                  all x: L1Atom. ('Pa['x] => 'Pe['e 'x]) >- 'Pa[a_lam{'ty; x. 'e 'x}] } -->
   [A5] sequent { <H>; ty1: L1Ty; ty2: L1Ty; e: L1Atom -> L1Atom -> L1Exp; a_fix{'ty1; 'ty2; f, x. 'e 'f 'x} in L1Atom;
                  'Pt['ty1]; 'Pt['ty2]; all f: L1Atom. all x: L1Atom. ('Pa['f] => 'Pa['x] => 'Pe['e 'f 'x])
                  >- 'Pa[a_fix{'ty1; 'ty2; f, x. 'e 'f 'x}] } -->
   [E1] sequent { <H>; a: L1Atom; 'Pa['a] >- 'Pe[e_ret{'a}] } -->
   [E2] sequent { <H>; ty: L1Ty; e1: L1Exp; e2: L1Atom -> L1Exp; e_let{'ty; 'e1; x. 'e2 'x} in L1Exp;
                  'Pt['ty]; 'Pe['e1]; all x: L1Atom. ('Pa['x] => 'Pe['e2 'x]) >- 'Pe[e_let{'ty; 'e1; x. 'e2 'x}] } -->
   [E3] sequent { <H>; ty: L1Ty; o: L1Eff; args: L1Args; e: L1Atom -> L1Exp; e_eff{'ty; 'o; 'args; x. 'e 'x} in L1Exp;
                  'Pt['ty]; all_list{s1args{'args}; a. 'Pa['a]}; all x: L1Atom. ('Pa['x] => 'Pe['e 'x])
                  >- 'Pe[e_eff{'ty; 'o; 'args; x. 'e 'x}] } -->
   [E4] sequent { <H>; a1: L1Atom; a2: L1Atom; 'Pa['a1]; 'Pa['a2] >- 'Pe[e_app{'a1; 'a2}] } -->
   [E5] sequent { <H>; a: L1Atom; e1: L1Exp; e2: L1Exp; 'Pa['a]; 'Pe['e1]; 'Pe['e2] >- 'Pe[e_if{'a; 'e1; 'e2}] } -->
   sequent { <H> >- (all t: L1Ty. squash{'Pt['t]}) & ((all t: L1Atom. squash{'Pa['t]}) & (all t: L1Exp. squash{'Pe['t]})) }
