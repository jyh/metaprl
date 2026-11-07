(*
 * O95 VIR L2, the MetaPRL arm: the triple, DEFINED SEMANTICALLY from the step (DECLARATIONS-L2 D6; not a proof system).
 *
 *   {P} e {v. Q}  =  triple{P; e; Q},  Q : BTerm -> Assn (the post-condition at the returned value), e closed:
 *      for every frame sf and every s with P s and s0 = s (+) sf store_ok (st_union, store_ok of virl2_store),
 *      (1) no configuration reachable from (e, s0) is a FAULT, and
 *      (2) every reachable TERMINAL (ret a, s') has s' = s1 (+) sf with Q (aeval2 a) s1.
 *   triple_i is identical except that (1) permits an INDEX FAULT (L2-E1 + L2-E2): a load/store on a LIVE region at an
 *   index outside [0, R(p)), or an alloc of size <= 0 (is_ifault).
 * The frame rule, the four small axioms and the structural rules are THEOREMS about this definition (owed).
 *)
extends Virl2_tot

open Basic_tactics

(* The value a terminal returns (by list_ind on the children: total on BTerm). *)
define unfold_retv : retv{'e} <-->
   dest_bterm{'e; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; list_ind{'st; inr{it}; h, t, r. aeval2{'h}}; inr{it}}}

(* Exact-arity matches with a boolean default (false). *)
define unfold_bl1of : bl1of{'vs; a. 'F['a]} <--> list_ind{'vs; bfalse; h, t, r. list_ind{'t; 'F['h]; h2, t2, r2. bfalse}}
define unfold_bl2of : bl2of{'vs; a, b. 'F['a; 'b]} <--> list_ind{'vs; bfalse; h, t, r. bl1of{'t; b. 'F['h; 'b]}}
define unfold_bl3of : bl3of{'vs; a, b, c. 'F['a; 'b; 'c]} <--> list_ind{'vs; bfalse; h, t, r. bl2of{'t; b, c. 'F['h; 'b; 'c]}}

(* An index fault of one O2 operation on its argument values at a store (L2-E1, L2-E2). *)
define unfold_ifault_op : ifault_op{'o; 'vs; 's} <-->
   ifthenelse{is_same_op{'o; alloc_op}; bl1of{'vs; n. band{is_num{'n}; le_bool{vdec{'n}; 0}}};
   ifthenelse{bor{is_same_op{'o; load_op}; is_same_op{'o; store_op}};
      list_ind{'vs; bfalse; c, t, r. list_ind{'t; bfalse; i, t2, r2.
         ifthenelse{band{is_num{'i}; ifthenelse{is_same_op{'o; load_op}; beq_int{length{'t2}; 0}; beq_int{length{'t2}; 1}}};
            decide{capbase{'c}; p. decide{lget{st_r{'s}; 'p}; n.
               bnot{band{le_bool{0; vdec{'i}}; lt_bool{vdec{'i}; 'n}}}; x. bfalse}; x. bfalse};
            bfalse}}};
   bfalse}}

(* A configuration stuck at an index fault: an effect node whose operation is index-faulting there, OR a let whose bound
   term is (D6's "stuck at an INDEX FAULT"; the Lean arm's IndexFault.letE). ifault2 is the term-level recursion through the
   let congruence l2step takes; is_ifault reads it at the configuration's store. Until 2026-11-07 is_ifault had NO let case
   (it read bfalse at every let), which made triple_i stronger than D6 and Y5 false as defined (mojave, against itself). *)
define unfold_ifault2 : ifault2{'e; 'sg} <-->
   fix{f. lambda{e. dest_bterm{'e; l, r. bfalse; d, op, st.
      ifthenelse{is_same_op{'op; eff_op};
         list_ind{'st; bfalse; h0, t0, r0. list_ind{'t0; bfalse; h1, t1, r1.
            dest_bterm{'h1; l1, r1x. bfalse; d1, o, st1.
               list_ind{'t1; bfalse; h2, t2, r2. decide{argev{'h2}; vs. ifault_op{'o; 'vs; 'sg}; x. bfalse}}}}};
      ifthenelse{is_same_op{'op; let_op}; 'f hd{tl{'st}}; bfalse}}}}} 'e

define unfold_is_ifault : is_ifault{'c} <--> spread{'c; e, sg. ifault2{'e; 'sg}}

define unfold_triple : triple{'P; 'e; 'Q} <-->
   (all sf: Store. all s: Store. all s0: Store.
      (holds{'P; 's} => st_union{'s0; 's; 'sf} => store_ok{'s0} =>
         ((all c: BTerm{0} * Store. (reach{('e, 's0); 'c} => "not"{is_fault{'c} = btrue in bool})) &
          (all c: BTerm{0} * Store. (reach{('e, 's0); 'c} => is_terminal{fst{'c}} = btrue in bool =>
             exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{retv{fst{'c}}; w. holds{'Q 'w; 's1}; x. void}))))))

define unfold_triple_i : triple_i{'P; 'e; 'Q} <-->
   (all sf: Store. all s: Store. all s0: Store.
      (holds{'P; 's} => st_union{'s0; 's; 'sf} => store_ok{'s0} =>
         ((all c: BTerm{0} * Store. (reach{('e, 's0); 'c} =>
              "not"{band{is_fault{'c}; bnot{is_ifault{'c}}} = btrue in bool})) &
          (all c: BTerm{0} * Store. (reach{('e, 's0); 'c} => is_terminal{fst{'c}} = btrue in bool =>
             exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{retv{fst{'c}}; w. holds{'Q 'w; 's1}; x. void}))))))

(* Well-formedness. *)
interactive aeval2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval2{'t} in BTerm + unit }

interactive argev_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- argev{'t} in list{BTerm} + unit }

interactive argev_wf {| intro [] |} :
   [wf] sequent { <H> >- 'al in BTerm } -->
   sequent { <H> >- argev{'al} in list{BTerm} + unit }

interactive retv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- retv{'e} in BTerm + unit }

interactive ifault_op_wf {| intro [] |} :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- ifault_op{'o; 'vs; 's} in bool }

(* ifault2 is total on BTerm (bterm induction: only let recurses, into its bound term). *)
interactive ifault2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sg in Store } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ifault2{'t; 'sg} in bool }

interactive is_ifault0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_ifault{'c} in bool }

(* THE LET CONGRUENCE of the index fault (Lean's IndexFault.letE): a let is index-faulting exactly when its bound term is. *)
interactive is_ifault_let :
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e1 in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- is_ifault{(mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}, 's)} = is_ifault{('e1, 's)} in bool }

interactive triple_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple{'P; 'e; 'Q} Type }

interactive triple_i_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   sequent { <H> >- triple_i{'P; 'e; 'Q} Type }

(* The run from a terminal configuration stays there: the first lemma every structural rule uses. *)
interactive iter_terminal :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- is_terminal{'e} = btrue in bool } -->
   sequent { <H> >- l2iter{'n; ('e, 's)} = inl{('e, 's)} in (BTerm{0} * Store) + unit }

interactive bterm0_bterm :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 't in BTerm }

interactive e_ret0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- e_ret{'a} in BTerm{0} }

(* What a terminal configuration reaches is itself. *)
interactive reach_terminal :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{'e} = btrue in bool } -->
   sequent { <H> >- reach{('e, 's); 'c} } -->
   sequent { <H> >- 'c = ('e, 's) in BTerm{0} * Store }

(* THE ret RULE: if a evaluates to w and P entails Q w, then {P} ret a {v. Q v}. *)
interactive triple_ret 'w :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'w in BTerm } -->
   sequent { <H> >- aeval2{'a} = inl{'w} in BTerm + unit } -->
   sequent { <H>; s: Store; x: holds{'P; 's} >- holds{'Q 'w; 's} } -->
   sequent { <H> >- triple{'P; e_ret{'a}; 'Q} }
