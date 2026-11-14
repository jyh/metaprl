(*
 * O95 VIR L5, the MetaPRL arm: totality of ⟶₅ on closed terms (virl2_tot's shape, plus A5's call frames).
 * triple5 quantifies over reach5, a type only when l5iter, hence l5step, is total on BTerm{0} * Store; CE's step half
 * (virl5_ces) needs the same fact for its induction motive.
 *)
extends Virl5_step
extends Virl2_tot

open Basic_tactics

(* An is_same_op fact as an operator equality (virl4_tri's same_op_e, copied, A4). *)
interactive same_op_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [main] sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]>; 'o = 'X in Operator >- 'C['q] } -->
   sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]> >- 'C['q] }

interactive aeval5_0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- aeval5{'t} in BTerm{0} + unit }

interactive capval0_wf :
   [wf] sequent { <H> >- 'c in BTerm{0} } -->
   sequent { <H> >- capval{'c} in BTerm{0} + unit }

(* virl4_cons's let0_wf, copied (A4): a let rebuilt from closed parts is closed. *)
interactive let0_wf :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- 0 +@ 1 = bdepth{'b} in int } -->
   sequent { <H> >- mk_term{let_op; 'a :: 'e :: 'b :: nil} in BTerm{0} }

(* virl2_tot's l2step_ret0 with aeval5. *)
interactive l5step_ret0 'k :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 'k +@ 1 in nat } -->
   sequent { <H> >- 'k = 0 in nat } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{aeval5{'a}; v. inl{(subst{'e; 'v}, 's)}; x. inr{it}} in (BTerm{0} * Store) + unit }

(* Substitutions into a closed binder body (virl4_tot's subst2_wf, copied (A4), and its depth-3 / depth-4 forms). *)
interactive subst2_wf :
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   sequent { <H> >- subst{subst{'b; 'v1}; 'v2} in BTerm{0} }

interactive subst3_wf :
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 3 in nat } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v3 in BTerm{0} } -->
   sequent { <H> >- subst{subst{subst{'b; 'v1}; 'v2}; 'v3} in BTerm{0} }

interactive subst4_wf :
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 4 in nat } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v3 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v4 in BTerm{0} } -->
   sequent { <H> >- subst{subst{subst{subst{'b; 'v1}; 'v2}; 'v3}; 'v4} in BTerm{0} }

(* Entering a closed callee gives a closed body. *)
interactive enter1_0_wf :
   [wf] sequent { <H> >- 'f in BTerm } -->
   sequent { <H> >- bdepth{'f} = 0 in nat } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   sequent { <H> >- enter1{'f; 'v; 'k1} in BTerm{0} + unit }

interactive enter2_0_wf :
   [wf] sequent { <H> >- 'f in BTerm } -->
   sequent { <H> >- bdepth{'f} = 0 in nat } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{0} } -->
   sequent { <H> >- enter2{'f; 'v; 'k1; 'k2} in BTerm{0} + unit }

(* A call node rebuilt from closed parts is closed (let0_wf's shape). *)
interactive call1_0_wf :
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- 0 +@ 2 = bdepth{'e} in int } -->
   sequent { <H> >- mk_term{call1_op; 't2 :: 'f :: 'a :: 'c :: 'e :: nil} in BTerm{0} }

interactive call2_0_wf :
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- 0 +@ 3 = bdepth{'e} in int } -->
   sequent { <H> >- mk_term{call2_op; 't2 :: 'f :: 'a :: 'c :: 'c2 :: 'e :: nil} in BTerm{0} }

(* The returned-capability list readers at the step's type. *)
interactive l1of0_wf :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [main] sequent { <H>; x: BTerm{0} >- 'F['x] in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l1of{'vs; c. 'F['c]} in (BTerm{0} * Store) + unit }

interactive l2of0_wf :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [main] sequent { <H>; x: BTerm{0}; y: BTerm{0} >- 'F['x; 'y] in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2of{'vs; c1, c2. 'F['c1; 'c2]} in (BTerm{0} * Store) + unit }

(* ⟶₅ one level at a constructor, its recursive calls left as l5step (virl2_step's l2step_mkb, for every operator). *)
interactive_rw l5step_mkb :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l5step{(mk_bterm{'d; 'op; 'st}, 'sg)} <-->
      ifthenelse{is_same_op{'op; call1_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; retl_op};
               decide{aeval5{hd{'st1}}; w. decide{argev{hd{tl{'st1}}}; vs.
                  l1of{'vs; c1. decide{capval{'c1}; k1.
                     inl{(subst{subst{hd{tl{tl{tl{tl{'st}}}}}; 'w}; 'k1}, 'sg)}; x. inr{it}}}; x. inr{it}}; x. inr{it}};
            ifthenelse{bor{is_same_op{'op1; lam1_op}; is_same_op{'op1; fix1_op}};
               decide{aeval5{hd{tl{tl{'st}}}}; v. decide{aeval2{hd{tl{tl{tl{'st}}}}}; cv. decide{capval{'cv}; k1.
                  decide{enter1{hd{tl{'st}}; 'v; 'k1}; b.
                     inl{(mk_term{call1_op; hd{'st} :: 'b :: tl{tl{'st}}}, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
               decide{l5step{(hd{tl{'st}}, 'sg)}; c2.
                  inl{(mk_term{call1_op; hd{'st} :: fst{'c2} :: tl{tl{'st}}}, snd{'c2})}; x. inr{it}}}}};
      ifthenelse{is_same_op{'op; call2_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; retl_op};
               decide{aeval5{hd{'st1}}; w. decide{argev{hd{tl{'st1}}}; vs.
                  l2of{'vs; c1, c2. decide{capval{'c1}; k1. decide{capval{'c2}; k2.
                     inl{(subst{subst{subst{hd{tl{tl{tl{tl{tl{'st}}}}}}; 'w}; 'k1}; 'k2}, 'sg)}; x. inr{it}}; x. inr{it}}};
                  x. inr{it}}; x. inr{it}};
            ifthenelse{bor{is_same_op{'op1; lam2_op}; is_same_op{'op1; fix2_op}};
               decide{aeval5{hd{tl{tl{'st}}}}; v. decide{aeval2{hd{tl{tl{tl{'st}}}}}; cv1. decide{capval{'cv1}; k1.
               decide{aeval2{hd{tl{tl{tl{tl{'st}}}}}}; cv2. decide{capval{'cv2}; k2.
                  decide{enter2{hd{tl{'st}}; 'v; 'k1; 'k2}; b.
                     inl{(mk_term{call2_op; hd{'st} :: 'b :: tl{tl{'st}}}, 'sg)}; x. inr{it}};
                  x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}};
               decide{l5step{(hd{tl{'st}}, 'sg)}; c2.
                  inl{(mk_term{call2_op; hd{'st} :: fst{'c2} :: tl{tl{'st}}}, snd{'c2})}; x. inr{it}}}}};
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval5{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{l5step{(hd{tl{'st}}, 'sg)}; c1.
                  inl{(mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval5{hd{'st}}; f. decide{aeval5{hd{tl{'st}}}; v.
            decide{app_val{'f; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval5{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sg)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sg)}; inr{it}}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
            decide{argev{hd{tl{tl{'st}}}}; vs.
               decide{effop{'o; 'vs; 'sg}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
            x. inr{it}}};
      inr{it}}}}}}}

(* ⟶₅ recurses on a direct child (a let's bound term; a call's function slot), with the same store: one-level
   induction, the store quantified inside the motive (virl2_tot's l2step0_aux). *)
interactive l5step0_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. l5step{('t, 's)} in (BTerm{0} * Store) + unit }

interactive l5step0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{('e, 's)} in (BTerm{0} * Store) + unit }

(* n steps, a fault, reachability: well formed on closed configurations (virl2_tot's). *)
interactive l5step0_wfc :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l5step{'c} in (BTerm{0} * Store) + unit }

interactive l5iter0_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l5iter{'n; 'c} in (BTerm{0} * Store) + unit }

interactive is_fault5_0_wf :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_fault5{'c} in bool }

interactive reach5_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- reach5{'c; 'c1} in univ[1:l] }
