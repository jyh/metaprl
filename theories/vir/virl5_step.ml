(*
 * O95 VIR L5, the MetaPRL arm: ⟶₅, the small-step semantics of L1′ (DECLARATIONS-L5 G2 + A5).
 *
 * l5step{c} : (BTerm * Store) + unit is ONE fix, L2's l2step for every L2 form (with aeval5 for a value, which is aeval2 on
 * L2 terms), plus the call frames of A5: for e_call1{τ; f; a; c; x, y. e} (e_call2 alike, with two capabilities), by the
 * operator in the function slot f:
 *    enter   f a lam1/fix1 value (lam2/fix2 for e_call2), a a value, c a capv: f becomes the instantiated body, same store
 *    return  f = e_retl{w; ds}, w a value, ds exactly k capv values: e[x := w; y := the returned capv values IN ORDER]
 *    run     otherwise: f steps by l5step (congruence), carrying the store
 * A family mismatch, or a top-level e_retl, is stuck (a fault); the terminal is L2's (e_ret).
 *)
extends Virl5_lib
extends Virl2_step

open Basic_tactics

(* L2's values plus the four L5 abstractions (A5: no new runtime value). *)
define unfold_aeval5 : aeval5{'t} <-->
   dest_bterm{'t; l, r. inr{it}; d, op, st.
      ifthenelse{bor{is_same_op{'op; lam1_op}; bor{is_same_op{'op; lam2_op}; bor{is_same_op{'op; fix1_op}; is_same_op{'op; fix2_op}}}};
         inl{'t}; aeval2{'t}}}

(* Entering a callee: its body with the argument (and, for a fix, itself) and the capabilities substituted. *)
define unfold_enter1 : enter1{'f; 'v; 'c1} <-->
   dest_bterm{'f; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lam1_op}; inl{subst{subst{hd{tl{tl{'st}}}; 'v}; 'c1}};
      ifthenelse{is_same_op{'op; fix1_op}; inl{subst{subst{subst{hd{tl{tl{'st}}}; 'f}; 'v}; 'c1}};
      inr{it}}}}

define unfold_enter2 : enter2{'f; 'v; 'c1; 'c2} <-->
   dest_bterm{'f; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; lam2_op}; inl{subst{subst{subst{hd{tl{tl{'st}}}; 'v}; 'c1}; 'c2}};
      ifthenelse{is_same_op{'op; fix2_op}; inl{subst{subst{subst{subst{hd{tl{tl{'st}}}; 'f}; 'v}; 'c1}; 'c2}};
      inr{it}}}}

(* A capability VALUE: c itself when it is a capv. *)
define unfold_capval : capval{'c} <--> decide{capbase{'c}; p. inl{'c}; x. inr{it}}

define unfold_l5step : l5step{'c} <-->
   fix{s. lambda{c. spread{'c; e, sg. dest_bterm{'e; l, r. inr{it}; d, op, st.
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
               decide{'s (hd{tl{'st}}, 'sg); c2.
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
               decide{'s (hd{tl{'st}}, 'sg); c2.
                  inl{(mk_term{call2_op; hd{'st} :: fst{'c2} :: tl{tl{'st}}}, snd{'c2})}; x. inr{it}}}}};
      (* L2's clauses (virl2_step's l2step), with aeval5 for a value *)
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval5{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{'s (hd{tl{'st}}, 'sg); c1.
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
      inr{it}}}}}}}}}}} 'c

(* L2's rules over l5step (virl2_step's step2_*, with aeval5 for a value). *)
interactive_rw step5_ret {| reduce |} : l5step{(e_ret{'a}, 's)} <--> inr{it}

interactive_rw step5_let_ret {| reduce |} :
   l5step{(e_let{'ty; e_ret{'a}; x. 'e2['x]}, 's)} <-->
   decide{aeval5{'a}; v. inl{(subst{bind{x. 'e2['x]}; 'v}, 's)}; x. inr{it}}

interactive_rw step5_let_let {| reduce |} :
   l5step{(e_let{'ty; e_let{'ty1; 'e1; y. 'e3['y]}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_let{'ty1; 'e1; y. 'e3['y]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_let_app {| reduce |} :
   l5step{(e_let{'ty; e_app{'a1; 'a2}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_app{'a1; 'a2}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_let_if {| reduce |} :
   l5step{(e_let{'ty; e_if{'a; 'e1; 'e3}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_if{'a; 'e1; 'e3}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_let_eff {| reduce |} :
   l5step{(e_let{'ty; e_eff{'ty1; 'o; 'al; y. 'e3['y]}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_eff{'ty1; 'o; 'al; y. 'e3['y]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_app {| reduce |} :
   l5step{(e_app{'a1; 'a2}, 's)} <-->
   decide{aeval5{'a1}; f. decide{aeval5{'a2}; v. decide{app_val{'f; 'v}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_if {| reduce |} :
   l5step{(e_if{'a; 'e1; 'e2}, 's)} <-->
   decide{aeval5{'a}; v. ifthenelse{is_true{'v}; inl{('e1, 's)}; ifthenelse{is_false{'v}; inl{('e2, 's)}; inr{it}}}; x. inr{it}}

interactive_rw step5_eff {| reduce |} :
   ('o in Operator) -->
   l5step{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 's)} <-->
   decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{bind{x. 'e['x]}; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}

(* The call frames (A5): enter, return, and the run congruence for each body form; a call as a let's bound term. *)

interactive_rw step5_call1_retl {| reduce |} :
   l5step{(e_call1{'t2; e_retl{'w; 'ds}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{aeval5{'w}; v. decide{argev{'ds}; vs. l1of{'vs; c1. decide{capval{'c1}; k1.
      inl{(subst{subst{bind{x. bind{y. 'e['x; 'y]}}; 'v}; 'k1}, 's)}; x. inr{it}}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call2_retl {| reduce |} :
   l5step{(e_call2{'t2; e_retl{'w; 'ds}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{aeval5{'w}; v. decide{argev{'ds}; vs. l2of{'vs; c1, c3. decide{capval{'c1}; k1. decide{capval{'c3}; k2.
      inl{(subst{subst{subst{bind{x. bind{y1. bind{y2. 'e['x; 'y1; 'y2]}}}; 'v}; 'k1}; 'k2}, 's)}; x. inr{it}}; x. inr{it}}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call1_lam1 {| reduce |} :
   l5step{(e_call1{'t2; e_lam1{'t1; 't3; x1, d1. 'b['x1; 'd1]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{aeval5{'a}; v. decide{aeval2{'c}; cv. decide{capval{'cv}; k1.
      inl{(e_call1{'t2; subst{subst{bind{x1. bind{d1. 'b['x1; 'd1]}}; 'v}; 'k1}; 'a; 'c; x, y. 'e['x; 'y]}, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call1_fix1 {| reduce |} :
   l5step{(e_call1{'t2; e_fix1{'t1; 't3; g, x1, d1. 'b['g; 'x1; 'd1]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{aeval5{'a}; v. decide{aeval2{'c}; cv. decide{capval{'cv}; k1.
      inl{(e_call1{'t2; subst{subst{subst{bind{g. bind{x1. bind{d1. 'b['g; 'x1; 'd1]}}}; e_fix1{'t1; 't3; g, x1, d1. 'b['g; 'x1; 'd1]}}; 'v}; 'k1}; 'a; 'c; x, y. 'e['x; 'y]}, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call2_lam2 {| reduce |} :
   l5step{(e_call2{'t2; e_lam2{'t1; 't3; x1, d1, d2. 'b['x1; 'd1; 'd2]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{aeval5{'a}; v. decide{aeval2{'c}; cv1. decide{capval{'cv1}; k1. decide{aeval2{'c2}; cv2. decide{capval{'cv2}; k2.
      inl{(e_call2{'t2; subst{subst{subst{bind{x1. bind{d1. bind{d2. 'b['x1; 'd1; 'd2]}}}; 'v}; 'k1}; 'k2}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call2_fix2 {| reduce |} :
   l5step{(e_call2{'t2; e_fix2{'t1; 't3; g, x1, d1, d2. 'b['g; 'x1; 'd1; 'd2]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{aeval5{'a}; v. decide{aeval2{'c}; cv1. decide{capval{'cv1}; k1. decide{aeval2{'c2}; cv2. decide{capval{'cv2}; k2.
      inl{(e_call2{'t2; subst{subst{subst{subst{bind{g. bind{x1. bind{d1. bind{d2. 'b['g; 'x1; 'd1; 'd2]}}}}; e_fix2{'t1; 't3; g, x1, d1, d2. 'b['g; 'x1; 'd1; 'd2]}}; 'v}; 'k1}; 'k2}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw step5_call1_let {| reduce |} :
   l5step{(e_call1{'t2; e_let{'ty1; 'e1; z. 'e3['z]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_let{'ty1; 'e1; z. 'e3['z]}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_eff {| reduce |} :
   ('o in Operator) -->
   l5step{(e_call1{'t2; e_eff{'ty1; 'o; 'al; z. 'e3['z]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_eff{'ty1; 'o; 'al; z. 'e3['z]}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_if {| reduce |} :
   l5step{(e_call1{'t2; e_if{'a1; 'e1; 'e3}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_if{'a1; 'e1; 'e3}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_app {| reduce |} :
   l5step{(e_call1{'t2; e_app{'a1; 'a2}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_app{'a1; 'a2}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_ret {| reduce |} :
   l5step{(e_call1{'t2; e_ret{'a1}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_ret{'a1}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_call1 {| reduce |} :
   l5step{(e_call1{'t2; e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call1_call2 {| reduce |} :
   l5step{(e_call1{'t2; e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <-->
   decide{l5step{(e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}, 's)}; c1. inl{(e_call1{'t2; fst{'c1}; 'a; 'c; x, y. 'e['x; 'y]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_let {| reduce |} :
   l5step{(e_call2{'t2; e_let{'ty1; 'e1; z. 'e3['z]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_let{'ty1; 'e1; z. 'e3['z]}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_eff {| reduce |} :
   ('o in Operator) -->
   l5step{(e_call2{'t2; e_eff{'ty1; 'o; 'al; z. 'e3['z]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_eff{'ty1; 'o; 'al; z. 'e3['z]}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_if {| reduce |} :
   l5step{(e_call2{'t2; e_if{'a1; 'e1; 'e3}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_if{'a1; 'e1; 'e3}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_app {| reduce |} :
   l5step{(e_call2{'t2; e_app{'a1; 'a2}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_app{'a1; 'a2}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_ret {| reduce |} :
   l5step{(e_call2{'t2; e_ret{'a1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_ret{'a1}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_call1 {| reduce |} :
   l5step{(e_call2{'t2; e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_call2_call2 {| reduce |} :
   l5step{(e_call2{'t2; e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <-->
   decide{l5step{(e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}, 's)}; c1. inl{(e_call2{'t2; fst{'c1}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_let_call1 {| reduce |} :
   l5step{(e_let{'ty; e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_call1{'u2; 'f1; 'a1; 'q1; z, w1. 'e3['z; 'w1]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

interactive_rw step5_let_call2 {| reduce |} :
   l5step{(e_let{'ty; e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}; x. 'e2['x]}, 's)} <-->
   decide{l5step{(e_call2{'u2; 'f1; 'a1; 'q1; 'q2; z, w1, w2. 'e3['z; 'w1; 'w2]}, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

(* aeval5 on the four L5 abstractions (values of themselves) and on L2's atoms (aeval2). *)

interactive_rw aeval5_lam1 {| reduce |} : aeval5{e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]}} <--> inl{e_lam1{'t1; 't2; x, d1. 'e['x; 'd1]}}

interactive_rw aeval5_lam2 {| reduce |} : aeval5{e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]}} <--> inl{e_lam2{'t1; 't2; x, d1, d2. 'e['x; 'd1; 'd2]}}

interactive_rw aeval5_fix1 {| reduce |} : aeval5{e_fix1{'t1; 't2; f, x, d1. 'e['f; 'x; 'd1]}} <--> inl{e_fix1{'t1; 't2; f, x, d1. 'e['f; 'x; 'd1]}}

interactive_rw aeval5_fix2 {| reduce |} : aeval5{e_fix2{'t1; 't2; f, x, d1, d2. 'e['f; 'x; 'd1; 'd2]}} <--> inl{e_fix2{'t1; 't2; f, x, d1, d2. 'e['f; 'x; 'd1; 'd2]}}

interactive_rw aeval5_unit {| reduce |} : aeval5{a_unit} <--> aeval2{a_unit}

interactive_rw aeval5_capv {| reduce |} : aeval5{capv{'p}} <--> aeval2{capv{'p}}

interactive_rw aeval5_true {| reduce |} : aeval5{a_true} <--> aeval2{a_true}

interactive_rw aeval5_false {| reduce |} : aeval5{a_false} <--> aeval2{a_false}

interactive_rw aeval5_num_z {| reduce |} : aeval5{num_z} <--> aeval2{num_z}

interactive_rw aeval5_num_b0 {| reduce |} : aeval5{num_b0{'n}} <--> aeval2{num_b0{'n}}

interactive_rw aeval5_num_b1 {| reduce |} : aeval5{num_b1{'n}} <--> aeval2{num_b1{'n}}

interactive_rw aeval5_num_neg {| reduce |} : aeval5{num_neg{'n}} <--> aeval2{num_neg{'n}}

interactive_rw aeval5_lam {| reduce |} : aeval5{a_lam{'ty; x. 'e['x]}} <--> aeval2{a_lam{'ty; x. 'e['x]}}

interactive_rw aeval5_fix {| reduce |} : aeval5{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}} <--> aeval2{a_fix{'ty1; 'ty2; f, x. 'e['f; 'x]}}

interactive_rw aeval5_prim {| reduce |} : aeval5{a_prim{'p; 'al}} <--> aeval2{a_prim{'p; 'al}}

(* A call node and a retl are not terminal (L2's is_terminal2_eff shape), so a run's l5iter keeps stepping through them. *)
interactive_rw is_terminal5_call1 {| reduce |} : is_terminal{e_call1{'t2; 'f; 'a; 'c; x, y. 'e['x; 'y]}} <--> bfalse
interactive_rw is_terminal5_call2 {| reduce |} : is_terminal{e_call2{'t2; 'f; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}} <--> bfalse
interactive_rw is_terminal5_retl {| reduce |} : is_terminal{e_retl{'w; 'ds}} <--> bfalse

(* A family mismatch is stuck (A5): the callee is a value of the other family, so neither enter nor run applies. *)
interactive_rw step5_call1_lam2 {| reduce |} :
   l5step{(e_call1{'t2; e_lam2{'t1; 't3; x1, d1, d2. 'b['x1; 'd1; 'd2]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <--> inr{it}
interactive_rw step5_call1_fix2 {| reduce |} :
   l5step{(e_call1{'t2; e_fix2{'t1; 't3; g, x1, d1, d2. 'b['g; 'x1; 'd1; 'd2]}; 'a; 'c; x, y. 'e['x; 'y]}, 's)} <--> inr{it}
interactive_rw step5_call2_lam1 {| reduce |} :
   l5step{(e_call2{'t2; e_lam1{'t1; 't3; x1, d1. 'b['x1; 'd1]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <--> inr{it}
interactive_rw step5_call2_fix1 {| reduce |} :
   l5step{(e_call2{'t2; e_fix1{'t1; 't3; g, x1, d1. 'b['g; 'x1; 'd1]}; 'a; 'c; 'c2; x, y1, y2. 'e['x; 'y1; 'y2]}, 's)} <--> inr{it}

(* n steps from c, stopping at a terminal; reachability; a fault; the value an n-step run returns (virl2_step's forms). *)
define unfold_l5iter : l5iter{'n; 'c} <-->
   ind{'n; inl{'c}; k, r. decide{'r; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; l5step{'c1}}; x. inr{it}}}

define unfold_is_fault5 : is_fault5{'c} <-->
   band{bnot{is_terminal{fst{'c}}}; decide{l5step{'c}; c1. bfalse; x. btrue}}

define unfold_reach5 : reach5{'c; 'c1} <--> (exst n: nat. l5iter{'n; 'c} = inl{'c1} in (BTerm{0} * Store) + unit)

define unfold_l5run : l5run{'n; 'c} <-->
   decide{l5iter{'n; 'c}; c1. dest_bterm{fst{'c1}; l, r. inr{it}; d, op, st.
      ifthenelse{is_same_op{'op; ret_op}; aeval5{hd{'st}}; inr{it}}}; x. inr{it}}

(* Run tests.  l5p1 (virl5_typing): c <- alloc(1); x, c2 <= call1 l5f1 0 [c]; free c2; ret 0 — the call enters l5f1's body,
   stores 7 at index 0, returns its capability by retl, and the continuation frees it: the run returns 0.
   l5n5: a call1 whose callee is a lam2 value (a family mismatch) is stuck after the alloc, so the run returns inr. *)
define unfold_l5n5 : l5n5 <-->
   e_eff{ty_cap; alloc_op; args_cons{lit1; args_nil}; c.
   e_call1{ty_unit; e_lam2{ty_int; ty_unit; i, d1, d2. e_retl{a_unit; args_cons{'d1; args_cons{'d2; args_nil}}}}; lit0; 'c; x, c2.
      e_ret{lit0}}}

interactive_rw l5p1_run : l5run{12; (l5p1, st0)} <--> inl{num_z}
interactive_rw l5n5_run : l5run{12; (l5n5, st0)} <--> inr{it}
