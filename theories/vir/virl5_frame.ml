(*
 * O95 VIR L5, the MetaPRL arm: the call frames as frames (row 579).  An e_call1 frame steps by its callee-position
 * term's step while that term is neither an e_retl (the frame's return) nor a lam1/fix1 value (the frame's entry):
 * the call1 analogue of virl2_rules' step2_let_cong.
 *)
extends Virl5_rules

open Basic_tactics

(* The frame's own stops for the term in callee position. *)
define unfold_isretl5 : isretl5{'e} <--> dest_bterm{'e; l, r. bfalse; d, op, st. is_same_op{'op; retl_op}}
define unfold_islf1 : islf1{'e} <--> dest_bterm{'e; l, r. bfalse; d, op, st. bor{is_same_op{'op; lam1_op}; is_same_op{'op; fix1_op}}}

interactive_rw step5_call1_cong :
   ('e1 in BTerm) --> (isretl5{'e1} = bfalse in bool) --> (islf1{'e1} = bfalse in bool) -->
   l5step{(e_call1{'ty; 'e1; 'a; 'k; x, y. 'e2['x; 'y]}, 's)} <-->
   decide{l5step{('e1, 's)}; c1. inl{(e_call1{'ty; fst{'c1}; 'a; 'k; x, y. 'e2['x; 'y]}, snd{'c1})}; x. inr{it}}

(* Everything at which a call1 frame stops lifting its callee-position term: ret (that term's runs stop there),
 * retl (the frame returns) and lam1/fix1 (the frame enters). *)
define unfold_stop5 : stop5{'e} <--> bor{is_terminal{'e}; bor{isretl5{'e}; islf1{'e}}}

interactive bor_false_l 'b :
   [wf] sequent { <H> >- 'a in bool } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- bor{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- 'a = bfalse in bool }

interactive bor_false_r 'a :
   [wf] sequent { <H> >- 'a in bool } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- bor{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- 'b = bfalse in bool }

interactive isretl5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- isretl5{'e} in bool }

interactive islf1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- islf1{'e} in bool }

interactive stop5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop5{'e} in bool }

interactive stop5_term :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop5{'e} = bfalse in bool } -->
   sequent { <H> >- is_terminal{'e} = bfalse in bool }

interactive stop5_retl :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop5{'e} = bfalse in bool } -->
   sequent { <H> >- isretl5{'e} = bfalse in bool }

interactive stop5_lf1 :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- stop5{'e} = bfalse in bool } -->
   sequent { <H> >- islf1{'e} = bfalse in bool }

(* THE DECOMPOSITION of a call1 frame's run (virl5_rules' let5_iter at the call1 frame, stop5 for is_terminal). *)
interactive call5_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   sequent { <H> >- l5iter{'n; (e_call1{'ty; 'e1; 'av; 'kv; x, y. 'e2['x; 'y]}, 's)} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >-
      (exst c1: BTerm{0} * Store. (l5iter{'n; ('e1, 's)} = inl{'c1} in (BTerm{0} * Store) + unit &
         'c = (e_call1{'ty; fst{'c1}; 'av; 'kv; x, y. 'e2['x; 'y]}, snd{'c1}) in BTerm{0} * Store)) or
      (exst c1: BTerm{0} * Store. exst c2: BTerm{0} * Store. (reach5{('e1, 's); 'c1} & stop5{fst{'c1}} = btrue in bool &
         l5step{(e_call1{'ty; fst{'c1}; 'av; 'kv; x, y. 'e2['x; 'y]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit & reach5{'c2; 'c})) }

(* What a returned e_retl{w; [c]} gives its call1 frame, read as l5step's retl clause reads it: G at the value w and the
 * capability k (aeval5 w, argev of the list, exactly one, capval).  retlv5 is the pair itself. *)
define unfold_retlk : retlk{'e; w, k. 'G['w; 'k]} <-->
   dest_bterm{'e; l, r. inr{it}; d, op, st.
      decide{aeval5{hd{'st}}; w. decide{argev{hd{tl{'st}}}; vs. l1of{'vs; c. decide{capval{'c}; k. 'G['w; 'k]; x. inr{it}}}; x. inr{it}}; x. inr{it}}}
define unfold_retlv5 : retlv5{'e} <--> retlk{'e; w, k. inl{('w, 'k)}}

(* The frame at a returned term: the continuation at its value and capability, the store unchanged. *)
interactive_rw step5_call1_ret :
   ('e1 in BTerm) --> (isretl5{'e1} = btrue in bool) -->
   l5step{(e_call1{'ty; 'e1; 'av; 'kv; x, y. 'e2['x; 'y]}, 's)} <-->
   retlk{'e1; w, k. inl{(subst{subst{bind{x. bind{y. 'e2['x; 'y]}}; 'w}; 'k}, 's)}}
