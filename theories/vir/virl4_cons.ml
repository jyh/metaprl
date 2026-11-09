(*
 * O95 VIR L4, the MetaPRL arm: CE (F9, read in DECLARATIONS F16 and its amendment): on a term of L2Run (L2's own
 * configuration language: no par, lock operation or lockv anywhere), L4's step is L2's step with the lock table carried,
 * its fault is L2's fault, and tc4 is tc2.
 *)
extends Virl4_rules

open Basic_tactics

(* The L4-only operators. *)
define unfold_is_l4op : is_l4op{'op} <-->
   bor{is_same_op{'op; par_op}; bor{is_same_op{'op; lockv_op}; is_lockop{'op}}}

interactive is_l4op_wf {| intro [] |} :
   [wf] sequent { <H> >- 'op in Operator } -->
   sequent { <H> >- is_l4op{'op} in bool }

(* No operator of L2Run is an L4-only one. *)
interactive l2run_not_l4 :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_l4op{'op} = bfalse in bool }

(* aeval4 differs from aeval2 at a lockv head only. *)
interactive aeval4_l2 :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- aeval4{'t} ~ aeval2{'t} }

(* L2's step one level at a constructor (its recursive call left as l2step), as l4succ_mkb. *)
interactive_rw l2step_mkb :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l2step{(mk_bterm{'d; 'op; 'st}, 'sg)} <-->
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval2{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{l2step{(hd{tl{'st}}, 'sg)}; c1.
                  inl{(mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; app_op};
         decide{aeval2{hd{'st}}; f. decide{aeval2{hd{tl{'st}}}; v.
            decide{app_val{'f; 'v}; e1. inl{('e1, 'sg)}; x. inr{it}}; x. inr{it}}; x. inr{it}};
      ifthenelse{is_same_op{'op; if_op};
         decide{aeval2{hd{'st}}; v.
            ifthenelse{is_true{'v}; inl{(hd{tl{'st}}, 'sg)};
            ifthenelse{is_false{'v}; inl{(hd{tl{tl{'st}}}, 'sg)}; inr{it}}}; x. inr{it}};
      ifthenelse{is_same_op{'op; eff_op};
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, o, st2.
            decide{argev{hd{tl{tl{'st}}}}; vs.
               decide{effop{'o; 'vs; 'sg}; rs. inl{(subst{hd{tl{tl{tl{'st}}}}; fst{'rs}}, snd{'rs})}; x. inr{it}};
            x. inr{it}}};
      inr{it}}}}}

(* argev4 is argev on an L2Run argument list (each value aeval4 = aeval2). *)
interactive argev4_l2 :
   [wf] sequent { <H> >- 'al in L2Run } -->
   sequent { <H> >- argev4{'al} ~ argev{'al} }
