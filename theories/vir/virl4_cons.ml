(*
 * O95 VIR L4, the MetaPRL arm: CE (F9, read in DECLARATIONS F16 and its amendment): on a term of L2Run (L2's own
 * configuration language: no par, lock operation or lockv anywhere), L4's step is L2's step with the lock table carried,
 * its fault is L2's fault, and tc4 is tc2.
 *)
extends Virl4_rules
extends Virl4_erase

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

(* Nor is it a lock operation (effstep4's test, read in the eff case of ce_step_aux). *)
interactive l2run_not_lock :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_lockop{'op} = bfalse in bool }

(* Nor acquire (fault4's blocks4 test, read in the eff case of ce_fault_aux). *)
interactive l2run_not_acquire :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; acquire_op} = bfalse in bool }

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

(* The two compatible_shapes (Lang's and BTerm's) are the same all2: a Lang node's shape fact feeds l4succ_mkb. *)
interactive lcompat_itt :
   sequent { <H> >- Virl1_hoas_lang!compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- Itt_hoas_bterm!compatible_shapes{'d; 'sh; 'st} }

(* A shape fact fixes the length: every case of ce_step_aux reads its subterms by position. *)
interactive compat_len :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{int} } -->
   sequent { <H> >- all st: list{BTerm}. (compatible_shapes{'d; 'sh; 'st} => length{'st} = length{'sh} in int) }

(* An equality of successor lists is a squiggle (every component type is sqsimple): the let case rewrites by its IH. *)
interactive cfg4_list_sq :
   [wf] sequent { <H> >- 'x in list{Cfg4} } -->
   sequent { <H> >- 'x = 'y in list{Cfg4} } -->
   sequent { <H> >- 'x ~ 'y }

(* A let node with a closed head and bound expression and a depth-1 body is closed (the let case's rebuilt term). *)
interactive let0_wf :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- 0 +@ 1 = bdepth{'b} in int } -->
   sequent { <H> >- mk_term{let_op; 'a :: 'e :: 'b :: nil} in BTerm{0} }

(* CE, the step half (F16): on a closed L2Run term, L4's successor list is L2's step with the lock table carried. The
 * motive quantifies the store and the table inside, for the let case's recursive call. *)
interactive ce_step_aux :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. all k: Locks.
      l4succ{('t, ('s, 'k))} = opt2l{decide{l2step{('t, 's)}; c. inl{(fst{'c}, (snd{'c}, 'k))}; x. inr{it}}} in list{Cfg4} }

interactive ce_step :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- l4succ{('e, ('s, 'k))} = opt2l{decide{l2step{('e, 's)}; c. inl{(fst{'c}, (snd{'c}, 'k))}; x. inr{it}}}
      in list{Cfg4} }

(* CE, the fault half (F16): on a closed L2Run term, L4's fault verdict is L2's. *)
interactive ce_fault_aux :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. all k: Locks. fault4{('t, ('s, 'k))} = is_fault{('t, 's)} in bool }

interactive ce_fault :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- fault4{('e, ('s, 'k))} = is_fault{('e, 's)} in bool }
