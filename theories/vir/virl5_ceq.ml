(*
 * O95 VIR L5, the MetaPRL arm: CE's typing half (G4), the MAIN statement, a PORT of virl4_ceq (A4): on a closed l5ok term,
 * L5's checker tc5m computes what L2's checker tc2m computes.  ceP is virl5_cem's (tc5m on the left, tc2m on the right); the
 * node case refutes the seven L5-only operators by l5ok, and meets ty_eq5 / no_cap5 / tc_arrow5 / is_lent on a child's result
 * or an annotation, which is l5-free by l5ok_lf (and virl5_cer's cer0_wf).  virl4_ceq is not edited.  virl4_ceq's own header reads:
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F16), the MAIN statement: on a closed l2ok term, L4's checker tc4m computes
 * what L2's checker tc2m computes.  ceP is virl2_sems's srcP with tc4m on the left and tc2m on the right; the node case meets
 * ty_eq4 / no_cap4 / tc_arrow4 on a child's result or an annotation, which is lock-free by l2ok_lf (and virl4_cer's cer0_wf).
 *)
extends Virl5_cer
extends Virl2_sem

open Basic_tactics

(* An l5ok term is l5-free (l5ok rejects arrow5_op and lent_op at every node, and recurses as l5free does). *)
interactive l5ok_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l5ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} in bool }

interactive l5ok_lf_list_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. ("assert"{l5ok{'c}} => "assert"{l5free{'c}})} =>
      ("assert"{list_ind{map{x. l5ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
       "assert"{list_ind{map{x. l5free{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}) }

interactive l5ok_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{l5ok{'t}} => "assert"{l5free{'t}} }

interactive l5ok_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l5ok{'t} = btrue in bool } -->
   sequent { <H> >- l5free{'t} = btrue in bool }

(* An l5ok test on a node of an L5-only operator is false (tc5m's retl / call1 / call2 and lam1 / lam2 / fix1 / fix2 branches). *)
interactive l5ok_retl_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; retl_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_call1_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; call1_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_call2_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; call2_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_lam1_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; lam1_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_lam2_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; lam2_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_fix1_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; fix1_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

interactive l5ok_fix2_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; fix2_op}} } -->
   sequent { <H> >- l5ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

(* A position of the argument list of a closed l5ok term is a closed l5ok term (eff's argument reads). *)
interactive ce_argl_at 'A :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- l5ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- nth{'xs; 'k} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} }

(* The eff code's band-guarded argument reads (virl5_cer's effar_b1/b2/b3a/b3b shapes, from ce_argl_at). *)
interactive ce_argl_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l5ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- hd{'xs} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} }

interactive ce_argl_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l5ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- hd{tl{'xs}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} }

interactive ce_argl_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l5ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- hd{tl{'xs}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} }

interactive ce_argl_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l5ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- hd{tl{tl{'xs}}} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} }

(* virl5_cer's cer0_wf, its two term premises given as one set membership. *)
interactive ce_cer0_set :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in {rr: BTerm{0} | "assert"{l5ok{'rr}}} } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; 'e} in {rr: BTerm{0} | "assert"{l5ok{'rr}}} + unit }

(* A band with btrue on the right is its left argument (the let clause's A3 condition, once is_lent is bfalse). *)
interactive ce_band_btrue :
   [wf] sequent { <H> >- 'x in bool } -->
   sequent { <H> >- band{'x; btrue} ~ 'x }

(* The main motive's node case (a port of virl2_sems's srcP_mk via virl4_ceq: tc5m on the left, tc2m on the right). *)
interactive ceP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. ceP{'c}} } -->
   sequent { <H> >- all_list{'st; c. ceArg{'c}} } -->
   sequent { <H> >- all_list{'st; c. ceRest{'c}} } -->
   sequent { <H> >- all_list{'st; c. ceEffa{'c}} } -->
   sequent { <H> >- ceP{mk_bterm{'d; 'op; 'st}} }

(* The induction: all four motives at once (virl2_sems's src_tait). *)
interactive ce_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ceP{'t} & ceArg{'t} & ceRest{'t} & ceEffa{'t} }

(* On a closed l5ok term, L5's checker computes what L2's checker computes (virl2_sems's tc2r_src shape). *)
interactive tc5m_tc2m :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l5ok{'e} = btrue in bool } -->
   sequent { <H> >- tc5m{'m; 'n; 'dl; 'e} ~ tc2m{'m; 'n; 'dl; 'e} }

(* The checkers' top-level form. *)
interactive tc5_tc2 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l5ok{'e} = btrue in bool } -->
   sequent { <H> >- tc5{'n; 'dl; 'e} ~ tc2{'n; 'dl; 'e} }

(* l5ok on L2Run (virl5_cet's l5free_var / l5free_list_all / l5free_l2run, with l5ok's extra L5-only test). *)
interactive_rw l5ok_var :
   ('l in nat) --> ('r in nat) -->
   l5ok{var{'l; 'r}} <--> btrue

interactive l5ok_list_all_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l5ok{'c} = btrue in bool} => list_ind{map{x. l5ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive l5ok_list_all :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l5ok{'c} = btrue in bool} } -->
   sequent { <H> >- list_ind{map{x. l5ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

(* No operator of L2Run is L5-only. *)
interactive l2run_not_l5op :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_l5op{'op} = bfalse in bool }

(* Every L2Run term is l5ok (no L5-only operator and no arrow5 or lent type in l2run_ops). *)
interactive l5ok_l2run :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- l5ok{'t} = btrue in bool }

(* CE, the typing half (G4), as declared: on a closed L2Run term, L5's checker computes what L2's checker computes. *)
interactive ce_typing :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   sequent { <H> >- tc5m{'m; 'n; 'dl; 'e} ~ tc2m{'m; 'n; 'dl; 'e} }

interactive ce_tc :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   sequent { <H> >- tc5{'n; 'dl; 'e} ~ tc2{'n; 'dl; 'e} }
