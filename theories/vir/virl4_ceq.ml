(*
 * O95 VIR L4, the MetaPRL arm: CE's typing half (F16), the MAIN statement: on a closed l2ok term, L4's checker tc4m computes
 * what L2's checker tc2m computes.  ceP is virl2_sems's srcP with tc4m on the left and tc2m on the right; the node case meets
 * ty_eq4 / no_cap4 / tc_arrow4 on a child's result or an annotation, which is lock-free by l2ok_lf (and virl4_cer's cer0_wf).
 *)
extends Virl4_cer

open Basic_tactics

(* An l2ok term is lock-free (l2ok rejects lock_op at every node, and recurses as lockfree does). *)
interactive l2ok_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} in bool }

interactive l2ok_lf_list_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. ("assert"{l2ok{'c}} => "assert"{lockfree{'c}})} =>
      ("assert"{list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
       "assert"{list_ind{map{x. lockfree{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}) }

interactive l2ok_lf_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{l2ok{'t}} => "assert"{lockfree{'t}} }

interactive l2ok_lf :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- l2ok{'t} = btrue in bool } -->
   sequent { <H> >- lockfree{'t} = btrue in bool }

(* An l2ok test on a par node is false (par is L4-only). *)
interactive l2ok_par_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; par_op}} } -->
   sequent { <H> >- l2ok{mk_bterm{'d; 'op; 'st}} = bfalse in bool }

(* dest_bterm congruence on an l2ok term: the node branch also knows its operator is not L4-only (eff's lock ops). *)
interactive ce_dest_sq_l2ok :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- "assert"{l2ok{'t}} } -->
   sequent { <H>; d: nat; o: Operator; s: list{BTerm}; v: "assert"{bnot{bor{is_l4op{'o}; is_same_op{'o; lock_op}}}} >- 'F['d; 'o; 's] ~ 'G['d; 'o; 's] } -->
   sequent { <H> >- dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'F['d; 'o; 's]} ~ dest_bterm{'t; l, r. 'V['l; 'r]; d, o, s. 'G['d; 'o; 's]} }

(* A node whose operator is not L4-only is not a lock operation (eff's newlock / acquire / release branches). *)
interactive ce_refute_newlock 'o :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- "assert"{bnot{bor{is_l4op{'o}; is_same_op{'o; lock_op}}}} } -->
   sequent { <H> >- "assert"{is_same_op{'o; newlock_op}} } -->
   sequent { <H> >- 'C }

interactive ce_refute_acquire 'o :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- "assert"{bnot{bor{is_l4op{'o}; is_same_op{'o; lock_op}}}} } -->
   sequent { <H> >- "assert"{is_same_op{'o; acquire_op}} } -->
   sequent { <H> >- 'C }

interactive ce_refute_release 'o :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- "assert"{bnot{bor{is_l4op{'o}; is_same_op{'o; lock_op}}}} } -->
   sequent { <H> >- "assert"{is_same_op{'o; release_op}} } -->
   sequent { <H> >- 'C }

(* A position of the argument list of a closed l2ok term is a closed l2ok term (eff's argument reads). *)
interactive ce_argl_at 'A :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- l2ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 'k < length{'xs} } -->
   sequent { <H> >- nth{'xs; 'k} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} }

(* The eff code's band-guarded argument reads (virl4_cer's effar_b1/b2/b3a/b3b shapes, from ce_argl_at). *)
interactive ce_argl_b1 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l2ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 1}; 'b}} } -->
   sequent { <H> >- hd{'xs} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} }

interactive ce_argl_b2 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l2ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 2}; 'b}} } -->
   sequent { <H> >- hd{tl{'xs}} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} }

interactive ce_argl_b3a 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l2ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- hd{tl{'xs}} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} }

interactive ce_argl_b3b 'A 'b :
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- l2ok{'A} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'A} ~ inl{'xs} } -->
   sequent { <H> >- "assert"{band{beq_int{length{'xs}; 3}; 'b}} } -->
   sequent { <H> >- hd{tl{tl{'xs}}} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} }

(* virl4_cer's cer0_wf, its two term premises given as one set membership. *)
interactive ce_cer0_set :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in {rr: BTerm{0} | "assert"{l2ok{'rr}}} } -->
   sequent { <H> >- tc2m{'m; 'n; 'dl; 'e} in {rr: BTerm{0} | "assert"{l2ok{'rr}}} + unit }

(* The main motive's node case (a port of virl2_sems's srcP_mk: tc4m on the left, tc2m on the right). *)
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

(* On a closed l2ok term, L4's checker computes what L2's checker computes (virl2_sems's tc2r_src shape). *)
interactive tc4m_tc2m :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l2ok{'e} = btrue in bool } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; 'e} ~ tc2m{'m; 'n; 'dl; 'e} }

(* The checkers' top-level form. *)
interactive tc4_tc2 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l2ok{'e} = btrue in bool } -->
   sequent { <H> >- tc4{'n; 'dl; 'e} ~ tc2{'n; 'dl; 'e} }

(* l2ok on L2Run (virl4_cet's lockfree_var / lockfree_list_all / lockfree_l2run, with l2ok's extra L4-only test). *)
interactive_rw l2ok_var :
   ('l in nat) --> ('r in nat) -->
   l2ok{var{'l; 'r}} <--> btrue

interactive l2ok_list_all_aux :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l2ok{'c} = btrue in bool} => list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

interactive l2ok_list_all :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; c. l2ok{'c} = btrue in bool} } -->
   sequent { <H> >- list_ind{map{x. l2ok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool }

(* Every L2Run term is l2ok (no L4-only operator and no lock type in l2run_ops). *)
interactive l2ok_l2run :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- l2ok{'t} = btrue in bool }

(* CE, the typing half (F16), as declared: on a closed L2Run term, L4's checker computes what L2's checker computes. *)
interactive ce_typing :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   sequent { <H> >- tc4m{'m; 'n; 'dl; 'e} ~ tc2m{'m; 'n; 'dl; 'e} }

interactive ce_tc :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   sequent { <H> >- tc4{'n; 'dl; 'e} ~ tc2{'n; 'dl; 'e} }
