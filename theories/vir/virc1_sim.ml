(*
 * O95 OBJECT-COMPILER, the MetaPRL arm, stage S1 (part 2): anf is a simulation of -->2
 * modulo anf (the lockstep form was refuted before any proof: M-S1-1 below).  STATED BEFORE ANY PROOF (OBJECT-COMPILER §5: a stage's
 * theorem is not stated after its proof).  Proofs owed; see the S1 design page.
 *
 * The claim that NO fo2 premise is needed here is part of the statement: a
 * lam/fix value reaches an expression position only through app_val, and
 * anf flattens every lam/fix in a ret or app position and leaves anfv{x} at
 * every variable, so a substituted value is flattened where it lands.  If a
 * proof needs fo2, that is a finding against this header, written as one.
 *)
extends Virc1_lem
extends Virl2_step
extends Virl2_tot

open Basic_tactics

(* The substitution and idempotence lemmas are Virc1_lem's (anf_subst1, anf_idem_k), restated for the depth-aware anf;
 * head 184's anfb / anf_subst / anfv_idem were stated against the lazy HOAS anf of M-S1-2 and are retired. *)

(* aeval2_anfv's plumbing (head 189; seats/mojave AEVAL-PLAN). anfk{1} is a congruence: it keeps every node's depth and
 * operator, so a destructor that reads only those cannot tell anfk{1; t} from t. *)
(* The head (depth and op, or the variable's indices) as a first-order term; splitITE cannot work under the SO
 * destructor of dest_anfk1 (compose2), so the case split is done here. *)
interactive_rw anfk1_head_rw :
   ('t in BTerm) -->
   dest_bterm{anfk{1; 't}; l, r. inr{('l, 'r)}; d, op, st. inl{('d, 'op)}} <--> dest_bterm{'t; l, r. inr{('l, 'r)}; d, op, st. inl{('d, 'op)}}

(* A destructor that ignores the kids factors through the head. *)
interactive_rw dest_head_rw :
   ('x in BTerm) -->
   dest_bterm{'x; l, r. 'A['l; 'r]; d, op, st. 'B['d; 'op]} <-->
   decide{dest_bterm{'x; l, r. inr{('l, 'r)}; d, op, st. inl{('d, 'op)}}; p. spread{'p; d, op. 'B['d; 'op]}; q. spread{'q; l, r. 'A['l; 'r]}}

interactive dest_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- dest_bterm{anfk{1; 't}; l, r. 'A['l; 'r]; d, op, st. 'B['d; 'op]} ~ dest_bterm{'t; l, r. 'A['l; 'r]; d, op, st. 'B['d; 'op]} }

(* anfk{1} fixes interp's results. *)
interactive vencn_anfk1 :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- anfk{1; vencn{'n}} ~ vencn{'n} }

interactive venc_anfk1 :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- anfk{1; venc{'i}} ~ venc{'i} }

interactive vbool_anfk1 :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- anfk{1; vbool{'b}} ~ vbool{'b} }

(* vdec at a node, one step, the kids' bind wrappers removed (subterms_lemma; compat gives their depths). *)
interactive_rw vdec_mk_rw :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   vdec{mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; num_b0_op}; 2 *@ vdec{hd{'st}};
   ifthenelse{is_same_op{'op; num_b1_op}; (2 *@ vdec{hd{'st}}) +@ 1;
   ifthenelse{is_same_op{'op; num_neg_op}; (- vdec{hd{'st}}); 0}}}

(* A squiggle is a type only when it holds (squiggleType), so a per-kid fact that must sit in an antecedent is an
 * equality in int (int is sqsimple). anf_wf0 as an intro rule, so autoT sees vdec{anfk{1; t}} in int. *)
interactive anfk_bterm_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- anfk{'k; 't} in BTerm }

(* The first kid, flattened, has the same vdec when every kid does (nil: both sides are vdec{hd{nil}}). *)
interactive vdec_hd_map :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- all_list{'st; t. vdec{anfk{1; 't}} = vdec{'t} in int} } -->
   sequent { <H> >- vdec{hd{map{x. anfk{1; 'x}; 'st}}} ~ vdec{hd{'st}} }

(* vdec reads b0/b1/neg chains, each one kid by its shape. *)
interactive vdec_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{anfk{1; 't}} ~ vdec{'t} }

(* interp reads its arguments only through is_num / vdec / is_true / is_false, all blind to anfk{1}. *)
interactive interp_anfk1 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- interp{'p; anfk{1; 'v1}; anfk{1; 'v2}} ~ interp{'p; 'v1; 'v2} }

interactive_rw venc_anfk1_rw : ('i in int) --> anfk{1; venc{'i}} <--> venc{'i}
interactive_rw vbool_anfk1_rw : ('b in bool) --> anfk{1; vbool{'b}} <--> vbool{'b}

(* interp's results are venc / vbool values (or inr), which anfk{1} fixes. *)
interactive interp_res :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- decide{interp{'p; 'v1; 'v2}; v. inl{anfk{1; 'v}}; x. inr{it}} ~ interp{'p; 'v1; 'v2} }

(* aeval at a node, one step: the kids' bind wrappers removed (compat), the recursive calls still aeval. *)
interactive aeval_wf_i {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval{'t} in BTerm + unit }

interactive_rw dest_mk_rw :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   dest_bterm{mk_bterm{'d; 'op; 'st}; l, r. 'A['l; 'r]; d, op, st. 'B['d; 'op; 'st]} <--> 'B['d; 'op; 'st]

interactive_rw aeval_mk_rw :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   aeval{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_num_op{'op}; inl{mk_bterm{'d; 'op; 'st}};
      ifthenelse{is_same_op{'op; true_op}; inl{mk_bterm{'d; 'op; 'st}};
      ifthenelse{is_same_op{'op; false_op}; inl{mk_bterm{'d; 'op; 'st}};
      ifthenelse{is_same_op{'op; lam_op}; inl{mk_bterm{'d; 'op; 'st}};
      ifthenelse{is_same_op{'op; fix_op}; inl{mk_bterm{'d; 'op; 'st}};
      ifthenelse{is_same_op{'op; prim_op};
         dest_bterm{hd{'st}; l1, r1. inr{it}; d1, p, st1.
         dest_bterm{hd{tl{'st}}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{aeval{hd{'as1}}; v1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}};
      inr{it}}}}}}}

(* A lam or fix node is its own value, whatever its kids (no compat: the prim branch is never reached). *)
interactive_rw aeval_lam_rw : ('d in nat) --> ('L in list) --> aeval{mk_bterm{'d; lam_op; 'L}} <--> inl{mk_bterm{'d; lam_op; 'L}}
interactive_rw aeval_fix_rw : ('d in nat) --> ('L in list) --> aeval{mk_bterm{'d; fix_op; 'L}} <--> inl{mk_bterm{'d; fix_op; 'L}}

(* aeval's prim case, by level (head 190): the rest node (level 3) and the args node (level 2), each with the mu-IH
 * below its own node as a premise (the mu_ih_kids form: mu{node} <= m+1, the IH at <= m); aeval_anfk1's prim leaf applies prim_args after one case split on the op node. *)
(* The IH premise of mu_ih_kids for the bound itself (prim_args reads mu{kid} <= m+1 off it). *)
interactive mu_le_succ :
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => mu{'t} <= 'm +@ 1) }

interactive prim_rest 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'w in BTerm } -->
   sequent { <H> >- mu{'b} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => aeval{anfk{1; 't}} = decide{aeval{'t}; v. inl{anfk{1; 'v}}; x. inr{it}} in BTerm + unit) } -->
   sequent { <H> >- dest_bterm{anfk{1; 'b}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; anfk{1; 'w}; anfk{1; 'w}};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{aeval{hd{'as2}}; v2. interp{'p; anfk{1; 'w}; 'v2}; x. inr{it}}; inr{it}}}}
      = decide{dest_bterm{'b; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'w; 'w};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{aeval{hd{'as2}}; v2. interp{'p; 'w; 'v2}; x. inr{it}}; inr{it}}}}; v. inl{anfk{1; 'v}}; x. inr{it}}
      in BTerm + unit }

interactive prim_args 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- mu{'a} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => aeval{anfk{1; 't}} = decide{aeval{'t}; v. inl{anfk{1; 'v}}; x. inr{it}} in BTerm + unit) } -->
   sequent { <H> >- dest_bterm{anfk{1; 'a}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{aeval{hd{'as1}}; v1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}
      = decide{dest_bterm{'a; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
            decide{aeval{hd{'as1}}; v1.
               dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                  ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1};
                  ifthenelse{is_same_op{'c2; cons_op};
                     decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}};
               x. inr{it}}; inr{it}}}; v. inl{anfk{1; 'v}}; x. inr{it}}
      in BTerm + unit }

(* The general form, at every term: by mu induction (aeval recurses into a grandchild and a great-grandchild). *)
interactive aeval_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval{anfk{1; 't}} ~ decide{aeval{'t}; v. inl{anfk{1; 'v}}; x. inr{it}} }

(* aeval2 commutes with anfv: an atom's value, flattened, is the flattened atom's value. *)
interactive aeval2_anfv :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval2{anfk{1; 'a}} ~ decide{aeval2{'a}; v. inl{anfk{1; 'v}}; x. inr{it}} }

(* STEP-PLAN L0 (head 190, stated BEFORE any proof): substitution of an ATOM v commutes with anfk once the right side
 * carries anfk{1; v}. anf_subst1 (Virc1_lem) needs v to be a fixed point of anfk{0} and anfk{1}; a value the source
 * computes (aeval2) need not be one (M-S1-6), so anf_step needs this form. The premise slots follow anf_subst1's
 * (6 is the wf fact for the right side). If it is false, the witness is written here as M-S1-7. *)
interactive anfk_at :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- anfk{0; 'v} ~ anfk{1; 'v} } -->
   sequent { <H> >- anfk{'k; 'v} ~ anfk{1; 'v} }

(* L0 through a fresh name w for the right side's value (anf_subst1's proof, its right-side v renamed w; a pattern there
 * needs a plain variable, which anfk{1; v} is not). L0 is this at w = anfk{1; v}. *)
interactive anfk_vw :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- anfk{0; 'v} ~ 'w } -->
   sequent { <H> >- anfk{1; 'v} ~ 'w } -->
   sequent { <H> >- anfk{'k; 'v} ~ 'w }

(* anf_map_subst (Virc1_lem) with the right side's value named w (the map leaf of anf_subst_w). *)
interactive anf_map_subst_w 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 <= 'd } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => (1 <= bdepth{'t} => all k: int. anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; 'w})) } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- mk_bterm{'d -@ 1; 'op; map{x. anfk{1; 'x}; map{bt. subst{'bt; 'v}; 'st}}} ~ subst{mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}; 'w} }

interactive anf_subst_w :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- anfk{0; 'v} ~ 'w } -->
   sequent { <H> >- anfk{1; 'v} ~ 'w } -->
   sequent { <H> >- "assert"{bnot{rotk{'v}}} } -->
   sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; 'w} }

interactive anf_subst_at :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- anfk{0; 'v} ~ anfk{1; 'v} } -->
   sequent { <H> >- anfk{1; 'v} in BTerm{0} } -->
   sequent { <H> >- "assert"{bnot{rotk{'v}}} } -->
   sequent { <H> >- anfk{'k; subst{'t; 'v}} ~ subst{anfk{'k; 't}; anfk{1; 'v}} }

(* STEP-PLAN L1 (head 191). anfk keeps a node's head at k = 1 (a congruence), and at k = 0 changes it only by a rotation,
 * whose result is a let or an eff: so is_terminal (a ret head) is blind to anfk at EITHER sort. Stated at every k so the
 * proof is anf_wf's mu induction verbatim; is_terminal_anf is the k = 0 instance anf_run uses. *)
interactive is_terminal_anfk :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_terminal{anfk{'k; 't}} ~ is_terminal{'t} }

interactive is_terminal_anf :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- is_terminal{anfk{0; 'e}} ~ is_terminal{'e} }

(* STEP-PLAN L2 (head 191, stated before any proof): argev commutes with anfk{1}, the values mapped by anfk{1}.
 * Plumbing first: argev at a node and a variable (one unrolling, as vdec_mk_rw), its wf and aeval2's (for the case
 * splits), aeval2_anfv at every term (its proof never used the depth), and a decide commuting conversion. *)
interactive_rw argev_mk_rw :
   ('d in nat) --> ('c in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'c}; 'st}) -->
   argev{mk_bterm{'d; 'c; 'st}} <-->
   ifthenelse{is_same_op{'c; nil_op}; inl{nil};
   ifthenelse{is_same_op{'c; cons_op};
      decide{aeval2{hd{'st}}; v. decide{argev{hd{tl{'st}}}; vs. inl{'v :: 'vs}; x. inr{it}}; x. inr{it}};
   inr{it}}}

interactive_rw argev_var_rw : ('l in nat) --> ('r in nat) --> argev{var{'l; 'r}} <--> inr{it}
(* A lam or fix node is no argument list, whatever its kids (no compat, as aeval_lam_rw). *)
interactive_rw argev_lam_rw : ('d in nat) --> ('L in list) --> argev{mk_bterm{'d; lam_op; 'L}} <--> inr{it}
interactive_rw argev_fix_rw : ('d in nat) --> ('L in list) --> argev{mk_bterm{'d; fix_op; 'L}} <--> inr{it}

interactive aeval2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- aeval2{'t} in BTerm + unit }

interactive argev_wf {| intro [] |} :
   [wf] sequent { <H> >- 'al in BTerm } -->
   sequent { <H> >- argev{'al} in list{BTerm} + unit }

interactive aeval2_anfk1 :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- aeval2{anfk{1; 'a}} ~ decide{aeval2{'a}; v. inl{anfk{1; 'v}}; x. inr{it}} }

interactive_rw dec_dec_c 'A 'B :
   ('X in 'A + 'B) -->
   decide{decide{'X; u. 'P['u]; v. 'Q['v]}; a. 'R['a]; b. 'S['b]} <-->
   decide{'X; u. decide{'P['u]; a. 'R['a]; b. 'S['b]}; v. decide{'Q['v]; a. 'R['a]; b. 'S['b]}}

interactive argev_anfk1 :
   [wf] sequent { <H> >- 'al in BTerm } -->
   sequent { <H> >- argev{anfk{1; 'al}} ~ decide{argev{'al}; vs. inl{map{x. anfk{1; 'x}; 'vs}}; x. inr{it}} }

(* STEP-PLAN L3 (head 191, stated before any proof): effop is blind to anfk{1} on its argument values. It reads them
 * only through is_num, vdec and capbase (its results come from the store), and each is blind to anfk{1}. *)
interactive is_num_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_num{anfk{1; 't}} ~ is_num{'t} }

interactive capbase_anfk1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- capbase{anfk{1; 'c}} ~ capbase{'c} }

interactive_rw is_num_anfk1_rw : ('t in BTerm) --> is_num{anfk{1; 't}} <--> is_num{'t}
interactive_rw vdec_anfk1_rw : ('t in BTerm) --> vdec{anfk{1; 't}} <--> vdec{'t}
interactive_rw capbase_anfk1_rw : ('t in BTerm) --> capbase{anfk{1; 't}} <--> capbase{'t}

interactive effop_anfk1 :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   sequent { <H> >- effop{'o; map{x. anfk{1; 'x}; 'vs}; 's} ~ effop{'o; 'vs; 's} }

(* STEP-PLAN L4 (head 191, stated before any proof): app_val of flattened atoms flattens to the source's result. lam: L0 on
 * the body; fix: L0 twice, f itself an atom (a fix node takes the atom branch at either sort). Plumbing: app_val at a node
 * and a variable, the kid lists anfk{1} gives a lam/fix node keep their shapes, the bodies' depths, the fix atom fact, and
 * rotk is blind to anfk{1}. *)
interactive_rw app_val_mk_rw :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d; shape{'op}; 'st}) -->
   app_val{mk_bterm{'d; 'op; 'st}; 'v} <-->
   ifthenelse{is_same_op{'op; lam_op}; inl{subst{hd{tl{'st}}; 'v}};
   ifthenelse{is_same_op{'op; fix_op}; inl{subst{subst{hd{tl{tl{'st}}}; mk_bterm{'d; 'op; 'st}}; 'v}}; inr{it}}}

interactive_rw app_val_var_rw : ('l in nat) --> ('r in nat) --> app_val{var{'l; 'r}; 'v} <--> inr{it}

interactive cs_lam_anfk1 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{lam_op}; 'st} } -->
   sequent { <H> >- compatible_shapes{'d; shape{lam_op}; anfk{1; hd{'st}} :: anfk{0; hd{tl{'st}}} :: nil} }

interactive cs_fix_anfk1 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fix_op}; 'st} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fix_op}; anfk{1; hd{'st}} :: anfk{1; hd{tl{'st}}} :: anfk{0; hd{tl{tl{'st}}}} :: nil} }

interactive lam_body_depth :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{lam_op}; 'st} } -->
   sequent { <H> >- bdepth{hd{tl{'st}}} = 'd +@ 1 in int }

interactive fix_body_depth :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fix_op}; 'st} } -->
   sequent { <H> >- bdepth{hd{tl{tl{'st}}}} = 'd +@ 2 in int }

interactive fix_atom :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{fix_op}; 'st} } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; fix_op; 'st}} ~ anfk{1; mk_bterm{'d; fix_op; 'st}} }

interactive rotk_anfk1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- rotk{anfk{1; 't}} ~ rotk{'t} }

interactive app_val_anfk1 :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- anfk{0; 'v} ~ anfk{1; 'v} } -->
   sequent { <H> >- anfk{1; 'v} in BTerm{0} } -->
   sequent { <H> >- "assert"{bnot{rotk{'v}}} } -->
   sequent { <H> >- decide{app_val{anfk{1; 'f}; anfk{1; 'v}}; e. inl{anfk{0; 'e}}; x. inr{it}} ~ decide{app_val{'f; 'v}; e. inl{anfk{0; 'e}}; x. inr{it}} }

(* FINDING M-S1-1 (head 185, 11-25, BEFORE any proof of this file): the syntactic lockstep
 * statement head 184 wrote here,
 *    l2step{(e, s)} = inl{(e1, s1)}  ==>  l2step{(anf{e}, s)} = inl{(anf{e1}, s1)},
 * is FALSE. L2 steps a let by congruence on its bound expression (step2_let_if, step2_let_app),
 * and a step can expose a let in bound position that anf would have rotated: cx below steps to
 * c1t1, whose flattening is c1t1f (c1t1_anf), while cx is ALREADY flat (cx_anf), so anf{cx} steps to c1t1 itself,
 * whose bound expression is still a let (cx_anf_step). The same happens at let-of-app (a function body that is a
 * let). RESTATED: the simulation holds MODULO anf: the flattened program takes one step to a term with the same
 * flattening as the source's successor. (Head 185 first proved this witness against the head-184 definition,
 * 2e7400488; it is re-proved here against the depth-aware anf of S1-F4 (a).) *)
define unfold_cx : cx <-->
   e_let{ty_int; e_if{a_true; e_let{ty_int; e_ret{lit1}; z. e_ret{'z}}; e_ret{lit0}}; x. e_ret{'x}}

interactive cx_step : sequent { <H> >- l2step{(cx, st0)} ~ inl{(c1t1, st0)} }
interactive_rw cx_anf : anfk{0; cx} <--> cx
interactive cx_anf_step : sequent { <H> >- l2step{(anfk{0; cx}, st0)} ~ inl{(c1t1, st0)} }

(* FINDING M-S1-6 (head 188, 11-26, BEFORE any proof of anf_step): anf_step as stated below is FALSE for a BTerm{0}
 * with no sort premise. M-S1-4's witness, placed under a let-ret, is a counterexample: cw6 binds y to cv0 (a lam whose
 * body c1t1 is not flat) and uses y at an EXPRESSION position. The source steps by substitution to a let whose bound
 * expression is cv0 itself, which anfk{0} leaves unflattened (ms6_l). anfk{0; cw6} substitutes anfk{1; cv0} instead,
 * so its successor carries c1t1f (ms6_anf), a fixed point of anfk{0} (ms6_r). The two flattenings differ in that lam's body. *)
define unfold_cw6 : cw6 <--> e_let{ty_int; e_ret{cv0}; y. e_let{ty_int; 'y; x. e_ret{'x}}}
interactive ms6_src : sequent { <H> >- l2step{(cw6, st0)} ~ inl{(e_let{ty_int; cv0; x. e_ret{'x}}, st0)} }
interactive_rw ms6_a : anfk{0; cw6} <--> e_let{ty_int; e_ret{a_lam{ty_int; z. c1t1f}}; y. e_let{ty_int; 'y; x. e_ret{'x}}}
interactive ms6_anf : sequent { <H> >- l2step{(anfk{0; cw6}, st0)} ~ inl{(e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}}, st0)} }
(* Under S1-F7 (a) (anf a congruence: an atom node takes the atom branch at either sort) the source successor flattens to
 * ms6_r's term as well. Before it, ms6_l read ~ e_let{ty_int; cv0; x. e_ret{'x}} (proved at metaprl fa092d79d). *)
interactive ms6_l : sequent { <H> >- anfk{0; e_let{ty_int; cv0; x. e_ret{'x}}} ~ e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}} }
interactive ms6_r : sequent { <H> >- anfk{0; e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}}} ~ e_let{ty_int; a_lam{ty_int; z. c1t1f}; x. e_ret{'x}} }


(* STEP-PLAN L5 plumbing (head 191, stated before any proof). *)
(* A substitution undoes a weakening at level 0 (wk0_bind: the weakened term is a vacuous binder). *)
interactive wk0_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- subst{wk{0; 't}; 'v} ~ 't }

(* l2step at a closed let node, one unrolling (the recursive call refolded, as vdec_mk_rw). *)
interactive_rw l2step_let_rw :
   ('T in BTerm) --> ('b in BTerm) --> ('k in BTerm) --> (compatible_shapes{0; shape{let_op}; 'T :: 'b :: 'k :: nil}) -->
   l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} <-->
   dest_bterm{'b; l1, r1. inr{it}; d1, op1, st1.
      ifthenelse{is_same_op{'op1; ret_op};
         decide{aeval2{hd{'st1}}; v. inl{(subst{'k; 'v}, 's)}; x. inr{it}};
         decide{l2step{('b, 's)}; c1. inl{(mk_term{let_op; 'T :: fst{'c1} :: 'k :: nil}, snd{'c1})}; x. inr{it}}}}

(* l2step at a closed eff node, one unrolling. *)
interactive_rw l2step_eff_rw :
   ('T in BTerm) --> ('O in BTerm) --> ('al in BTerm) --> ('k in BTerm) -->
   (compatible_shapes{0; shape{eff_op}; 'T :: 'O :: 'al :: 'k :: nil}) -->
   l2step{(mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}, 's)} <-->
   dest_bterm{'O; l2, r2. inr{it}; d2, o, st2.
      decide{argev{'al}; vs. decide{effop{'o; 'vs; 's}; rs. inl{(subst{'k; fst{'rs}}, snd{'rs})}; x. inr{it}}; x. inr{it}}}

(* l2step at a closed app node and at a closed if node, one unrolling (head 194, stated before their proofs, for anf_step's
 * S-APP and S-IF; the let and eff forms above are the template). *)
interactive_rw l2step_app_rw :
   ('f in BTerm) --> ('v in BTerm) --> (compatible_shapes{0; shape{app_op}; 'f :: 'v :: nil}) -->
   l2step{(mk_bterm{0; app_op; 'f :: 'v :: nil}, 's)} <-->
   decide{aeval2{'f}; fv. decide{aeval2{'v}; vv. decide{app_val{'fv; 'vv}; e1. inl{('e1, 's)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive_rw l2step_if_rw :
   ('a in BTerm) --> ('b1 in BTerm) --> ('b2 in BTerm) --> (compatible_shapes{0; shape{if_op}; 'a :: 'b1 :: 'b2 :: nil}) -->
   l2step{(mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}, 's)} <-->
   decide{aeval2{'a}; v. ifthenelse{is_true{'v}; inl{('b1, 's)}; ifthenelse{is_false{'v}; inl{('b2, 's)}; inr{it}}}; x. inr{it}}

(* A depth-1 let node under one substitution (the rotation's continuation after its outer bound steps by ret). *)
interactive subst_let1 :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'B in BTerm } -->
   [wf] sequent { <H> >- 'C in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{1; shape{let_op}; 'A :: 'B :: 'C :: nil} } -->
   sequent { <H> >- subst{mk_bterm{1; let_op; 'A :: 'B :: 'C :: nil}; 'v} ~ mk_bterm{0; let_op; subst{'A; 'v} :: subst{'B; 'v} :: subst{'C; 'v} :: nil} }


(* A union result split at any left type (Virl2_sem's union_split_t is not an ancestor here); rot_let_step splits
 * aeval2 at BTerm and l2step at BTerm{0} * Store (head 192, stated before any proof). *)
interactive union_split_a 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   sequent { <H> >- (exst t: 'A. 'x = inl{'t} in 'A + unit) or (exst u: unit. 'x = inr{'u} in 'A + unit) }

(* STEP-PLAN L5, THE ROTATION (head 191, stated before any proof): if a closed let whose bound is a let steps, so does its
 * rotation (anfk_mk's at d = 0), to a term with the same flattening and the same store. *)
interactive rot_let_step :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'T1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{1} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; let_op; 'T1 :: 'b1 :: 'b2 :: nil} :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(mk_bterm{0; let_op; 'T1 :: 'b1 :: mk_bterm{0 +@ 1; let_op; wk{0; 'T} :: 'b2 :: wk{0; 'k} :: nil} :: nil}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

(* STEP-PLAN L5, the eff rotation (head 192, stated before any proof): a closed let whose bound is an eff steps by the eff
 * (effop reads the store before anything moves), and so does its rotation, to the same term and store. *)
interactive rot_eff_step :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'T2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{1} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; eff_op; 'T2 :: 'O :: 'al :: 'k2 :: nil} :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(mk_bterm{0; eff_op; 'T2 :: 'O :: 'al :: mk_bterm{0 +@ 1; let_op; wk{0; 'T} :: 'k2 :: wk{0; 'k} :: nil} :: nil}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

(* STEP-PLAN L6, THE PLUG (head 192, stated before any proof): anf_step's congruence case (a let whose bound is an if or
 * an app) needs anfk{0} of a let as a function of anfk{0} of its bound. plug walks the let/eff spine of a flat term t at
 * depth d (down the continuation, at depth d+1, weakening T and k at d) and puts let_d(T; tail; k) at its first other
 * head, or at a variable. *)
define unfold_plug : plug{'d; 't; 'T; 'k} <-->
   fix{f. lambda{d. lambda{t. lambda{T. lambda{k. dest_bterm{'t; l, r. mk_bterm{'d; let_op; 'T :: 't :: 'k :: nil}; d1, op, st.
      ifthenelse{is_same_op{'op; let_op};
         mk_bterm{'d1; let_op; hd{'st} :: hd{tl{'st}} :: ((('f ('d +@ 1)) hd{tl{tl{'st}}}) wk{'d; 'T}) wk{'d; 'k} :: nil};
      ifthenelse{is_same_op{'op; eff_op};
         mk_bterm{'d1; eff_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: ((('f ('d +@ 1)) hd{tl{tl{tl{'st}}}}) wk{'d; 'T}) wk{'d; 'k} :: nil};
         mk_bterm{'d; let_op; 'T :: 't :: 'k :: nil}}}}}}}}} 'd 't 'T 'k

(* lt_bool by cases (Virl3_run's l3_lt_t / l3_lt_f, which is not an ancestor here; head 192, stated before its proof). *)
interactive c1_lt_t :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a < 'b } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ btrue }

interactive c1_lt_f :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'b <= 'a } -->
   sequent { <H> >- lt_bool{'a; 'b} ~ bfalse }

(* L6w: two weakenings commute (the lower insertion point first). Structural. *)
interactive wk_wk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- 'd <= 'e } -->
   sequent { <H> >- wk{'e +@ 1; wk{'d; 'x}} ~ wk{'d; wk{'e; 'x}} }

(* L6b plumbing (head 193, stated before any proof): anf keeps a term's depth; a weakening at or below a rotation's depth
 * passes through the rotated term (wk_wk at its inner let); and the atom default's map leaf (anf_map_subst's form). *)
interactive_rw anfk_bdepth :
   ('k in int) --> ('t in BTerm) -->
   bdepth{anfk{'k; 't}} <--> bdepth{'t}

interactive rot_let_wk :
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- 'e <= 'd } -->
   sequent { <H> >- wk{'e; mk_bterm{'d; let_op; 'a :: 'b :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'c :: wk{'d; 'e2} :: nil} :: nil}} ~
      mk_bterm{'d +@ 1; let_op; wk{'e; 'a} :: wk{'e; 'b} ::
         mk_bterm{('d +@ 1) +@ 1; let_op; wk{'d +@ 1; wk{'e; 'ty}} :: wk{'e; 'c} :: wk{'d +@ 1; wk{'e; 'e2}} :: nil} :: nil} }

interactive rot_eff_wk :
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'ty in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   sequent { <H> >- bdepth{'a} = 'd in int } -->
   sequent { <H> >- bdepth{'b} = 'd in int } -->
   sequent { <H> >- bdepth{'c} = 'd in int } -->
   sequent { <H> >- bdepth{'x} = 'd +@ 1 in int } -->
   sequent { <H> >- bdepth{'ty} = 'd in int } -->
   sequent { <H> >- bdepth{'e2} = 'd +@ 1 in int } -->
   sequent { <H> >- 'e <= 'd } -->
   sequent { <H> >- wk{'e; mk_bterm{'d; eff_op; 'a :: 'b :: 'c :: mk_bterm{'d +@ 1; let_op; wk{'d; 'ty} :: 'x :: wk{'d; 'e2} :: nil} :: nil}} ~
      mk_bterm{'d +@ 1; eff_op; wk{'e; 'a} :: wk{'e; 'b} :: wk{'e; 'c} ::
         mk_bterm{('d +@ 1) +@ 1; let_op; wk{'d +@ 1; wk{'e; 'ty}} :: wk{'e; 'x} :: wk{'d +@ 1; wk{'e; 'e2}} :: nil} :: nil} }

interactive anf_map_wk 'm :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'e <= 'd } -->
   sequent { <H> >- mu{mk_bterm{'d; 'op; 'st}} <= 'm +@ 1 } -->
   sequent { <H> >- all t: BTerm. (mu{'t} <= 'm => ('e <= bdepth{'t} => all k: int. anfk{'k; wk{'e; 't}} ~ wk{'e; anfk{'k; 't}})) } -->
   sequent { <H> >- mk_bterm{'d +@ 1; 'op; map{x. anfk{1; 'x}; map{x. wk{'e; 'x}; 'st}}} ~ wk{'e; mk_bterm{'d; 'op; map{x. anfk{1; 'x}; 'st}}} }

(* L6b: anfk commutes with a weakening at or above the term's own depth (rotations by wk_wk). mu induction. *)
interactive anf_wk :
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- 'd <= bdepth{'t} } -->
   sequent { <H> >- anfk{'j; wk{'d; 't}} ~ wk{'d; anfk{'j; 't}} }

(* plug, one unrolling at a variable and at a node. *)
interactive_rw plug_var_rw :
   ('l in nat) --> ('r in nat) -->
   plug{'d; var{'l; 'r}; 'T; 'k} <--> mk_bterm{'d; let_op; 'T :: var{'l; 'r} :: 'k :: nil}

interactive_rw plug_mk_rw :
   ('d1 in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> (compatible_shapes{'d1; shape{'op}; 'st}) -->
   plug{'d; mk_bterm{'d1; 'op; 'st}; 'T; 'k} <-->
      ifthenelse{is_same_op{'op; let_op};
         mk_bterm{'d1; let_op; hd{'st} :: hd{tl{'st}} :: plug{'d +@ 1; hd{tl{tl{'st}}}; wk{'d; 'T}; wk{'d; 'k}} :: nil};
      ifthenelse{is_same_op{'op; eff_op};
         mk_bterm{'d1; eff_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: plug{'d +@ 1; hd{tl{tl{tl{'st}}}}; wk{'d; 'T}; wk{'d; 'k}} :: nil};
         mk_bterm{'d; let_op; 'T :: mk_bterm{'d1; 'op; 'st} :: 'k :: nil}}}

(* wk_wf at a named depth (head 192, stated before its proof). *)
interactive wk_wfn :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm{'n} } -->
   sequent { <H> >- wk{'d; 't} in BTerm{'n +@ 1} }

(* L6a *)
interactive plug_wf :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm{'d} } -->
   [wf] sequent { <H> >- 'T in BTerm{'d} } -->
   [wf] sequent { <H> >- 'k in BTerm{'d +@ 1} } -->
   sequent { <H> >- plug{'d; 't; 'T; 'k} in BTerm{'d} }

(* L6p: a weakening at or below the plug's depth passes through it (wk_wk at the spine). *)
interactive plug_wk :
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'A in BTerm{'d} } -->
   [wf] sequent { <H> >- 'T in BTerm{'d} } -->
   [wf] sequent { <H> >- 'k in BTerm{'d +@ 1} } -->
   sequent { <H> >- 'e <= 'd } -->
   sequent { <H> >- wk{'e; plug{'d; 'A; 'T; 'k}} ~ plug{'d +@ 1; wk{'e; 'A}; wk{'e; 'T}; wk{'e; 'k}} }

(* L6c: plugging into a plug is plugging into its tail. *)
interactive plug_assoc :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'A in BTerm{'d} } -->
   [wf] sequent { <H> >- 'T1 in BTerm{'d} } -->
   [wf] sequent { <H> >- 'B in BTerm{'d +@ 1} } -->
   [wf] sequent { <H> >- 'T in BTerm{'d} } -->
   [wf] sequent { <H> >- 'k in BTerm{'d +@ 1} } -->
   sequent { <H> >- plug{'d; plug{'d; 'A; 'T1; 'B}; 'T; 'k} ~ plug{'d; 'A; 'T1; plug{'d +@ 1; 'B; wk{'d; 'T}; wk{'d; 'k}}} }

(* L6d plumbing (head 193, stated before any proof): at a head that is no let or eff, plug is the let itself (anf_plug's
 * default case, through anfk0_rotk). *)
interactive plug_default :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- "assert"{bnot{rotk{'x}}} } -->
   sequent { <H> >- plug{'d; 'x; 'T; 'k} ~ mk_bterm{'d; let_op; 'T :: 'x :: 'k :: nil} }

(* L6d: anfk{0} of a let is the plug of its flattened bound. mu induction on t, generalised over d, T, k. *)
interactive anf_plug :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 't in BTerm{'d} } -->
   [wf] sequent { <H> >- 'T in BTerm{'d} } -->
   [wf] sequent { <H> >- 'k in BTerm{'d +@ 1} } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; let_op; 'T :: 't :: 'k :: nil}} ~ plug{'d; anfk{0; 't}; anfk{1; 'T}; anfk{0; 'k}} }

(* L6e: the two corollaries case 1d uses, at depth 0. *)
interactive anf_let_cong :
   [wf] sequent { <H> >- 'X in BTerm{0} } -->
   [wf] sequent { <H> >- 'Y in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   sequent { <H> >- anfk{0; 'X} ~ anfk{0; 'Y} } -->
   sequent { <H> >- anfk{0; mk_bterm{0; let_op; 'T :: 'X :: 'k :: nil}} ~ anfk{0; mk_bterm{0; let_op; 'T :: 'Y :: 'k :: nil}} }

interactive anf_let_idem :
   [wf] sequent { <H> >- 'X in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   sequent { <H> >- anfk{0; mk_bterm{0; let_op; anfk{1; 'T} :: 'X :: anfk{0; 'k} :: nil}} ~ anfk{0; mk_bterm{0; let_op; 'T :: 'X :: 'k :: nil}} }

(* STEP-PLAN L7 (head 193, stated before any proof): the atom facts anf_step's value cases need. An atom is a term whose head
 * is no expression op (a variable counts); anf treats it the same at both sorts (S1-F7 (a)), it is never rotated, and every
 * value aeval2 or effop returns is one. *)
define unfold_vatom : vatom{'v} <--> dest_bterm{'v; l, r. btrue; d, op, st. bnot{is_eop{'op}}}

(* head 194, stated before its proof: vatom is a boolean on BTerm (effop_vd's wf premises and anf_step need it). *)
interactive venc_bt_wf {| intro [] |} :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- venc{'i} in BTerm }

interactive capv_bt_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- capv{'p} in BTerm }

interactive vatom_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- vatom{'v} in bool }

interactive atom_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_eop{'op}}} } -->
   sequent { <H> >- anfk{0; mk_bterm{'d; 'op; 'st}} ~ anfk{1; mk_bterm{'d; 'op; 'st}} }

interactive vatom_anfk :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- "assert"{vatom{'v}} } -->
   sequent { <H> >- anfk{0; 'v} ~ anfk{1; 'v} }

interactive vatom_rotk :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- "assert"{vatom{'v}} } -->
   sequent { <H> >- "assert"{bnot{rotk{'v}}} }

interactive vatom_anfk1 :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- vatom{anfk{1; 'v}} ~ vatom{'v} }

(* L7b plumbing (head 193, stated before any proof): a numeral's op is no expression op; aeval's and interp's values are atoms,
 * as a decide that is true on every inr. *)
interactive num_op_eop :
   [wf] sequent { <H> >- 'op in Operator } -->
   sequent { <H> >- "assert"{is_num_op{'op}} } -->
   sequent { <H> >- "assert"{bnot{is_eop{'op}}} }

interactive num_vatom :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- "assert"{is_num{'v}} } -->
   sequent { <H> >- "assert"{vatom{'v}} }

interactive interp_vatom :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm } -->
   [wf] sequent { <H> >- 'v2 in BTerm } -->
   sequent { <H> >- "assert"{decide{interp{'p; 'v1; 'v2}; v. vatom{'v}; x. btrue}} }

interactive aeval_vatom :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{decide{aeval{'t}; v. vatom{'v}; x. btrue}} }

interactive aeval2_vd :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{decide{aeval2{'t}; v. vatom{'v}; x. btrue}} }

interactive aeval2_vatom 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{vatom{'v}} }

(* L7c plumbing (head 193, stated before any proof): a decide that is true on every inr, closed through effop's shapes (exact
 * arity list matches, an if, a decide on an A + unit), and effop's three result values (capv, venc, a_unit) are atoms. *)
interactive l1of_vd :
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   sequent { <H>; a: BTerm >- "assert"{decide{'F['a]; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{l1of{'vs; a. 'F['a]}; rs. 'R['rs]; x. btrue}} }

interactive l2of_vd :
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   sequent { <H>; a: BTerm; b: BTerm >- "assert"{decide{'F['a; 'b]; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{l2of{'vs; a, b. 'F['a; 'b]}; rs. 'R['rs]; x. btrue}} }

interactive l3of_vd :
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   sequent { <H>; a: BTerm; b: BTerm; c: BTerm >- "assert"{decide{'F['a; 'b; 'c]; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{l3of{'vs; a, b, c. 'F['a; 'b; 'c]}; rs. 'R['rs]; x. btrue}} }

interactive vd_ite :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{decide{'X; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{'Y; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{ifthenelse{'b; 'X; 'Y}; rs. 'R['rs]; x. btrue}} }

interactive vd_dec 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'X in 'A + unit } -->
   [wf] sequent { <H>; v: 'A + unit >- decide{decide{'v; u. 'P['u]; w. inr{it}}; rs. 'R['rs]; x. btrue} in bool } -->
   sequent { <H>; u: 'A >- "assert"{decide{'P['u]; rs. 'R['rs]; x. btrue}} } -->
   sequent { <H> >- "assert"{decide{decide{'X; u. 'P['u]; w. inr{it}}; rs. 'R['rs]; x. btrue}} }

interactive capv_vatom :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- "assert"{vatom{capv{'p}}} }

interactive unit_vatom :
   sequent { <H> >- "assert"{vatom{a_unit}} }

interactive effop_vd :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{decide{effop{'o; 'vs; 's}; rs. vatom{fst{'rs}}; x. btrue}} }

interactive effop_vatom 'o 'vs 's :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- effop{'o; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- "assert"{vatom{fst{'rs}}} }

(* L7d: a closed let whose bound is not terminal steps by congruence on its bound. *)
interactive l2step_let_nt :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   sequent { <H> >- "assert"{bnot{is_terminal{'x}}} } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'x :: 'k :: nil}, 's)} ~
      decide{l2step{('x, 's)}; c1. inl{(mk_term{let_op; 'T :: fst{'c1} :: 'k :: nil}, snd{'c1})}; x. inr{it}} }

(* L7e *)
interactive is_true_anfk1 :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_true{anfk{1; 'v}} ~ is_true{'v} }

interactive is_false_anfk1 :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- is_false{anfk{1; 'v}} ~ is_false{'v} }

(* THE SIMULATION (S1 part 2), modulo anf. *)
(* STEP-PLAN anf_step cases with no induction (head 194, stated before any proof), in anf_step's own premise/conclusion form
 * at a fixed head: S-RET (a let whose bound is a ret), S-APP, S-IF, S-EFF (a top-level eff). *)
interactive anf_step_ret :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_step_app :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; app_op; 'f :: 'v :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; app_op; 'f :: 'v :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_step_if :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_step_eff :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

(* STEP-PLAN head 194, THE INDUCTION (stated before any proof): simf is anf_step's conclusion over the source's own step,
 * "true" where the source is stuck; anf_sim is proved by mu induction, dispatching to the lemmas below (the IH a premise). *)
define unfold_simf : simf{'e; 's} <-->
   decide{l2step{('e, 's)}; c0. decide{l2step{(anfk{0; 'e}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; fst{'c0}}); (snd{'c} = snd{'c0} in Store)}}; x. void}; x. "true"}

interactive l2step_other :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; if_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   sequent { <H> >- l2step{(mk_bterm{0; 'op; 'st}, 's)} ~ inr{it} }

interactive anf_step_via 'R :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- anfk{0; 'e} ~ anfk{0; 'R} } -->
   sequent { <H> >- decide{l2step{('R, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} } -->
   sequent { <H> >- simf{'R; 's} } -->
   sequent { <H> >- decide{l2step{(anfk{0; 'e}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_step_let_cong :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{bnot{is_terminal{'b}}} } -->
   sequent { <H> >- "assert"{bnot{is_terminal{anfk{0; 'b}}}} } -->
   sequent { <H> >- anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}} ~ mk_bterm{0; let_op; anfk{1; 'T} :: anfk{0; 'b} :: anfk{0; 'k} :: nil} } -->
   sequent { <H> >- simf{'b; 's} } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

(* anf_sim's let case (head 194, stated before its proof): the IH a premise below mu of the let; cases on the bound's head
 * (ret: anf_step_ret; let / eff: anf_step_via through the rotation; app / if: anf_step_let_cong; else the source is stuck). *)
interactive anf_sim_let :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- all ee: BTerm{0}. (mu{'ee} < mu{mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}} => all ss: Store. simf{'ee; 'ss}) } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}}, 's)};
      c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

interactive anf_sim :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- simf{'e; 's} }

interactive anf_step :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inl{('e1, 's1)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{l2step{(anfk{0; 'e}, 's)}; c. "and"{(fst{'c} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; 'e1}); (snd{'c} = 's1 in Store)}}; x. void} }

(* STEP-PLAN head 194, anf_stuck's no-induction cases (stated before any proof): a stuck source flattens to a stuck term. *)
interactive anf_stuck_ret :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; let_op; 'T :: mk_bterm{0; ret_op; 'a :: nil} :: 'k :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_app :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; app_op; 'f :: 'v :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; app_op; 'f :: 'v :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_if :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; if_op; 'a :: 'b1 :: 'b2 :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_eff :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_other :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- compatible_shapes{0; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; app_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; if_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op; eff_op}}} } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; 'op; 'st}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

(* STEP-PLAN head 195, anf_stuck's IH half (stated before any proof): stf is simf's inr twin; anf_stf is proved by mu
 * induction with anf_sim's frame, dispatching the let case to anf_stuck_let (the IH a premise). *)
define unfold_stf : stf{'e; 's} <-->
   decide{l2step{('e, 's)}; c0. "true"; x. (l2step{(anfk{0; 'e}, 's)} = inr{it} in (BTerm{0} * Store) + unit)}

interactive anfd_let_nle :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'op1 in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op1}; 'st1} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; eff_op}}} } -->
   sequent { <H> >- anfk{0; mk_bterm{0; let_op; 'T :: mk_bterm{0; 'op1; 'st1} :: 'k :: nil}} ~
      mk_bterm{0; let_op; anfk{1; 'T} :: anfk{0; mk_bterm{0; 'op1; 'st1}} :: anfk{0; 'k} :: nil} }

interactive anfk0_nt :
   [wf] sequent { <H> >- 'op1 in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{'op1}; 'st1} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; let_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; eff_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_same_op{'op1; ret_op}}} } -->
   sequent { <H> >- "assert"{bnot{is_terminal{anfk{0; mk_bterm{0; 'op1; 'st1}}}}} }

interactive let_stuck_bound 'T 'k :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'T2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T2 :: 'b :: 'k2 :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive eff_stuck_cont 'k :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'T :: 'O :: 'al :: 'k2 :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive rot_let_stuck :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'T1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b2 in BTerm{1} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; let_op; 'T1 :: 'b1 :: 'b2 :: nil} :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T1 :: 'b1 :: mk_bterm{0 +@ 1; let_op; wk{0; 'T} :: 'b2 :: wk{0; 'k} :: nil} :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive rot_eff_stuck :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'T2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'O in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'k2 in BTerm{1} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: mk_bterm{0; eff_op; 'T2 :: 'O :: 'al :: 'k2 :: nil} :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'T2 :: 'O :: 'al :: mk_bterm{0 +@ 1; let_op; wk{0; 'T} :: 'k2 :: wk{0; 'k} :: nil} :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_via 'R :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- anfk{0; 'e} ~ anfk{0; 'R} } -->
   sequent { <H> >- l2step{('R, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- stf{'R; 's} } -->
   sequent { <H> >- l2step{(anfk{0; 'e}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_let_cong :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- "assert"{bnot{is_terminal{'b}}} } -->
   sequent { <H> >- "assert"{bnot{is_terminal{anfk{0; 'b}}}} } -->
   sequent { <H> >- anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}} ~ mk_bterm{0; let_op; anfk{1; 'T} :: anfk{0; 'b} :: anfk{0; 'k} :: nil} } -->
   sequent { <H> >- stf{'b; 's} } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stuck_let :
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- all ee: BTerm{0}. (mu{'ee} < mu{mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}} => all ss: Store. stf{'ee; 'ss}) } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; mk_bterm{0; let_op; 'T :: 'b :: 'k :: nil}}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

interactive anf_stf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- stf{'e; 's} }

interactive anf_stuck :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- l2step{(anfk{0; 'e}, 's)} = inr{it} in (BTerm{0} * Store) + unit }

(* STEP-PLAN head 195, anf_run (stated before any proof): the two runs carry SAME FLATTENING and the same store. *)
define unfold_rv : rv{'t} <--> dest_bterm{'t; l, r. inr{it}; d, op, st. ifthenelse{is_same_op{'op; ret_op}; aeval2{hd{'st}}; inr{it}}}
define unfold_relc : relc{'c; 'd} <-->
   "and"{(fst{'c} in BTerm{0}); "and"{(fst{'d} in BTerm{0}); "and"{(anfk{0; fst{'c}} ~ anfk{0; fst{'d}}); (snd{'c} = snd{'d} in Store)}}}
define unfold_itrel : itrel{'p; 'q} <--> decide{'p; c. decide{'q; d. relc{'c; 'd}; z. void}; z. decide{'q; d. void; z. "true"}}

interactive rv0_wf :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- rv{'t} in BTerm{0} + unit }

interactive rv_nt :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{bnot{is_terminal{'t}}} } -->
   sequent { <H> >- rv{'t} ~ inr{it} }

interactive rv_anf :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   sequent { <H> >- decide{rv{'x}; v. inl{anfk{1; 'v}}; z. inr{it}} ~ rv{anfk{0; 'x}} }

interactive rv_rel :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   sequent { <H> >- anfk{0; 'x} ~ anfk{0; 'y} } -->
   sequent { <H> >- decide{rv{'x}; v. inl{anfk{1; 'v}}; z. inr{it}} ~ decide{rv{'y}; v. inl{anfk{1; 'v}}; z. inr{it}} }

interactive step_rel :
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- anfk{0; 'x} ~ anfk{0; 'y} } -->
   sequent { <H> >- itrel{l2step{('x, 's)}; l2step{('y, 's)}} }

(* virl2_rules' iter2_succ, BY COPY (virl2_rules is not an ancestor here; the L5 A4 practice): the iteration at n + 1. *)
interactive_rw l2iter_succ1 :
   ('n in nat) -->
   l2iter{'n +@ 1; 'c} <--> decide{l2iter{'n; 'c}; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; l2step{'c1}}; x. inr{it}}

interactive iter_rel :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'x in BTerm{0} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- anfk{0; 'x} ~ anfk{0; 'y} } -->
   sequent { <H> >- itrel{l2iter{'n; ('x, 's)}; l2iter{'n; ('y, 's)}} }

(* A run of n steps returns the same value, compared after flattening (RESTATED with M-S1-1: a run
 * of the flattened program passes through terms that are not themselves flat, so its value is
 * compared under anfv on both sides; at int and bool the comparison is equality). *)
interactive anf_run :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- decide{l2run{'n; (anfk{0; 'e}, 's)}; v. inl{anfk{1; 'v}}; x. inr{it}} = decide{l2run{'n; ('e, 's)}; v. inl{anfk{1; 'v}}; x. inr{it}} in BTerm{0} + unit }
