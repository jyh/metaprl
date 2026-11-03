(*
 * O95 VIR L1, the MetaPRL arm: OBJECT-L1 section 5 (progress, preservation, safety) for closed
 * well-typed programs.  The invariant a step carries: e in L1Lang{sig1}, bdepth e = 0, tyok e.
 * The checker compares types with ty_eq (a boolean), so the cases need "ty_eq true means equal":
 * ty_eq_sound (virl1_subst) wants is_tyterm on its first argument, which in every case here is a
 * checker RESULT.  ty_eq_tyterm supplies it: ty_eq succeeds only on a type term.
 *)
extends Virl1_lsub

open Basic_tactics

interactive_rw ty_eq_var :
   ('l in nat) --> ('r in nat) --> ty_eq{var{'l; 'r}; 't2} <--> bfalse

(* An arrow node has (at least) its two children. *)
interactive arrow_kids 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- 2 <= length{'st} }

interactive arrow_hd_wf 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- hd{'st} in BTerm }

interactive arrow_hd2_wf 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; arrow_op}} } -->
   sequent { <H> >- hd{tl{'st}} in BTerm }

interactive ty_eq_tyterm 'b :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- ty_eq{'a; 'b} = btrue in bool } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool }

(* ty_eq true on closed terms is equality, whichever side is a checker result. *)
interactive ty_eq_eq :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- ty_eq{'a; 'b} = btrue in bool } -->
   sequent { <H> >- 'a = 'b in BTerm{0} }

(* Inverting the checker's and the step function's decide: an inl result came from an inl. *)
interactive dec_inv 'R :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'R in BTerm{0} } -->
   [wf] sequent { <H>; t: BTerm{0} >- 'F['t] in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   sequent { <H> >- exst t: BTerm{0}. ('x = inl{'t} in BTerm{0} + unit & 'F['t] = inl{'R} in BTerm{0} + unit) }

(* The step function on a node, one unrolling (the form the cases read). *)
interactive_rw l1step_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   l1step{mk_bterm{'d; 'op; 'st}} <-->
   ifthenelse{is_same_op{'op; let_op};
      dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
         ifthenelse{is_same_op{'op1; ret_op};
            decide{aeval{hd{'st1}}; v. inl{subst{hd{tl{tl{'st}}}; 'v}}; x. inr{it}};
            decide{l1step{hd{tl{'st}}}; e1. inl{mk_term{let_op; hd{'st} :: 'e1 :: hd{tl{tl{'st}}} :: nil}}; x. inr{it}}}};
   ifthenelse{is_same_op{'op; app_op};
      decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v. app_val{'f; 'v}; x. inr{it}}; x. inr{it}};
   ifthenelse{is_same_op{'op; if_op};
      decide{aeval{hd{'st}}; v.
         ifthenelse{is_true{'v}; inl{hd{tl{'st}}};
         ifthenelse{is_false{'v}; inl{hd{tl{tl{'st}}}}; inr{it}}}; x. inr{it}};
   inr{it}}}}

(* A closed term is a node at depth 0. *)
interactive bterm0_split :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- bdepth{'c} = 0 in int } -->
   sequent { <H> >- exst op: Operator. exst st: list{BTerm}.
      (compatible_shapes{0; shape{'op}; 'st} & 'c = mk_bterm{0; 'op; 'st} in BTerm) }

(* A node's operator, once is_same_op says which it is. *)
interactive same_op_sq :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'op ~ 'X }

(* A closed node's children (positions 0..2): in the language, at the shape's depth, tyok. *)
interactive kid0 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; 'X; 'st}} = btrue in bool } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- hd{'st} in L1Lang{sig1} & (0 +@ nth{shape{'X}; 0} = bdepth{hd{'st}} in int & tyok{hd{'st}} = btrue in bool) }

interactive kid1 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; 'X; 'st}} = btrue in bool } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- hd{tl{'st}} in L1Lang{sig1} & (0 +@ nth{shape{'X}; 1} = bdepth{hd{tl{'st}}} in int & tyok{hd{tl{'st}}} = btrue in bool) }

interactive kid2 'X :
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{'X}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; 'X; 'st}} = btrue in bool } -->
   sequent { <H> >- 3 <= length{shape{'X}} } -->
   sequent { <H> >- hd{tl{tl{'st}}} in L1Lang{sig1} & (0 +@ nth{shape{'X}; 2} = bdepth{hd{tl{tl{'st}}}} in int & tyok{hd{tl{tl{'st}}}} = btrue in bool) }

(* VALUES: the forms aeval returns are closed tyok members of the language. *)
interactive vl_num_z :
   sequent { <H> >- num_z in L1Lang{sig1} }

interactive vl_a_true :
   sequent { <H> >- a_true in L1Lang{sig1} }

interactive vl_a_false :
   sequent { <H> >- a_false in L1Lang{sig1} }

interactive vl_num_b0 :
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- 'n in L1Lang{sig1} } -->
   sequent { <H> >- num_b0{'n} in L1Lang{sig1} }

interactive vl_num_b1 :
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- 'n in L1Lang{sig1} } -->
   sequent { <H> >- num_b1{'n} in L1Lang{sig1} }

interactive vl_num_neg :
   [wf] sequent { <H> >- 'n in BTerm{0} } -->
   sequent { <H> >- 'n in L1Lang{sig1} } -->
   sequent { <H> >- num_neg{'n} in L1Lang{sig1} }

interactive tyok_neg_intro :
   [wf] sequent { <H> >- 'n in BTerm } -->
   sequent { <H> >- tyok{'n} = btrue in bool } -->
   sequent { <H> >- tyok{num_neg{'n}} = btrue in bool }

interactive tyok_true :
   sequent { <H> >- tyok{a_true} = btrue in bool }

interactive tyok_false :
   sequent { <H> >- tyok{a_false} = btrue in bool }

interactive vencn_lang :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vencn{'n} in L1Lang{sig1} }

interactive vencn_tyok :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- tyok{vencn{'n}} = btrue in bool }

interactive venc_lang :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- venc{'i} in L1Lang{sig1} }

interactive venc_tyok :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- tyok{venc{'i}} = btrue in bool }

interactive vbool_lang :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- vbool{'b} in L1Lang{sig1} }

interactive vbool_tyok :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- tyok{vbool{'b}} = btrue in bool }

(* A result inl{X} = inl{v}: v is a closed tyok member when X is. *)
interactive inl_lang 'H :
   [wf] sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J> >- 'X in BTerm{0} } -->
   [main] sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J> >- 'X in L1Lang{sig1} } -->
   [main] sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J> >- tyok{'X} = btrue in bool } -->
   sequent { <H>; w: inl{'X} = inl{'v} in BTerm{0} + unit; <J> >- 'v in L1Lang{sig1} & tyok{'v} = btrue in bool }

(* P1's results (interp) are closed tyok members. *)
interactive interp_lang 'p 'v1 'v2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- interp{'p; 'v1; 'v2} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Lang{sig1} & tyok{'v} = btrue in bool }

(* Every term is a variable or a node (equalities in BTerm, which are types). *)
interactive bterm_split :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- (exst ll: nat. exst rr: nat. 't = var{'ll; 'rr} in BTerm) or
      (exst dd: nat. exst oo: Operator. exst ss: list{BTerm}. (compatible_shapes{'dd; shape{'oo}; 'ss} & 't = mk_bterm{'dd; 'oo; 'ss} in BTerm)) }

(* Case analysis on any term, with NAMED variables (exists-elimination freshens its names, so a quote cannot reach them). *)
interactive bterm_cases 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; cl: nat; cr: nat; 't = var{'cl; 'cr} in BTerm >- 'C } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't = mk_bterm{'cd; 'cop; 'cst} in BTerm >- 'C } -->
   sequent { <H> >- 'C }

(* Inverting a dest_bterm whose variable branch is inr: the term is a node, named, and the node branch is inl. *)
interactive dest_cases 't 'R bind{d, op, st. 'F['d; 'op; 'st]} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, op, st. 'F['d; 'op; 'st]} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst};
      't = mk_bterm{'cd; 'cop; 'cst} in BTerm; 'F['cd; 'cop; 'cst] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dest_cases_a 't 'R bind{d, op, st. 'F['d; 'op; 'st]} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, op, st. 'F['d; 'op; 'st]} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; ad: nat; aop: Operator; ast: list{BTerm}; compatible_shapes{'ad; shape{'aop}; 'ast};
      't = mk_bterm{'ad; 'aop; 'ast} in BTerm; 'F['ad; 'aop; 'ast] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dest_cases_b 't 'R bind{d, op, st. 'F['d; 'op; 'st]} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, op, st. 'F['d; 'op; 'st]} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; bd: nat; bop: Operator; bst: list{BTerm}; compatible_shapes{'bd; shape{'bop}; 'bst};
      't = mk_bterm{'bd; 'bop; 'bst} in BTerm; 'F['bd; 'bop; 'bst] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dest_cases_e 't 'R bind{d, op, st. 'F['d; 'op; 'st]} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, op, st. 'F['d; 'op; 'st]} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; ed: nat; eop: Operator; est: list{BTerm}; compatible_shapes{'ed; shape{'eop}; 'est};
      't = mk_bterm{'ed; 'eop; 'est} in BTerm; 'F['ed; 'eop; 'est] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

(* Case analysis on a checker or evaluator result, with named variables. *)
interactive union_split :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- (exst t: BTerm{0}. 'x = inl{'t} in BTerm{0} + unit) or (exst u: unit. 'x = inr{'u} in BTerm{0} + unit) }

interactive union_cases 'x :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   [main] sequent { <H>; du: BTerm{0}; 'x = inl{'du} in BTerm{0} + unit >- 'C } -->
   [main] sequent { <H>; dv: unit; 'x = inr{'dv} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dec_cases 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; du: BTerm{0}; 'x = inl{'du} in BTerm{0} + unit; 'F['du] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dec_cases_w 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; dw: BTerm{0}; 'x = inl{'dw} in BTerm{0} + unit; 'F['dw] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dec_cases_f 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; df: BTerm{0}; 'x = inl{'df} in BTerm{0} + unit; 'F['df] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dec_cases_g 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; dg: BTerm{0}; 'x = inl{'dg} in BTerm{0} + unit; 'F['dg] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive dec_cases_h 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; dh: BTerm{0}; 'x = inl{'dh} in BTerm{0} + unit; 'F['dh] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

(* An atom's value has the atom's type (atom_sound without the exists). *)
interactive atom_tc 'a 'tau :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- aeval{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- tc{bfalse; 'v} = inl{'tau} in BTerm{0} + unit }

(* The atom evaluator on a node, one unrolling. *)
interactive_rw aeval_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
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

(* A closed node whose operator is X: its first two children, when X gives them depth 0, are closed. *)
interactive node_kid0 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 1 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 0} = 0 in int } -->
   sequent { <H> >- hd{'st} in BTerm{0} }

interactive node_kid1 'd 'op 'X :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'd = 0 in int } -->
   sequent { <H> >- 2 <= length{shape{'X}} } -->
   sequent { <H> >- nth{shape{'X}; 1} = 0 in int } -->
   sequent { <H> >- hd{tl{'st}} in BTerm{0} }

(* The binary prim's last step: an inl from decide over interp is interp's value. *)
interactive dec_interp 'x 'p 'v1 :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- decide{'x; v2. interp{'p; 'v1; 'v2}; z. inr{it}} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Lang{sig1} & tyok{'v} = btrue in bool }

(* An atom's value is a closed tyok member of the language. *)
interactive aeval_lang 'a :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tyok{'a} = btrue in bool } -->
   sequent { <H> >- aeval{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Lang{sig1} & tyok{'v} = btrue in bool }

(* A node in the language has its children in the language. *)
interactive node_lang 'nd 'nop :
   [wf] sequent { <H> >- 'nd in nat } -->
   [wf] sequent { <H> >- 'nop in Operator } -->
   [wf] sequent { <H> >- 'nst in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'nd; shape{'nop}; 'nst} } -->
   sequent { <H> >- mk_bterm{'nd; 'nop; 'nst} in L1Lang{sig1} } -->
   sequent { <H> >- 'nst in list{L1Lang{sig1}} }

(* The fix step's double substitution is closed. *)
interactive subst2_wf :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 2 in int } -->
   sequent { <H> >- subst{subst{'e; 'f}; 'v} in BTerm{0} }

(* THE STEP INVARIANT, with the type: e1 is a closed tyok member of the language that the checker types tau. *)
define unfold_inv1 : inv1{'e1; 'tau} <-->
   ('e1 in L1Lang{sig1} & (bdepth{'e1} = 0 in int & (tyok{'e1} = btrue in bool & tc{btrue; 'e1} = inl{'tau} in BTerm{0} + unit)))

(* PRESERVATION as a motive for the language's induction.  Each antecedent is a type under the earlier ones
   (implies_type is dependent): tc and l1step are typed once the depth is 0. *)
define unfold_presP : presP{'e} <-->
   (bdepth{'e} = 0 in int => (tyok{'e} = btrue in bool => all tau: BTerm{0}. (tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit =>
      all e1: BTerm{0}. (l1step{'e} = inl{'e1} in BTerm{0} + unit => inv1{'e1; 'tau}))))

(* The three operators that step (OBJECT-L1 s3), each on its own node. *)
interactive pres_let 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. presP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; let_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; let_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; let_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- inv1{'e1; 'tau} }

interactive pres_app 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. presP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; app_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; app_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; app_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- inv1{'e1; 'tau} }

interactive pres_if 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. presP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; if_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; if_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- l1step{mk_bterm{0; if_op; 'st}} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- inv1{'e1; 'tau} }

interactive pres_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- presP{var{'l; 'r}} }

interactive pres_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. presP{'c}} } -->
   sequent { <H> >- presP{mk_bterm{'d; 'op; 'st}} }

interactive pres_all :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- presP{'e} }

(* OBJECT-L1 s5, PRESERVATION: a step of a closed tyok program the checker types tau gives such a program of type tau. *)
interactive preservation 'e :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- inv1{'e1; 'tau} }

(* PROGRESS (OBJECT-L1 s5).  "e steps" is the boolean stepsB{e}: l1step{e} is an inl.  The motive's conclusion is
   a boolean equation, so no exists sits in it; progress_ex at the end gives the exists form, witness named. *)
define unfold_stepsB : stepsB{'e} <--> decide{l1step{'e}; x. btrue; y. bfalse}

(* An atom of a type evaluates, and its value is NAMED (atom_sound with the exists eliminated by the rule). *)
interactive atom_cases 'a 'tau :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'tau} in BTerm{0} + unit } -->
   [main] sequent { <H>; av: BTerm{0}; aeval{'a} = inl{'av} in BTerm{0} + unit;
      tc{bfalse; 'av} = inl{'tau} in BTerm{0} + unit; is_val{'av} = btrue in bool >- 'C } -->
   sequent { <H> >- 'C }

(* The if and app steps end in a two-way test that returns inl on either branch. *)
interactive ite2_inl :
   [wf] sequent { <H> >- 'b1 in bool } -->
   [wf] sequent { <H> >- 'b2 in bool } -->
   sequent { <H> >- bor{'b1; 'b2} = btrue in bool } -->
   sequent { <H> >- decide{ifthenelse{'b1; inl{'x1}; ifthenelse{'b2; inl{'x2}; inr{it}}}; x. btrue; y. bfalse} = btrue in bool }

(* The let-step: an inner step that is an inl gives an outer inl. *)
interactive dec_lift 'x :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- decide{'x; a. btrue; b. bfalse} = btrue in bool } -->
   sequent { <H> >- decide{decide{'x; a. inl{'F['a]}; b. inr{it}}; y. btrue; z. bfalse} = btrue in bool }

(* The same, with the value named bv (two atoms in one context). *)
interactive atom_cases_b 'a 'tau :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'tau} in BTerm{0} + unit } -->
   [main] sequent { <H>; bv: BTerm{0}; aeval{'a} = inl{'bv} in BTerm{0} + unit;
      tc{bfalse; 'bv} = inl{'tau} in BTerm{0} + unit; is_val{'bv} = btrue in bool >- 'C } -->
   sequent { <H> >- 'C }

(* A function type the checker accepts is an arrow. *)
interactive tc_arrow_arrow 'targ 'tau :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc_arrow{'tfun; 'targ} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- is_arrow_ty{'tfun} = btrue in bool }

interactive is_terminal_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- is_terminal{'e} in bool }

interactive stepsB_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- stepsB{'e} in bool }

interactive bor_left :
   [wf] sequent { <H> >- 'b2 in bool } -->
   sequent { <H> >- 'b1 = btrue in bool } -->
   sequent { <H> >- bor{'b1; 'b2} = btrue in bool }

interactive bor_right :
   [wf] sequent { <H> >- 'b1 in bool } -->
   sequent { <H> >- 'b2 = btrue in bool } -->
   sequent { <H> >- bor{'b1; 'b2} = btrue in bool }

define unfold_progP : progP{'e} <-->
   (bdepth{'e} = 0 in int => (tyok{'e} = btrue in bool => all tau: BTerm{0}. (tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit =>
      bor{is_terminal{'e}; stepsB{'e}} = btrue in bool)))

interactive prog_let 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. progP{'c}} } -->
   sequent { <H> >- tyok{mk_bterm{0; let_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; let_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- stepsB{mk_bterm{0; let_op; 'st}} = btrue in bool }

interactive prog_app 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; app_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; app_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- stepsB{mk_bterm{0; app_op; 'st}} = btrue in bool }

interactive prog_if 'st 'tau :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; if_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; if_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- stepsB{mk_bterm{0; if_op; 'st}} = btrue in bool }

interactive prog_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- progP{var{'l; 'r}} }

interactive prog_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in SubOp{sig_ops{sig1}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. progP{'c}} } -->
   sequent { <H> >- progP{mk_bterm{'d; 'op; 'st}} }

interactive prog_all :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- progP{'e} }

(* OBJECT-L1 s5, PROGRESS: a closed tyok program the checker types is terminal or steps. *)
interactive progress 'e 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- bor{is_terminal{'e}; stepsB{'e}} = btrue in bool }

(* The same, with the step's result: terminal, or l1step{e} = inl{e1} for some closed e1. *)
interactive progress_ex 'e 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- is_terminal{'e} = btrue in bool or (exst e1: BTerm{0}. l1step{'e} = inl{'e1} in BTerm{0} + unit) }

(* SAFETY (OBJECT-L1 s5).  e -->* e1 is l1iter{n; e} = inl{e1} (virl1_step: n iterations, a terminal iterate repeated).
   Every iterate keeps the invariant (preservation at each step), so by progress it is terminal or steps. *)
interactive l1iter0_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1iter{'n; 'e} in BTerm{0} + unit }

define unfold_itP : itP{'n; 'e; 'tau} <--> all e1: BTerm{0}. (l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit => inv1{'e1; 'tau})

interactive iter_inv :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- itP{'n; 'e; 'tau} }

(* OBJECT-L1 s5, SAFETY: whatever a closed typed program reaches is terminal or steps.  No well-typed program gets stuck. *)
interactive safety 'n 'e 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- bor{is_terminal{'e1}; stepsB{'e1}} = btrue in bool }

(* OBJECT-L1 s5, DETERMINISM: by construction, l1step is a function. *)
interactive determinism 'e :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- l1step{'e} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- l1step{'e} = inl{'e2} in BTerm{0} + unit } -->
   sequent { <H> >- 'e1 = 'e2 in BTerm{0} }
