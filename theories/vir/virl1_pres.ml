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
