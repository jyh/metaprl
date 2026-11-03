(*
 * O95 VIR L2, the MetaPRL arm: the structural rules of the program logic (a split of virl2_triple; DECLARATIONS D6).
 *
 * The let rule needs the step of a let DECOMPOSED through the congruence: a let whose bound term is not terminal steps
 * by its bound term's step (step2_let_cong), and a let whose bound term is terminal steps to the body at retv
 * (step2_let_term).  Both are stated for ANY term, by case analysis on its outer node (the kit below), so no rule
 * depends on which L2 form the bound term is.
 *)
extends Virl2_triple

open Basic_tactics

(* The kit (the virl1_atom W3 kit, restated here: this branch predates it). *)
interactive l2_same_op_sq0 :
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   sequent { <H> >- "assert"{is_same_op{'op; 'X}} } -->
   sequent { <H> >- 'op ~ 'X }

interactive l2_bterm_split0 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- (exst ll: nat. exst rr: nat. 't = var{'ll; 'rr} in BTerm) or
      (exst dd: nat. exst oo: Operator. exst ss: list{BTerm}. (compatible_shapes{'dd; shape{'oo}; 'ss} & 't = mk_bterm{'dd; 'oo; 'ss} in BTerm)) }

interactive l2_bterm_cases0 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; cl: nat; cr: nat; 't = var{'cl; 'cr} in BTerm >- 'C } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't = mk_bterm{'cd; 'cop; 'cst} in BTerm >- 'C } -->
   sequent { <H> >- 'C }

interactive l2_bterm_cases0s 't :
   [wf] sequent { <H> >- 't in BTerm } -->
   [main] sequent { <H>; cl: nat; cr: nat; 't ~ var{'cl; 'cr} >- 'C } -->
   [main] sequent { <H>; cd: nat; cop: Operator; cst: list{BTerm}; compatible_shapes{'cd; shape{'cop}; 'cst}; 't ~ mk_bterm{'cd; 'cop; 'cst} >- 'C } -->
   sequent { <H> >- 'C }

(* A variable configuration does not step. *)
interactive_rw step2_var : ('l in nat) --> ('r in nat) --> l2step{(var{'l; 'r}, 's)} <--> inr{it}

(* A configuration's result as a squiggle (the union of configurations is sqsimple). *)
interactive cfg_sq :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'x = 'y in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* THE CONGRUENCE: a let whose bound term is not terminal steps by its bound term's step. *)
interactive_rw step2_let_cong :
   ('e1 in BTerm) --> (is_terminal{'e1} = bfalse in bool) -->
   l2step{(e_let{'ty; 'e1; x. 'e2['x]}, 's)} <-->
   decide{l2step{('e1, 's)}; c1. inl{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})}; x. inr{it}}

(* A let whose bound term is terminal steps to its body at the value the bound term returns. *)
interactive_rw step2_let_term :
   ('e1 in BTerm) --> (is_terminal{'e1} = btrue in bool) -->
   l2step{(e_let{'ty; 'e1; x. 'e2['x]}, 's)} <-->
   decide{retv{'e1}; v. inl{(subst{bind{x. 'e2['x]}; 'v}, 's)}; x. inr{it}}

(* The run, one step further (the iteration unrolled at n + 1). *)
interactive_rw iter2_succ :
   ('n in nat) -->
   l2iter{'n +@ 1; 'c} <--> decide{l2iter{'n; 'c}; c1. ifthenelse{is_terminal{fst{'c1}}; inl{'c1}; l2step{'c1}}; x. inr{it}}

(* Inverting a decide whose right branch is inr: the scrutinee is inl, named, and the left branch is the result. *)
interactive decide_inl_inv 'x 'R bind{a. 'F['a]} :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   [wf] sequent { <H>; a: BTerm{0} * Store >- 'F['a] in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{'x; a. 'F['a]; b. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; a: BTerm{0} * Store; 'x = inl{'a} in (BTerm{0} * Store) + unit;
      'F['a] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* THE DECOMPOSITION: an n-step run of a let is either the lifted n-step run of its bound term, or a run of the bound
 * term to a terminal, the let's step at that terminal, and a run from there. *)
interactive let_iter :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   sequent { <H> >- l2iter{'n; (e_let{'ty; 'e1; x. 'e2['x]}, 's)} = inl{'c} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >-
      (exst c1: BTerm{0} * Store. (l2iter{'n; ('e1, 's)} = inl{'c1} in (BTerm{0} * Store) + unit &
         'c = (e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1}) in BTerm{0} * Store)) or
      (exst c1: BTerm{0} * Store. exst c2: BTerm{0} * Store. (reach{('e1, 's); 'c1} & is_terminal{fst{'c1}} = btrue in bool &
         l2step{(e_let{'ty; fst{'c1}; x. 'e2['x]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit & reach{'c2; 'c})) }
