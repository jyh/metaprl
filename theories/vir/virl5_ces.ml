(*
 * O95 VIR L5, the MetaPRL arm: CE, the STEP half (DECLARATIONS-L5 G4): on a closed L2Run term, ⟶₅ is ⟶₂ (l5step ~ l2step),
 * so reachability, faults and terminals agree.  The method is L4's virl4_cons (F16), its L2-only lemmas COPIED (A4): l2step_mkb,
 * lcompat_itt, compat_len, let0_wf.  The induction motive is an EQUALITY in L2's configuration type (a squiggle is not a
 * motive here: its Type goal asks for the squiggle itself); ce5_step turns it into a squiggle by L2's cfg_sq.
 * l5step_mkb_l2 keeps a refuted call1 level where L4's l4succ_mkb had par, and the motive keeps a unit where L4 had its lock
 * table: L4's case tree then applies at L4's hypothesis numbers.
 *)
extends Virl5_step
extends Virl5_ceq
extends Virl2_rules

open Basic_tactics
open Itt_bool
open Itt_union
open Itt_list
open Itt_equal
open Itt_struct2
open Itt_squiggle

(* hd / nth (virl4_tri's t_hd_nth, t_nth_tl, copied, A4). *)
interactive_rw t_hd_nth : hd{'l} <--> nth{'l; 0}
interactive_rw t_nth_tl : ('i in nat) --> nth{tl{'l}; 'i} <--> nth{'l; 'i +@ 1}

(* virl4_erase's case-split tactics, copied (A4), its L4 Locks type dropped. *)
(* The lock-step case split: the first decide / ifthenelse / list_ind in the conclusion whose scrutinee is free of
   bound variables is generalized (genT: no well-formedness of the goal is asked) and split; every occurrence is
   split at once, so a goal whose two sides share their scrutinees is split on both sides together.  The scrutinee's
   type is tried from a list, each try guarded by completeT on its membership goal. *)
let split_types = [ << int + unit >>; << (BTerm{0} * Store) + unit >>; << BTerm{0} + unit >>;
                    << list{BTerm{0}} + unit >> ]
let list_type = << list{BTerm{0}} >>
let ite_opname = opname_of_term << ifthenelse{'a; 'b; 'c} >>
let is_ite t = Opname.eq (opname_of_term t) ite_opname
let ite_cond t = List.hd (subterms_of_term t)
let is_bconst t = alpha_equal t btrue_term || alpha_equal t << bfalse >>
let splittable t vars =
   let ok x = not (SymbolSet.intersectp vars (free_vars_set x)) in
   (is_decide_term t && (let x, _, _, _, _ = dest_decide t in ok x && not (is_inl_term x) && not (is_inr_term x)))
   || (is_ite t && (let b = ite_cond t in ok b && not (is_bconst b)))
   || (is_list_ind_term t && (let l, _, _, _, _, _ = dest_list_ind t in ok l && not (is_nil_term l) && not (is_cons_term l)))

let hyp_of_var p v = Sequent.get_decl_number p v

(* Descend into a scrutinee that is itself splittable, so the innermost case is split first. *)
let rec pick t =
   let x = if is_ite t then ite_cond t else if is_decide_term t then (let x, _, _, _, _ = dest_decide t in x)
      else (let l, _, _, _, _, _ = dest_list_ind t in l) in
   match find_subterm x splittable with
      a :: _ -> pick (term_subterm x a)
    | [] -> t

let splitOneT closer = funT (fun p ->
   let c = Sequent.concl p in
   match find_subterm c splittable with
      [] -> raise (RefineError ("splitOneT", StringError "nothing to split"))
    | addr :: _ ->
         let t = pick (term_subterm c addr) in
         if is_ite t then
            let b = ite_cond t in
               splitBoolT b 0 thenLT [completeT closer; rw reduceC 0; rw reduceC 0]
         else if is_decide_term t then
            let x, _, _, _, _ = dest_decide t in
               firstT (List.map (fun ty ->
                  genT (mk_equal_term ty x x) thenLT [completeT closer; dT (-1) thenT rw reduceC 0]) split_types)
         else
            let l, _, _, _, _, _ = dest_list_ind t in
               if is_var_term l then dT (hyp_of_var p (dest_var l)) thenT rw reduceC 0
               else genT (mk_equal_term list_type l l) thenLT [completeT closer; dT (-1) thenT rw reduceC 0])

let splitAllT closer = repeatT (splitOneT closer)

(* Substitute by the squiggle in hypothesis i (left side replaced by right) in the conclusion; no wf is asked. *)
let sqHypSubstT i = funT (fun p -> sqSubstT (Sequent.nth_hyp p i) 0 thenT tryT (nthHypT i))

(* Split every hypothesis that is a variable of a product type (a leaf's projections then reduce). *)
let rec prodHypsF () = funT (fun p ->
   let n = Sequent.hyp_count p in
   let isp h = Itt_dprod.is_prod_term h || Itt_dprod.is_dprod_term h in
   let rec find i = if i > n then None else
      (match (try Some (Sequent.nth_hyp p i) with _ -> None) with
          Some h when isp h -> Some i
        | _ -> find (i + 1)) in
   match find 1 with
      Some i -> dT i thenT tryT (rw reduceC 0) thenT prodHypsF ()
    | None -> idT)
let prodHypsT = prodHypsF ()

(* No operator of L2Run is an L5 abstraction (aeval5's test) or a call (l5step's first two tests). *)
interactive l2run_not_l5abs :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- bor{is_same_op{'op; lam1_op}; bor{is_same_op{'op; lam2_op}; bor{is_same_op{'op; fix1_op}; is_same_op{'op; fix2_op}}}} = bfalse in bool }

interactive l2run_not_call1 :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; call1_op} = bfalse in bool }

interactive l2run_not_call2 :
   [wf] sequent { <H> >- 'op in SubOp{l2run_ops} } -->
   sequent { <H> >- is_same_op{'op; call2_op} = bfalse in bool }

(* aeval5 is aeval2 on L2Run. *)
interactive aeval5_l2 :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- aeval5{'t} ~ aeval2{'t} }

(* Copied from virl4_cons (A4). *)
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

interactive lcompat_itt :
   sequent { <H> >- Virl1_hoas_lang!compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- Itt_hoas_bterm!compatible_shapes{'d; 'sh; 'st} }

interactive compat_len :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{int} } -->
   sequent { <H> >- all st: list{BTerm}. (compatible_shapes{'d; 'sh; 'st} => length{'st} = length{'sh} in int) }

interactive let0_wf :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- 0 +@ 1 = bdepth{'b} in int } -->
   sequent { <H> >- mk_term{let_op; 'a :: 'e :: 'b :: nil} in BTerm{0} }

(* An is_same_op fact as an operator equality (virl4_tri's same_op_e, copied, A4). *)
interactive same_op_e 'H :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'X in Operator } -->
   [main] sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]>; 'o = 'X in Operator >- 'C['q] } -->
   sequent { <H>; q: "assert"{is_same_op{'o; 'X}}; <J['q]> >- 'C['q] }

(* ⟶₅ one level at an L2Run constructor (its recursive call left as l5step). *)
interactive_rw l5step_mkb_l2 :
   ('d in nat) --> ('op in Operator) --> ('op in listmem_set{l2run_ops; Operator}) --> ('st in list{BTerm}) -->
   compatible_shapes{'d; shape{'op}; 'st} -->
   l5step{(mk_bterm{'d; 'op; 'st}, 'sg)} <-->
      ifthenelse{is_same_op{'op; let_op};
         dest_bterm{hd{tl{'st}}; l1, r1. inr{it}; d1, op1, st1.
            ifthenelse{is_same_op{'op1; ret_op};
               decide{aeval5{hd{'st1}}; v. inl{(subst{hd{tl{tl{'st}}}; 'v}, 'sg)}; x. inr{it}};
               decide{l5step{(hd{tl{'st}}, 'sg)}; c1.
                  inl{(mk_term{let_op; hd{'st} :: fst{'c1} :: hd{tl{tl{'st}}} :: nil}, snd{'c1})}; x. inr{it}}}};
      ifthenelse{is_same_op{'op; call1_op}; inr{it};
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
      inr{it}}}}}}

(* CE, the step half (G4). The motive quantifies the store inside (for the let case's recursive call) and a unit (L4's slot). *)
interactive ce5_step_aux :
   [wf] sequent { <H> >- 't in L2Run } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. all k: unit. l5step{('t, 's)} = l2step{('t, 's)} in (BTerm{0} * Store) + unit }

interactive ce5_step :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in L2Run } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l5step{('e, 's)} ~ l2step{('e, 's)} }
