(*
 * O95 VIR L4, the MetaPRL arm: the ERASURE rules (DECLARATIONS-L4 F13; vir's (A) ruling 2026-11-08 07:25, condition 2).
 * inputs section 2's own test for an invariant beside newlock: "erasing it changes no step".  Arm (A) records newlock's
 * index in the third column of the lock table, so the test is proved of that column:
 *    setinv{sk; i}   the same (s, k) with the index column replaced by i
 *    cfgE{c}         a configuration with its index column DROPPED (BTerm{0} * (Store * (Heap * Heap)))
 *    l4succ_erase    every two tables that differ only in the index column have the SAME successor list once
 *                    the column is dropped
 *    fault4_erase    and the same fault verdict
 *    lockop_index_erase   the index ARGUMENT: two newlocks that differ only in it have the same result, column dropped
 * The red control (tools l4/MUTANT-erase.txt): a step that READS the column (acquire blocks unless the lock's
 * index is 0) leaves effstep4_erase, hence l4succ_erase, unprovable.
 *)
extends Virl4_tot

open Basic_tactics
open Itt_bool
open Itt_union
open Itt_list
open Itt_equal
open Itt_struct2
open Itt_squiggle

define unfold_setinv : setinv{'sk; 'i} <--> (fst{'sk}, (fst{snd{'sk}}, (fst{snd{snd{'sk}}}, 'i)))
define unfold_lkE : lkE{'k} <--> (fst{'k}, fst{snd{'k}})
define unfold_skE : skE{'sk} <--> (fst{'sk}, lkE{snd{'sk}})
define unfold_cfgE : cfgE{'c} <--> (fst{'c}, skE{snd{'c}})
define unfold_CfgE : CfgE <--> BTerm{0} * (Store * (Heap * Heap))

interactive_rw lmap_nil {| reduce |} : lmap{nil; c. 'F['c]} <--> nil
interactive_rw lmap_cons {| reduce |} : lmap{'h :: 't; c. 'F['c]} <--> 'F['h] :: lmap{'t; c. 'F['c]}

(* The rewrite kit: pushing a map or a case through a case, each conditional on the scrutinee's type. *)
interactive_rw lmap_decide_c 'A 'B :
   ('X in 'A + 'B) -->
   lmap{decide{'X; u. 'P['u]; v. 'Q['v]}; c. 'F['c]} <--> decide{'X; u. lmap{'P['u]; c. 'F['c]}; v. lmap{'Q['v]; c. 'F['c]}}

interactive_rw decide_decide4_c 'A 'B :
   ('X in 'A + 'B) -->
   decide{decide{'X; u. 'P['u]; v. 'Q['v]}; a. 'R['a]; b. 'S['b]} <-->
   decide{'X; u. decide{'P['u]; a. 'R['a]; b. 'S['b]}; v. decide{'Q['v]; a. 'R['a]; b. 'S['b]}}

interactive_rw lmap_ite_c :
   ('b in bool) -->
   lmap{ifthenelse{'b; 'x; 'y}; c. 'F['c]} <--> ifthenelse{'b; lmap{'x; c. 'F['c]}; lmap{'y; c. 'F['c]}}

interactive_rw lmap_append_c 'A :
   ('l in list{'A}) -->
   lmap{append{'l; 'm}; c. 'F['c]} <--> append{lmap{'l; c. 'F['c]}; lmap{'m; c. 'F['c]}}

interactive_rw lmap_lmap_c 'A :
   ('l in list{'A}) -->
   lmap{lmap{'l; c. 'G['c]}; c. 'F['c]} <--> lmap{'l; c. 'F['G['c]]}


(* Well-formedness. *)
interactive cfgE_type {| intro [] |} : sequent { <H> >- CfgE Type }

interactive setinv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- setinv{'sk; 'i} in Store * Locks }

interactive skE_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- skE{'sk} in Store * (Heap * Heap) }

interactive cfgE_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- cfgE{'c} in CfgE }


interactive sk_base_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- fst{snd{'sk}} in Heap }

interactive sk_held_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- fst{snd{snd{'sk}}} in Heap }

interactive sk_inv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- snd{snd{snd{'sk}}} in Heap }

(* E1: one effect, on two tables that differ only in the index column, has the same result with the column dropped. *)
interactive effstep4_erase :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- decide{effstep4{'o; 'vs; 'sk}; r. inl{cfgE{'r}}; x. inr{it}} =
                    decide{effstep4{'o; 'vs; setinv{'sk; 'i}}; r. inl{cfgE{'r}}; x. inr{it}} in CfgE + unit }


(* The pieces of fault4 and l4succ that see the table: blocks4 reads only the held column; join4 carries the table. *)
interactive blocks4_erase :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- blocks4{'o; 'vs; snd{'sk}} = blocks4{'o; 'vs; snd{setinv{'sk; 'i}}} in bool }

interactive join4_erase :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- lmap{join4{'e1; 'e2; 'b; 'sk}; c. cfgE{'c}} = lmap{join4{'e1; 'e2; 'b; setinv{'sk; 'i}}; c. cfgE{'c}} in list{CfgE} }

interactive join4_nil_erase :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- bdepth{'b} = 2 in nat } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- is_nil{join4{'e1; 'e2; 'b; 'sk}} = is_nil{join4{'e1; 'e2; 'b; setinv{'sk; 'i}}} in bool }

(* E2 for faults: two tables that differ only in the index column give the same fault verdict. *)
interactive fault40_erase_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all sk: Store * Locks. all i: Heap. fault4{('t, 'sk)} = fault4{('t, setinv{'sk; 'i})} in bool }

interactive fault4_erase :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- fault4{('e, 'sk)} = fault4{('e, setinv{'sk; 'i})} in bool }



(* For the congruence cases: an erased successor list is a list of CfgE, and list{CfgE} is sqsimple (an equation of
   erased lists is a squiggle, which substitutes with no well-formedness obligation). *)
interactive lmapE_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{Cfg4} } -->
   sequent { <H> >- lmap{'l; c. cfgE{'c}} in list{CfgE} }

interactive cfgE_list_sq :
   [wf] sequent { <H> >- 'x in list{CfgE} } -->
   sequent { <H> >- 'x = 'y in list{CfgE} } -->
   sequent { <H> >- 'x ~ 'y }

(* E2 for steps: two tables that differ only in the index column give the same successor list, the column dropped. *)
interactive l4succ0_erase_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all sk: Store * Locks. all i: Heap.
      lmap{l4succ{('t, 'sk)}; c. cfgE{'c}} = lmap{l4succ{('t, setinv{'sk; 'i})}; c. cfgE{'c}} in list{CfgE} }

interactive l4succ_erase :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'i in Heap } -->
   sequent { <H> >- lmap{l4succ{('e, 'sk)}; c. cfgE{'c}} = lmap{l4succ{('e, setinv{'sk; 'i})}; c. cfgE{'c}} in list{CfgE} }


(* The index ARGUMENT: two newlocks that differ only in it have the same result, the index column dropped. *)
interactive lockop_index_erase :
   [wf] sequent { <H> >- 'c in BTerm{0} } -->
   [wf] sequent { <H> >- 'j1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'j2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- decide{lockop{newlock_op; 'c :: 'j1 :: nil; 's; 'k}; r. inl{cfgE{'r}}; x. inr{it}} =
                    decide{lockop{newlock_op; 'c :: 'j2 :: nil; 's; 'k}; r. inl{cfgE{'r}}; x. inr{it}} in CfgE + unit }

(* The lock-step case split: the first decide / ifthenelse / list_ind in the conclusion whose scrutinee is free of
   bound variables is generalized (genT: no well-formedness of the goal is asked) and split; every occurrence is
   split at once, so a goal whose two sides share their scrutinees is split on both sides together.  The scrutinee's
   type is tried from a list, each try guarded by completeT on its membership goal. *)
let split_types = [ << int + unit >>; << (BTerm{0} * Store) + unit >>; << BTerm{0} + unit >>;
                    << list{BTerm{0}} + unit >>; << (BTerm{0} * (Store * Locks)) + unit >> ]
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
