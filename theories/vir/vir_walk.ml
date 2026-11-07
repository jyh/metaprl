(*
 * O95 VIR, the MetaPRL arm's TOOLING (amend-22 D4: tactic-building time is its own ledger line and is never counted in C5).
 * A generator that emits proof text addresses hypotheses by NUMBER, and most of the arm's recorded traps are that
 * bookkeeping (hyp numbers move under hypSubstT, dT, thinT, copies). These tactics address a hypothesis by its TERM:
 *   atHypT << t >> tac   runs tac i at the LAST hypothesis i alpha-equal to t (fails if there is none);
 *   rwHypT << a ~ b >> h  rewrites hyp h (0 = the goal) by the squiggle hypothesis a ~ b, wherever it is.
 * And the GRAMMAR WALK (the 11-06 measurement: 18 of the 37 proofs over his ~100 applications are walks):
 *   (Rule tactics are not ML values outside their module, so the rules these use are ARGUMENTS, passed by name from the
 *   toplevel the way onSomeHypT takes nthHypT; the generators macro the argument lists.)
 *   walkT bterm_induction unf << f{'t<||>; ..} >> closer   on a goal  <H>; t: BTerm >- P['t]  (after genAssumT): bterm induction; the
 *      variable case unrolls f (unf, reduce_fix, reduce) and tries closer; the node case unrolls f and folds the recursive
 *      calls back to f, then LEAVES the node goal (the caller splits it per operator).
 *   kidsIHT (op_kids << 'bdepth >> << 'op >> << X >>) [hd_nth_sq; hd_tl_nth_sq; hd_tl_tl_nth_sq; hd_tl3_nth_sq] index_mem closer rd << X >>
 *      (the toplevel takes only int -> tactic as a function argument: op_kids comes PRE-APPLIED, and the IH is
 *      instantiated through all_list's elim resource, withT << j >> (dT ih), so all_list_elim is not an argument). In a node branch carrying assert is_same_op{'op; X} (bterm_induction's names
 *      bdepth, op, subterms): asserts X's arity by op_kids (reduced by rd), then instantiates the IH all_list at every kid, each as a
 *      hypothesis on the kid's hd/tl form. Kids past the arity are skipped (their index bound fails under tryT).
 *)
extends Itt_hoas_bterm

open Basic_tactics
open Itt_squiggle
open Itt_bool
open Itt_int_base
open Itt_dfun
open Itt_struct

let find_hyp name t p =
   let rec find i =
      if i = 0 then
         raise (RefineError (name, StringTermError ("no hypothesis is alpha-equal to", t)))
      else
         match Sequent.nth_hyp p i with
            h when alpha_equal h t -> i
          | _ -> find (pred i)
            | exception _ -> find (pred i)
   in
      find (Sequent.hyp_count p)

let find_pred name what pred p =
   let rec find i =
      if i = 0 then
         raise (RefineError (name, StringError ("no hypothesis is " ^ what)))
      else
         match Sequent.nth_hyp p i with
            h when pred h -> i
          | _ -> find (pred_i i)
          | exception _ -> find (pred_i i)
   and pred_i i = i - 1 in
      find (Sequent.hyp_count p)

let atHypT t tac = funT (fun p -> tac (find_hyp "atHypT" t p))

let rwHypT t h = funT (fun p -> rw (higherC (hypC (find_hyp "rwHypT" t p))) h)

let walkT bterm_induction unf fold closer =
   let unroll = higherC unf thenC higherC reduce_fix thenC reduceC in
      bterm_induction (-1) thenLT
         [rw unroll 0 thenT tryT (completeT closer);
          (rw unroll 0 thenAT tryT closer) thenMT rw (higherC (makeFoldC fold unf)) 0]

let all_list_opname = opname_of_term << all_list{'l; x. 'P['x]} >>
let is_same_op_opname = opname_of_term << is_same_op{'a; 'b} >>

(* In compiled ML a quotation's free 'x is not the hypothesis variable x, so every template is written UNDER BINDERS
   (where 'x is the bound first-order variable), stripped, and instantiated by subst1. *)
let v_subterms = Lm_symbol.add "subterms"
let strip1 t = dest_dep1_any_term t
let inst_subterms t = let v, body = strip1 t in subst1 body v (mk_var_term v_subterms)
let nth_sq = Array.map inst_subterms
   [| << lambda{subterms. nth{'subterms; 0} ~ hd{'subterms}} >>;
      << lambda{subterms. nth{'subterms; 1} ~ hd{tl{'subterms}}} >>;
      << lambda{subterms. nth{'subterms; 2} ~ hd{tl{tl{'subterms}}}} >>;
      << lambda{subterms. nth{'subterms; 3} ~ hd{tl{tl{tl{'subterms}}}}} >> |]
let len_of x =
   let v, b = strip1 << lambda{X. lambda{subterms. length{shape{'X}} = length{'subterms} in int}} >> in
      inst_subterms (subst1 b v x)
let is_var_named name t = is_var_term t && Lm_symbol.to_string (dest_var t) = name

let kidsIHT op_kids nth_tacs index_mem closer rd x = funT (fun p ->
   (* two theories each define a compatible_shapes (Itt_hoas_bterm's and the vir port's): match by the opname's NAME *)
   let compat = find_pred "kidsIHT" "compatible_shapes{bdepth; shape{op}; subterms}" (fun h ->
      List.mem "compatible_shapes" (Opname.dest_opname (opname_of_term h)) &&
      (match subterms_of_term h with [_; _; st] -> is_var_named "subterms" st | _ -> false)) p in
   let same = find_pred "kidsIHT" "assert is_same_op{op; X}" (fun h ->
      is_assert_term h &&
      (let s = dest_assert h in Opname.eq (opname_of_term s) is_same_op_opname && alpha_equal (snd (two_subterms s)) x)) p in
   let ih = find_pred "kidsIHT" "an all_list (the IH)" (fun h -> Opname.eq (opname_of_term h) all_list_opname) p in
   let len = len_of x in
   let inst j sqT =
      let sq = nth_sq.(j) in
         tryT (withT (mk_number_term (Lm_num.num_of_int j)) (dT ih) thenLT
            [closer; index_mem thenT closer; sqSubstT sq (-1) thenAT (sqSymT thenT sqT thenT closer)])
   in
      (assertT len thenAT (op_kids thenT closer thenT tryT (nthHypT compat) thenT tryT (nthHypT same)))
      thenMT (rw rd (-1) thenAT closer)
      thenMT List.fold_left (fun t (j, sqT) -> t thenMT inst j sqT) idT
                (List.mapi (fun j t -> j, t) (List.filteri (fun j _ -> j < Array.length nth_sq) nth_tacs)))

(* Debug (tooling line): fail with each hypothesis's opname components and subterm count. *)
let showHypsT = funT (fun p ->
   let n = Sequent.hyp_count p in
   let rec go i acc =
      if i > n then acc else
      let s = match Sequent.nth_hyp p i with
         h -> string_of_int i ^ ":" ^ String.concat "." (Opname.dest_opname (opname_of_term h)) ^ "/" ^ string_of_int (List.length (subterms_of_term h))
       | exception _ -> string_of_int i ^ ":ctx" in
      go (i + 1) (acc ^ " " ^ s)
   in raise (RefineError ("showHypsT", StringError (go 1 ""))))
