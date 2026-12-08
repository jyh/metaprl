doc <:doc<
   @module[Itt_hoas_sequent_term_wf]

   Additional rewrites and rules used for proving well-formedness
   of sequent terms.

   @begin[license]
   Copyright (C) 2005-2006 Mojave Group, Caltech

   This program is free software; you can redistribute it and/or
   modify it under the terms of the GNU General Public License
   as published by the Free Software Foundation; either version 2
   of the License, or (at your option) any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program; if not, write to the Free Software
   Foundation, Inc., 675 Mass Ave, Cambridge, MA 02139, USA.

   Author: Jason Hickey @email{jyh@cs.caltech.edu}
   @end[license]

   @parents
>>
extends Itt_hoas_sequent_term
extends Itt_hoas_normalize
extends Itt_hoas_bterm_wf
extends Itt_hoas_relax
extends Itt_hoas_sequent_bterm

doc docoff

open Lm_printf

open Basic_tactics

open Itt_list2
open Itt_equal
open Itt_struct
open Itt_squiggle
open Itt_vec_list1
open Itt_hoas_bterm
open Itt_hoas_vbind
open Itt_hoas_vector
open Itt_hoas_debruijn
open Itt_hoas_bterm_wf

(************************************************************************
 * Length reductions.
 *)
interactive_rw reduce_length_vlist_single {| reduce |} : <:xrewrite<
   length{vlist{| A |}}
   <-->
   1
>>

interactive_rw reduce_length_vlist_context 'J : <:xrewrite<
   length{vlist{| <J>; <K> |}}
   <-->
   length{vlist{| <J> |}} +@ length{hyp_context{| <J> >- hyplist{| <K> |} |}}
>>

interactive_rw reduce_length_vlist_hyp : <:xrewrite<
   length{vlist{| <J>; x: A |}}
   <-->
   length{vlist{| <J> |}} +@ 1
>>

let rec reduce_length_vlist_hyps len hyps =
   match hyps with
      h :: hyps ->
         let c =
            match h with
               Hypothesis _ ->
                  reduce_length_vlist_hyp
             | Context _ ->
                  reduce_length_vlist_context len
         in
            c thenC addrC [Subterm 1] (reduce_length_vlist_hyps (pred len) hyps)
    | [] ->
         idC

let reduce_length_vlist_aux t =
   let t = dest_length t in
   let hyps = (explode_sequent t).sequent_hyps in
   let len = SeqHyp.length hyps in
      if len = 0 then
         addrC [Subterm 1] reduce_vlist_nil
         thenC reduce_length_nil
      else if len = 1 then
         raise (RefineError ("reduce_length_vlist_aux", StringTermError ("already reduced", t)))
      else
         reduce_length_vlist_hyps len (List.rev (List.tl (SeqHyp.to_list hyps)))

let reduce_length_vlistC = termC reduce_length_vlist_aux

let resource reduce +=
   [<< length{vlist{| <J> |}} >>, wrap_reduce reduce_length_vlistC]

(************************************************************************
 * More squashing.
 *)
interactive_rw squash_hyp_context_bind 'J : <:xrewrite<
   length{hyp_context{| <J>; x: A; <K[x]> >- hyplist{| <L[x]> |} |}}
   <-->
   length{hyp_context{| <J>; x: A; <K[x]> >- hyplist{| <L[it]> |} |}}
>>

let squash_hyp_context_bind_aux t =
   let t = dest_length t in
   let hyps = (explode_sequent t).sequent_hyps in
   let convs, _ =
      List.fold_left (fun (convs, i) h ->
            let convs =
               match h with
                  Hypothesis _ ->
                     squash_hyp_context_bind i :: convs
                | Context _ ->
                     convs
            in
               convs, succ i) ([], 1) (SeqHyp.to_list hyps)
   in
      match convs with
         [] ->
            raise (RefineError ("squash_hyp_context_bind_aux", StringTermError ("already squashed", t)))
       | c :: cl ->
            let c =
               List.fold_left (fun c1 c2 ->
                     c2 thenC c1) c cl
            in
               progressC c

let squash_hyp_context_bindC = termC squash_hyp_context_bind_aux

let resource reduce +=
   [<< length{hyp_context{| <J> >- hyplist{| <K> |} |}} >>, wrap_reduce squash_hyp_context_bindC]

(************************************************************************
 * Vbinds.
 *)
interactive_rw length_hyplist_succ {| reduce |} : <:xrule<
   length{hyp_context{| <J> >- hyplist{| x: A; <K[x]> |} |}}
   <-->
   length{hyp_context{| <J> >- hyplist{| <K[it]> |} |}} +@ 1
>>

interactive_rw length_hyplist_right {| reduce |} : <:xrule<
   length{hyp_context{| <J> >- hyplist{| <K>; x: A |} |}}
   <-->
   length{hyp_context{| <J> >- hyplist{| <K> |} |}} +@ 1
>>

interactive_rw length_hypcontext_right {| reduce |} : <:xrule<
   length{hyp_context{| <J>; x: A >- hyplist{| <K[x]> |} |}}
   <-->
   length{hyp_context{| <J> >- hyplist{| <K[it]> |} |}}
>>

interactive_rw vbind_of_bind_trivial : <:xrule<
   bind{length{vlist{| <J> |}}; x. e}
   <-->
   vbind{| <J> >- e |}
>>

interactive_rw reduce_bindn_vbind_up : <:xrewrite<
   bind{length{vlist{| <J> |}} +@ 1; x. e[x]}
   <-->
   bind{x. bind{length{vlist{| <J> |}}; y. e[x :: y]}}
>>

interactive_rw length_hyplist_assoc : <:xrewrite<
   j in nat -->
   k in nat -->
   (length{hyp_context{| <J> >- hyplist{| <K> |} |}} +@ j) +@ k
   <-->
   length{hyp_context{| <J> >- hyplist{| <K> |} |}} +@ (j +@ k)
>>

interactive_rw length_vlist_zero : <:xrewrite<
   length{vlist{| <J> |}} +@ 0
   <-->
   length{vlist{| <J> |}}
>>

interactive_rw length_hyp_context_zero : <:xrewrite<
   length{hyp_context{| <J> >- hyplist{| <K> |} |}} +@ 0
   <-->
   length{hyp_context{| <J> >- hyplist{| <K> |} |}}
>>

interactive_rw split_vbind_trivial 'J : <:xrewrite<
   vbind{| <J>; <K> >- e<|J|> |}
   <-->
   vbind{| <J> >- bind{length{hyp_context{| <J> >- hyplist{| <K> |} |}}; x. e} |}
>>

interactive_rw reduce_vbind_var 'J : <:xrule<
   vbind{| <J>; x: A; <K[x]> >- 'x |}
   <-->
   var{length{vlist{| <J> |}}; length{hyp_context{| <J>; x: 'A >- hyplist{| <K[x]> |} |}}}
>>

let reduce_vbind_var_aux t =
   let { sequent_hyps = hyps;
         sequent_concl = concl
       } = explode_sequent t
   in
   let v = dest_var concl in
   let len = SeqHyp.length hyps in
   let rec search i =
      if i = len then
         (* XXX: reduceC does not fall back to less specific matches; have to do it manually *)
         squash_vbindC
      else
         match SeqHyp.get hyps i with
            Hypothesis (v', _) when Lm_symbol.eq v' v ->
               reduce_vbind_var (succ i)
          | Hypothesis _
          | Context _ ->
               search (succ i)
   in
      search 0

let reduce_vbind_varC = termC reduce_vbind_var_aux

let resource reduce +=
   [<< vbind{| <J> >- !x |} >>, wrap_reduce reduce_vbind_varC]

(************************************************************************
 * BTerm wf.
 *)

(*
 * Step cases.
 *)
interactive_rw vbind_eta_expand1 : <:xrewrite<
   vbind{| <J> >- bind{z. e} |}
   <-->
   bind{length{vlist{| <J> |}}; x. bind{z. substl{vbind{| <J> >- e |}; x}}}
>>

interactive_rw bindn_bind1_prefix : <:xrewrite<
   n in nat -->
   bind{n; x. bind{y. substl{e; x}}}
   <-->
   bind{n +@ 1; x. substl{e; nth_prefix{x; n}}}
>>

interactive_rw vbind_eta_expand2 : <:xrewrite<
   n in nat -->
   vbind{| <J> >- bind{n<||>; z. e} |}
   <-->
   bind{length{vlist{| <J> |}}; x. bind{n; z. substl{vbind{| <J> >- e |}; x}}}
>>

interactive vbind_bind1_wf {| intro |} : <:xrewrite<
   "wf" : <H> >- vbind{| <J> >- e |} in BTerm -->
   <H> >- vbind{| <J> >- bind{x. e} |} in BTerm
>>

interactive vbind_split_wf 'J : <:xrewrite<
   "wf" : <H> >- vbind{| <J> >- e |} in BTerm -->
   <H> >- vbind{| <J>; <K> >- e<|J,H|> |} in BTerm
>>

(*
 * Depth versions.
 *)
interactive vbind_bind1_wf2 {| intro |} : <:xrewrite<
   "wf" : <H> >- n in nat -->
   "wf" : <H> >- vbind{| <J> >- e |} in BTerm{n -@ 1} -->
   <H> >- vbind{| <J> >- bind{x. e} |} in BTerm{n}
>>

interactive vbind_split_wf2 'J : <:xrewrite<
   "wf" : <H> >- n in nat -->
   "wf" : <H> >- vbind{| <J> >- e |} in BTerm{n -@ length{hyp_context{| <J> >- hyplist{| <K> |} |}}} -->
   <H> >- vbind{| <J>; <K> >- e<|J,H|> |} in BTerm{n}
>>

(*
 * Depths.
 *)
interactive_rw reduce_bdepth_vbind_split 'J : <:xrewrite<
   vbind{| <J> >- e |} in BTerm -->
   bdepth{vbind{| <J>; <K> >- e<|J|> |}}
   <-->
   bdepth{vbind{| <J> >- e |}} +@ length{hyp_context{| <J> >- hyplist{| <K> |} |}}
>>

(*
 * Tactic.
 *)
let unused_tail t =
   let { sequent_hyps = hyps;
         sequent_concl = concl
       } = explode_sequent t
   in

   (* Figure out which hyps are included in the concl *)
   let vars = all_vars concl in
   let rec search i hyps =
      match hyps with
         h :: hyps ->
            (match h with
                Hypothesis (x, _)
              | Context (x, _, _) ->
                   if SymbolSet.mem vars x then
                      i
                   else
                      search (succ i) hyps)
       | [] ->
            i
   in
   let i = search 0 (List.rev (SeqHyp.to_list hyps)) in
      if i = 0 then
         raise (RefineError ("Itt_hoas_sequent_term_wf.unused_tail", StringTermError ("sequent is fully dependent", t)));
      SeqHyp.length hyps - i + 1

(*
 * Substitution under a vector binding: a body instantiated at terms is the
 * body bound by one more hypothesis per term, each binding then replaced
 * by its term under the same binders.  The instance is an argument, so the
 * redex compiles.
 *)
interactive_rw vbind_subst1 Perv!bind{x. 'e['x]} 'v : <:xrewrite<
   vbind{| <J> >- e[v] |}
   <-->
   bind{length{vlist{| <J> |}}; y. substl{substl{vbind{| <J>; x: "it" >- e[x] |}; y}; [substl{vbind{| <J> >- v |}; y}]}}
>>

interactive_rw vbind_subst2 Perv!bind{x1. Perv!bind{x2. 'e['x1; 'x2]}} 'v1 'v2 : <:xrewrite<
   vbind{| <J> >- e[v1; v2] |}
   <-->
   bind{length{vlist{| <J> |}}; y. substl{substl{substl{vbind{| <J>; x1: "it"; x2: "it" >- e[x1; x2] |}; y}; [substl{vbind{| <J> >- v1 |}; y}]}; [substl{vbind{| <J> >- v2 |}; y}]}}
>>

(*
 * A substitution under a vector binding, by a list that does not depend
 * on its binders, is the binding substituted by its own variables first.
 * The reverse form splits the binding at the list's
 * binders.
 *)
interactive_rw vbind_substl_append : <:xrewrite<
   vbind{| <J> >- substl{e; l<||>} |}
   <-->
   bind{length{vlist{| <J> |}}; d. substl{vbind{| <J> >- e |}; append{d; l}}}
>>

interactive_rw vbind_substl_append_rev0 : <:xrewrite<
   bind{length{vlist{| <J> |}}; d. substl{vbind{| <J> >- e |}; append{d; l<||>}}}
   <-->
   vbind{| <J> >- substl{e; l} |}
>>

interactive_rw vbind_substl_append_rev : <:xrewrite<
   bind{length{vlist{| <J> |}}; d. substl{vbind{| <J>; <K> >- e |}; append{d; l<||>}}}
   <-->
   vbind{| <J> >- substl{vbind{| <K> >- e |}; l} |}
>>

(*
 * Hypotheses that do not depend on a context have as many entries listed
 * under it as on their own.
 *)
interactive_rw length_hyp_context_vlist : <:xrewrite<
   length{hyp_context{| <L> >- hyplist{| <K<||> > |} |}}
   <-->
   length{vlist{| <K> |}}
>>

(*
 * vbind_swap below with the later context's length counted on its own.
 *)
interactive_rw vbind_swap_vlist 'K : <:xrewrite<
   vbind{| <K>; <L<||> > >- e<|K,L|> |}
   <-->
   bind{length{vlist{| <K> |}}; d. bind{length{vlist{| <L> |}}; g. substl{vbind{| <L>; <K<||> > >- e |}; append{g; d}}}}
>>

(*
 * Two blocks of binders in the other order: the conclusion
 * of a reflected sequent's step term binds its later context <K> before
 * the earlier context <L>; it is the binding in the natural order with
 * its variables substituted.
 *)
interactive_rw vbind_swap 'K : <:xrewrite<
   vbind{| <K>; <L<||> > >- e<|K,L|> |}
   <-->
   bind{length{hyp_context{| <L> >- hyplist{| <K<||> > |} |}}; d. bind{length{vlist{| <L> |}}; g. substl{vbind{| <L>; <K<||> > >- e |}; append{g; d}}}}
>>

(*
 * The swapped binding substituted back: a term bound with the
 * later block of m variables first, substituted at the later block j and at
 * the earlier block h written as its first g variables and its last one, is
 * the term bound in the natural order.  sws_body is the identity at lists of
 * known length (list_of_fun forms, so each premise is about numbers only);
 * reduce_bind_swap_snoc is the same under the two binders.
 *)
interactive_rw sws_body : <:xrewrite<
   g in nat -->
   m in nat -->
   substl{bind{m +@ (g +@ 1); d. substl{e; append{nth_suffix{d; m}; nth_prefix{d; m}}}};
          append{append{list_of_fun{i. nth{j; i}; m}; nth_prefix{list_of_fun{i. nth{h; i}; g +@ 1}; g}};
                 [lof_nth{list_of_fun{i. nth{h; i}; g +@ 1}; g}]}}
   <-->
   substl{e; append{list_of_fun{i. nth{h; i}; g +@ 1}; list_of_fun{i. nth{j; i}; m}}}
>>

interactive_rw reduce_bind_swap_snoc : <:xrewrite<
   g in nat -->
   m in nat -->
   bind{g +@ 1; h. bind{m; j. substl{bind{m +@ (g +@ 1); d. substl{e; append{nth_suffix{d; m}; nth_prefix{d; m}}}};
                                    append{append{j; nth_prefix{h; g}}; [lof_nth{h; g}]}}}}
   <-->
   bind{g +@ 1 +@ m; l. substl{e; l}}
>>

(*
 * The same for the step's conclusion side (the new hypothesis bound first):
 * the earlier block h (g variables) and the later block l (one more, then
 * m), the later context substituted from l's suffix, then h, then l's head.
 *)
interactive_rw sws2_body : <:xrewrite<
   g in nat -->
   m in nat -->
   substl{bind{m +@ (g +@ 1); d. substl{e; append{nth_suffix{d; m}; nth_prefix{d; m}}}};
          append{append{nth_suffix{list_of_fun{i. nth{l; i}; 1 +@ m}; 1}; list_of_fun{i. nth{h; i}; g}};
                 [lof_nth_prefix{i1. lof_nth{list_of_fun{i. nth{l; i}; 1 +@ m}; i1}; 0; 1 +@ m; 1}]}}
   <-->
   substl{e; append{list_of_fun{i. nth{h; i}; g}; list_of_fun{i. nth{l; i}; 1 +@ m}}}
>>

(*
 * vbind_sequent_bterm_hyp_context with an inner context L in the context
 * list (the step's conclusion side, after its new hypothesis is split off).
 *)
interactive_rw vbind_sequent_bterm_hyp_context2 : <:xrewrite<
   d in nat -->
   vbind{| <K> >- sequent_bterm{d<||>; hyp_context{| <L<||> > >- hyplist{| <J> |} |}; C} |}
   <-->
   sequent_bterm{d +@ length{vlist{| <K> |}}; hyp_context{| <K>; <L<||> > >- hyplist{| <J> |} |}; vbind{| <K> >- C |}}
>>

interactive_rw reduce_bind_swap_cons : <:xrewrite<
   g in nat -->
   m in nat -->
   bind{g; h. bind{1 +@ m; l. substl{bind{m +@ (g +@ 1); d. substl{e; append{nth_suffix{d; m}; nth_prefix{d; m}}}};
                                      append{append{nth_suffix{l; 1}; h}; [lof_nth_prefix{i1. lof_nth{l; i1}; 0; 1 +@ m; 1}]}}}}
   <-->
   bind{g +@ (1 +@ m); v. substl{e; v}}
>>

(*
 * A two-binder subterm (the body of a fix, as reflection writes it in a fixpoint
 * application rule: bind{2; l. e[hd{nth_prefix{l; 1}}; hd{nth_suffix{l; 1}}]}) is
 * its body bound by two more hypotheses; the two projections then reduce.
 *)
interactive_rw coalesce_vbind_bind2 : <:xrewrite<
   vbind{| <J> >- bind{2; l. e[l]} |}
   <-->
   vbind{| <J>; x1: "it"; x2: "it" >- e[[x1; x2]] |}
>>

interactive_rw hd_nth_prefix_two : <:xrewrite<
   hd{nth_prefix{[a; b]; 1}}
   <-->
   a
>>

interactive_rw hd_nth_suffix_two : <:xrewrite<
   hd{nth_suffix{[a; b]; 1}}
   <-->
   b
>>

(*
 * A three-subterm operator term of depth n, substituted at the n bound
 * variables, as the first of two terms substituted into e (the fix of a fixpoint
 * application rule): the substitution moves into the subterms, and the third
 * subterm, two bindings deeper, is written the way a reflected rule writes
 * a two-binder body.  The conditions name no bound variable, so the
 * rewrite applies under the binder y.
 *)
interactive_rw bind_substl2_mk_bterm3 : <:xrewrite<
   n in nat -->
   s1 in BTerm{n} -->
   s2 in BTerm{n} -->
   s3 in BTerm{n +@ 2} -->
   bind{n; y. substl{substl{substl{e; y}; [substl{mk_bterm{n; op; [s1; s2; s3]}; y}]}; [w[y]]}}
   <-->
   bind{n; y. substl{substl{substl{e; y}; [mk_bterm{0; op; [substl{s1; y}; substl{s2; y}; bind{2; l. substl{substl{substl{s3; y}; [hd{nth_prefix{l; 1}}]}; [hd{nth_suffix{l; 1}}]}}]}]}; [w[y]]}}
>>

(*
 * The conversion applies to vbind{| <J> >- e[a] |} and vbind{| <J> >- e[a1; a2] |}
 * when some argument is not a variable, and fails otherwise.
 *)
let var_x1 = Lm_symbol.add "x1"
let var_x2 = Lm_symbol.add "x2"

let vbind_subst_conv t =
   let _, c = dest_vbind_term t in
   let () =
      if not (is_so_var_term c) then
         raise (RefineError ("Itt_hoas_sequent_term_wf.vbind_subst", StringTermError ("not a second-order instance", c)))
   in
   let v, cvars, args = dest_so_var c in
   let () =
      if List.for_all is_var_term args then
         raise (RefineError ("Itt_hoas_sequent_term_wf.vbind_subst", StringTermError ("every argument is a variable", c)))
   in
   let fv = free_vars_set c in
      match args with
         [a] ->
            let x = maybe_new_var_set var_x1 fv in
            let e = mk_bind1_term x (mk_so_var_term v cvars [mk_var_term x]) in
               vbind_subst1 e a
       | [a1; a2] ->
            let x1 = maybe_new_var_set var_x1 fv in
            let x2 = maybe_new_var_set var_x2 (SymbolSet.add fv x1) in
            let e = mk_bind1_term x1 (mk_bind1_term x2 (mk_so_var_term v cvars [mk_var_term x1; mk_var_term x2])) in
               vbind_subst2 e a1 a2
       | _ ->
            raise (RefineError ("Itt_hoas_sequent_term_wf.vbind_subst", StringTermError ("not one or two arguments", c)))

let vbind_substC = termC vbind_subst_conv

(* progressC: higherC succeeds unchanged where nothing matches, which would end an orelseT chain *)
let vbind_substT = rw (progressC (higherC vbind_substC)) 0

let vbind_bind2C = coalesce_vbind_bind2 thenC tryC (higherC hd_nth_prefix_two) thenC tryC (higherC hd_nth_suffix_two)

(*
 * vbind_swap where the vbind binds a context before a context its
 * arguments name (a reflected sequent's step term lays its
 * conclusion out with the later context first).  The split is the first
 * position, after some context, of a context that context names; the
 * conversion fails on any other term.
 *)
let vbind_swap_index t =
   if not (is_vbind_term t) then
      raise (RefineError ("Itt_hoas_sequent_term_wf.vbind_swap", StringTermError ("not a vbind", t)));
   let hyps, _ = dest_vbind_term t in
   let len = SeqHyp.length hyps in
   let rec position v i =
      if i = len then
         None
      else
         match SeqHyp.get hyps i with
            Context (v', _, _) when Lm_symbol.eq v' v ->
               Some i
          | Context _
          | Hypothesis _ ->
               position v (succ i)
   in
   let rec search j best =
      if j = len then
         best
      else
         let best =
            match SeqHyp.get hyps j with
               Context (_, conts, _) ->
                  List.fold_left (fun best c ->
                        match position c (succ j), best with
                           Some k, Some b when k < b -> Some k
                         | Some k, None -> Some k
                         | _ -> best) best conts
             | Hypothesis _ ->
                  best
         in
            search (succ j) best
   in
      match search 0 None with
         Some k ->
            succ k
       | None ->
            raise (RefineError ("Itt_hoas_sequent_term_wf.vbind_swap", StringTermError ("no context binds one it names", t)))

let vbindSwapC = termC (fun t -> vbind_swap (vbind_swap_index t))

let vbind_bind2T = rw (progressC (higherC vbind_bind2C)) 0

(*
 * A vbind whose earlier context's arguments name a later context (a
 * reflected step term's conclusion): vbind_swap puts it in
 * the natural order under two binds, where SWAP3 gives its membership and
 * its depth.  The last fallback of the vbind intro and depth entries.
 *)
let vbindSwapBTermT =
   rw (progressC (higherC vbindSwapC)) 0
   thenT Itt_hoas_sequent_bterm.bind_substl_swap3_bterm_wf
   thenT tryT (rw reduceC (-1))
   thenT tryT (rw reduceC 0)
   thenT tryT (completeT autoT)

let vbindSwapDepthC =
   addrC [Subterm 1] vbindSwapC thenC Itt_hoas_sequent_bterm.reduce_bdepth_bind_substl_swap3

(*
 * When the rewrite makes the two sides one term, the goal is that term's
 * membership; its rules are applied by name (no intro lookup reaches it).
 * A fix argument (a fixpoint application) needs two more steps first: its two-binder
 * body coalesced, and the substitution at the bound variables moved into
 * its subterms (bind_substl2_mk_bterm3).  The membership rule's fourth
 * premise is then the fix term bound by the n binders, which normalizes
 * to an operator term.
 *)
let bind_substl2_mk_bterm3T =
   rw (progressC (higherC bind_substl2_mk_bterm3)) 0
   thenMT (bindSubstlLastWFT
           thenLT [idT; idT; idT; tryT (rw (higherC Itt_hoas_normalize.normalizeBTermC) 0); idT])

(*
 * After vbind_substT the fix is still vbind{| <J> >- mk_bterm{0; ...} |}:
 * the vbind moves into the subterms first (normalizeBTermSimpleC, and
 * reduceC for the depth 0 +@ n).  Every step on the main goal only; a
 * failure anywhere leaves the goal to bindSubstlLastWFT as before.
 *)
let vbind_substFixT =
   rw (Itt_hoas_normalize.normalizeBTermSimpleC thenC reduceC) 0
   thenMT vbind_bind2T
   thenMT bind_substl2_mk_bterm3T

let vbind_substEqT =
   vbind_substT
   thenT tryT (vbind_substFixT orelseT bindSubstlLastWFT)

let resource intro +=
   [<:xterm< vbind{| <J> >- e1 |} = bind{n; y. substl{substl{vbind{| <K> >- e |}; y}; [w]}} in BTerm >>, wrap_intro vbind_substEqT;
    <:xterm< vbind{| <J> >- e1 |} = bind{n; y. substl{substl{substl{vbind{| <K> >- e |}; y}; [w1]}; [w2]}} in BTerm >>, wrap_intro vbind_substEqT]

let vbind_split_tac p =
   let t_concl, t, _ = dest_equal (concl p) in
   let i = unused_tail t in
   let tac =
      if is_BTerm_term t_concl then
         vbind_split_wf
      else
         vbind_split_wf2
   in
      tac i

let vbind_splitT = funT vbind_split_tac

let resource intro +=
   [<:xterm< vbind{| <J> >- e |} in BTerm >>, wrap_intro (vbind_splitT orelseT (vbind_substT thenT tryT bindSubstlLastWFT) orelseT vbind_bind2T orelseT vbindSwapBTermT);
    <:xterm< vbind{| <J> >- e |} in BTerm{n} >>, wrap_intro (vbind_splitT orelseT (vbind_substT thenT tryT bindSubstlLastWF2T) orelseT vbind_bind2T)]

(*
 * Depth rewrite.
 *)
let reduce_depth_vbind_split_conv t =
   let t = dest_bdepth_term t in
   let i = unused_tail t in
      reduce_bdepth_vbind_split i

let reduce_depth_vbind_splitC = termC reduce_depth_vbind_split_conv

let resource reduce +=
   [<:xterm< bdepth{vbind{| <J> >- e |}} >>, wrap_reduce (reduce_depth_vbind_splitC orelseC addrC [Subterm 1] vbind_substC orelseC addrC [Subterm 1] vbind_bind2C orelseC vbindSwapDepthC)]

(************************************************************************
 * More splitting.
 *)
interactive_rw bind_merge_prefix : <:xrewrite<
   n in nat -->
   m in nat -->
   bind{n; x. bind{m; y. substl{e; x}}}
   <-->
   bind{n +@ m; x. substl{e; nth_prefix{x; n}}}
>>

interactive_rw vbind_split_bindn 'J : <:xrewrite<
   vbind{| <J>; <K> >- e<|J|> |}
   <-->
   vbind{| <J> >- bind{length{hyp_context{| <J> >- hyplist{| <K> |} |}}; y. e} |}
>>

interactive_rw vbind_split_prefix 'J : <:xrewrite<
   vbind{| <J>; <K> >- e<|J|> |}
   <-->
   bind{length{vlist{| <J>; <K> |}}; x. substl{vbind{| <J> >- e |}; nth_prefix{x; length{vlist{| <J> |}}}}}
>>

interactive vbind_bindn_equal 'J : <:xrewrite<
   "wf" : <H> >- m = length{vlist{| <J> |}} in nat -->
   "wf" : <H> >- n = length{vlist{| <J>; <K> |}} in nat -->
   "wf" : <H> >- vbind{| <J>; <K> >- e |} in BTerm -->
   <H> >- vbind{| <J>; <K> >- e<|J,H|> |} = bind{n; x. substl{vbind{| <J> >- e |}; nth_prefix{x; m}}} in BTerm
>>

let vbind_bindn_equal_tac p =
   let _, t1, t2 = dest_equal (concl p) in
   let tac1, t1, t2 =
      if is_vbind_term t1 then
         idT, t1, t2
      else
         equalSymT, t2, t1
   in
   let _, _, subst = dest_bindn_term t2 in
   let vbind, _ = dest_substl_term subst in
   let hyps = (explode_sequent vbind).sequent_hyps in
   let i = SeqHyp.length hyps + 1 in
      tac1 thenT vbind_bindn_equal i

let vbind_bindn_equalT = funT vbind_bindn_equal_tac

let resource intro +=
   [<:xterm< vbind{| <J> >- e1 |} = bind{n; x. substl{vbind{| <K> >- e |}; nth_prefix{x; m}}} in BTerm >>, wrap_intro vbind_bindn_equalT;
    <:xterm< bind{n; x. substl{vbind{| <K> >- e |}; nth_prefix{x; m}}} = vbind{| <J> >- e1 |} in BTerm >>, wrap_intro vbind_bindn_equalT]

(************************************************************************
 * Var properties.
 *)
interactive bind_trivial_wf {| intro |} : <:xrule<
   "wf" : <H> >- n in nat -->
   "wf" : <H> >- e in BTerm{n -@ 1} -->
   <H> >- bind{x. e} in BTerm{n}
>>

interactive vbind_var_wf {| intro |} : <:xrule<
   "wf" : <H> >- n = length{vlist{| <J> |}} +@ 1 in nat -->
   <H> >- vbind{| <J>; x: A >- x |} in BTerm{n}
>>

interactive vbind_var_wf2 {| intro |} : <:xrule<
   <H> >- vbind{| <J>; x: A >- x |} in BTerm
>>

interactive_rw reduce_depth_vbind_var {| reduce |} : <:xrewrite<
   bdepth{vbind{| <J>; x: A >- x |}}
   <-->
   length{vlist{| <J> |}} +@ 1
>>

(************************************************************************
 * Relaxed goals.
 *)
interactive hyp_depths_forward1 {| forward [ForwardPrec forward_trivial_prec] |} 'H : <:xrule<
   "wf" : <H>; x: hyp_depths{n; l}; <J[x]> >- n in nat -->
   "wf" : <H>; x: hyp_depths{n; l}; <J[x]> >- l in list{BTerm} -->
   <H>; x: hyp_depths{n; l}; <J[x]>; l in list{Bind{n}} >- C[x] -->
   <H>; x: hyp_depths{n; l}; <J[x]> >- C[x]
>>

(************************************************************************
 * More depth lemmas.
 *)
let resource forward_subst +=
   [<:xterm< bdepth{vbind{| <J> >- e1 |}} = length{e2} in nat >>, ()]

(************************************************************************
 * The wf leaves of a step term's intro theorem.
 *)

(*
 * In the intro theorem of a declared sequent's step term, provableRuleT
 * leaves the wf goals its swapped bindings and its new hypothesis make
 * (the step rule's context and conclusion in the generator's
 * layout):
 *    (A)  vbind{| <K> >- bsequent{arg}{| x: T; <J[x]> >- C[x] |} |} in BTerm
 *    (E4) vbind{| <K>; x >- bsequent{arg}{| <J[x]> >- C[x] |} |} = bind{..} in BTerm
 *    (E5) vbind{| <K> >- bsequent{arg}{| x: T; <J[x]> >- C[x] |} |} = bind{..} in BTerm
 * A closer rewrites the BTerm goal one step at a time; the other goals a
 * step makes (a conditional rewrite's premises: typings, and arithmetic
 * over the lengths of contexts) are closed as they appear, so the next step
 * sees only the BTerm goal.  autoT then leaves the hypothesis list in CVar,
 * the conclusion in BTerm{d} and a depth; each is closed from the premise's
 * sequent term by the composite forward rule.  A closer completes its goal
 * or fails.
 *)

(*
 * Folds over the subterms of a term that are outside any binder: each is
 * in the scope of the sequent whose conclusion the term is.  (A context's
 * arguments count as free variables, so free_vars_set is no test of that.)
 *)
let rec fold_unbound_subterms f acc t =
   let acc = f acc t in
      if is_var_term t || is_so_var_term t || is_context_term t || is_sequent_term t then
         acc
      else
         List.fold_left (fun acc bt ->
               let { bvars = bvars; bterm = t } = dest_bterm bt in
                  if bvars = [] then
                     fold_unbound_subterms f acc t
                  else
                     acc) acc (dest_term t).term_terms

(*
 * The lengths in the conclusion, each stated as a nat when autoT proves it,
 * so that arithmetic knows them to be non-negative.
 *)
let lengthsNatT =
   funT (fun p ->
         let lens =
            fold_unbound_subterms (fun lens t ->
                  if is_length_term t && not (List.exists (alpha_equal t) lens) then
                     t :: lens
                  else
                     lens) [] (Sequent.concl p)
         in
            List.fold_left (fun tac t ->
                  tryT (assertT (mk_equal_term << nat >> t t) thenLT [completeT autoT; idT]) thenT tac) idT lens)

(*
 * Each way completes the goal or fails; the last is reduceC first, then the
 * others on whatever goals are left.
 *)
let leafArithT =
   firstT [completeT autoT;
           completeT (Itt_int_arith.arithT ttca);
           completeT (lengthsNatT thenT Itt_int_arith.arithT ttca);
           completeT (tryT (completeT autoT)
                      thenT tryT (rw reduceC 0)
                      thenT tryT (completeT autoT)
                      thenT tryT (completeT (Itt_int_arith.arithT ttca))
                      thenT tryT (completeT (lengthsNatT thenT Itt_int_arith.arithT ttca)))]

(*
 * Replace an integer subterm a by b, where a = b is arithmetic.
 *)
let sqSubstIntT a b =
   sqSubstT (mk_squiggle_term a b) 0
   thenLT [completeT (Itt_sqsimple.sqsimple_sq Itt_int_base.int_term thenT leafArithT); idT]

(*
 * (k + m) - k and k + (m - k) as m, for a number k.
 *)
let plus_minus_cancel t =
   if Itt_int_base.is_sub_term t then
      let a, k = Itt_int_base.dest_sub t in
         if Itt_int_base.is_number_term k && Itt_int_base.is_add_term a then
            let k', m = Itt_int_base.dest_add a in
               if alpha_equal k k' then Some m else None
         else
            None
   else if Itt_int_base.is_add_term t then
      let k, b = Itt_int_base.dest_add t in
         if Itt_int_base.is_number_term k && Itt_int_base.is_sub_term b then
            let m, k' = Itt_int_base.dest_sub b in
               if alpha_equal k k' then Some m else None
         else
            None
   else
      None

let plusMinusT =
   funT (fun p ->
         let pairs =
            fold_unbound_subterms (fun pairs t ->
                  if not (List.exists (fun (u, _) -> alpha_equal u t) pairs) then
                     match plus_minus_cancel t with
                        Some m -> (t, m) :: pairs
                      | None -> pairs
                  else
                     pairs) [] (Sequent.concl p)
         in
            List.fold_left (fun tac (t, m) -> sqSubstIntT t m thenT tac) idT pairs)

let leafSideT =
   firstT [completeT leafArithT;
           completeT (progressT plusMinusT thenT leafArithT);
           completeT (rw reduceC 0 thenT progressT plusMinusT thenT leafArithT);
           funT (fun p ->
                 raise (RefineError ("Itt_hoas_sequent_term_wf.leafSideT", StringTermError ("not closed", Sequent.concl p))))]

let is_bterm_goal p =
   let t = Sequent.concl p in
      is_equal_term t && (let ty, _, _ = dest_equal t in is_BTerm_term ty)

(*
 * A step on the BTerm goal; every other goal it makes is closed.
 *)
let leafStepT tac =
   tac thenT funT (fun p -> if is_bterm_goal p then idT else leafSideT)

(*
 * append{[x]; l} as x :: l.
 *)
let append_nil_conv t =
   if is_append_term t && Itt_list.is_nil_term (fst (dest_append t)) then
      reduceTopC
   else
      raise (RefineError ("Itt_hoas_sequent_term_wf.appendSingletonC", StringTermError ("not nil appended", t)))

let append_singleton_conv t =
   let is_singleton l =
      Itt_list.is_cons_term l && Itt_list.is_nil_term (snd (Itt_list.dest_cons l))
   in
      if is_append_term t && is_singleton (fst (dest_append t)) then
         reduceTopC thenC tryC (addrC [Subterm 2] (termC append_nil_conv))
      else
         raise (RefineError ("Itt_hoas_sequent_term_wf.appendSingletonC", StringTermError ("not a singleton appended", t)))

let appendSingletonC = termC append_singleton_conv

(*
 * The two sides of an equality differing first in an integer subterm (outside
 * binders): the left one is replaced by the right one, at most n times.
 *)
let is_int_term t =
   Itt_int_base.is_add_term t || Itt_int_base.is_sub_term t || Itt_int_base.is_number_term t || is_length_term t

let rec int_diff t1 t2 =
   if alpha_equal t1 t2 then
      None
   else if is_int_term t1 && is_int_term t2 then
      Some (t1, t2)
   else if is_var_term t1 || is_var_term t2 || is_so_var_term t1 || is_so_var_term t2
           || is_context_term t1 || is_context_term t2 || is_sequent_term t1 || is_sequent_term t2
           || not (Opname.eq (opname_of_term t1) (opname_of_term t2))
   then
      None
   else
      let rec search bts1 bts2 =
         match bts1, bts2 with
            bt1 :: bts1, bt2 :: bts2 ->
               let { bvars = vars1; bterm = s1 } = dest_bterm bt1 in
               let { bvars = vars2; bterm = s2 } = dest_bterm bt2 in
               let diff =
                  if vars1 = [] && vars2 = [] then
                     int_diff s1 s2
                  else
                     None
               in
                  (match diff with
                      Some _ -> diff
                    | None -> search bts1 bts2)
          | _ ->
               None
      in
      let bts1 = (dest_term t1).term_terms in
      let bts2 = (dest_term t2).term_terms in
         if List.length bts1 = List.length bts2 then
            search bts1 bts2
         else
            None

let rec align_tac n p =
   let t = Sequent.concl p in
      if n = 0 || not (is_equal_term t) then
         idT
      else
         let _, l, r = dest_equal t in
            match int_diff l r with
               Some (a, b) ->
                  sqSubstIntT a b thenT funT (fun p -> if is_bterm_goal p then align_tac (n - 1) p else idT)
             | None ->
                  idT

let alignIntT = funT (align_tac 4)

(*
 * The leaves autoT leaves.  A CVar depth is first put in the form the
 * forward rule gives it (no 0 +, the number last).
 *)
let cvar_opname = opname_of_term << CVar{'d} >>

let rec canon_depth d =
   if Itt_int_base.is_add_term d then
      let a, b = Itt_int_base.dest_add d in
         if Itt_int_base.is_number_term a && Lm_num.is_zero (Itt_int_base.dest_number a) then
            canon_depth b
         else if Itt_int_base.is_number_term a && not (Itt_int_base.is_number_term b) then
            Itt_int_base.mk_add_term (canon_depth b) a
         else
            Itt_int_base.mk_add_term (canon_depth a) (canon_depth b)
   else
      d

let leafFwdAuxT =
   tryT (completeT (rw reduceC 0 thenT autoT)) thenT tryT (completeT Itt_omega.omegaT)

let leaf_cvar_tac p =
   let t = Sequent.concl p in
   let ty =
      if is_equal_term t then
         let ty, _, _ = dest_equal t in
            ty
      else
         t
   in
      if not (Opname.eq (opname_of_term ty) cvar_opname) then
         raise (RefineError ("Itt_hoas_sequent_term_wf.leafCVarT", StringTermError ("not a CVar goal", t)));
      let d = one_subterm ty in
      let d' = canon_depth d in
      let mainT = rwh Itt_hoas_sequent.unfold_CVar 0 thenT dT 0 thenT autoT in
      let fwdT = onSomeHypT (fun i -> Itt_hoas_sequent_term.vbind_vsequent_hyp_context_forward i thenLT [leafFwdAuxT; mainT]) in
         if alpha_equal d d' then
            fwdT
         else
            sqSubstIntT d d' thenT fwdT

let leafCVarT = funT leaf_cvar_tac

let leaf_bterm2_tac p =
   let t = Sequent.concl p in
      if not (is_equal_term t && (let ty, _, _ = dest_equal t in is_BTerm2_term ty)) then
         raise (RefineError ("Itt_hoas_sequent_term_wf.leafBTerm2T", StringTermError ("not a BTerm{d} goal", t)));
      let mainT =
         rw reduceC (-1)
         thenT tryT (rw (addrC [Subterm 1] unfold_BTerm2) 0 thenT dT 0)
         thenT tryT (completeT autoT)
         thenT tryT (completeT (bterm2_forward (-1) thenT tryT (dT 0) thenT tryT (completeT (Itt_int_arith.arithT ttca))))
      in
         tryT (rw (higherC Itt_int_base.add_Id2C) 0 thenT tryT (completeT autoT))
         thenT onSomeHypT (fun i -> Itt_hoas_sequent_term.vbind_vsequent_hyp_context_forward i thenLT [leafFwdAuxT; mainT])

let leafBTerm2T = funT leaf_bterm2_tac

let introLeavesT =
   autoT
   thenT tryT (firstT [completeT leafCVarT; completeT leafBTerm2T; completeT leafArithT])

(*
 * The steps.  The first ones are those of sequentWFLeafT, as one block: a
 * later one applies to an earlier one's premises too, and the premises are
 * closed after the block.  A step that need not apply is tried inside
 * leafStepT, so a premise it makes that is not closed fails the closer.
 *)
let closeSidesT =
   funT (fun p -> if is_bterm_goal p then idT else leafSideT)

let introStartBlockT =
   tryT (rw (higherC Itt_hoas_sequent_term.reduce_bsequent_start thenC reduceC) 0)
   thenT tryT (rw (higherC Itt_hoas_sequent_term.unfold_vsequent thenC reduceC) 0)
   thenT tryT (rw Itt_hoas_normalize.normalizeBTermC 0)

let introStartT =
   introStartBlockT thenT closeSidesT

let introSwapBlockT =
   rw (progressC (higherC vbindSwapC)) 0
   thenT introStartBlockT
   thenT tryT (rw (higherC (Itt_hoas_sequent_term.bind_sequent_bterm_vflatten_map
                            orelseC Itt_hoas_sequent_term.bind_sequent_bterm_vflatten_cons_map)) 0)
   thenT tryT (rw (higherC Itt_hoas_sequent_term.bind_bind1_substl_snoc) 0)

let introSwapStartT =
   introSwapBlockT
   thenT closeSidesT
   thenT leafStepT (rw (higherC Itt_hoas_sequent_term.vbind_sequent_bterm_hyp_context) 0)
   thenT leafStepT (tryT (rw (higherC reduce_vbind_merge) 0))
   thenT leafStepT (rw (higherC Itt_hoas_relax.subterms_lemma) 0)
   thenT leafStepT (rw (higherC reduce_length_vlist_hyp) 0)

(* The new hypothesis's type joins the step's hypothesis list, and the vbind goes in. *)
let introFlattenPushT =
   leafStepT (rw (higherC reduce_vflatten_left) 0)
   thenT leafStepT (tryT (rw (higherC Itt_hoas_sequent_term.reduce_vflatten_hyp_context_singleton) 0))
   thenT leafStepT (rw (higherC Itt_hoas_sequent_term.unfold_hyp_term) 0)
   thenT leafStepT (tryT (rw (higherC reduce_vbind_nil) 0))
   thenT leafStepT (rw (higherC appendSingletonC) 0)
   thenT leafStepT (rw (higherC Itt_hoas_sequent_bterm.reduce_sequent_bterm_core_cons) 0)
   thenT leafStepT (rw (higherC Itt_hoas_normalize.vbind_of_mk_bterm2) 0)
   thenT leafStepT (rw (higherC vbind_sequent_bterm_hyp_context2) 0)
   thenT leafStepT (rw (higherC reduce_vbind_merge) 0)

(* (E4) *)
let introStepSnocT =
   introSwapStartT
   thenT leafStepT (rw (higherC reduce_bind_swap_snoc) 0)
   thenT leafStepT (rw (higherC Itt_hoas_relax.bindn_eta_relax) 0)
   thenT introLeavesT

(* (E5) *)
let introConsMidT =
   leafStepT (rw (higherC reduce_bind_swap_cons) 0)
   thenT leafStepT (rw (higherC Itt_hoas_relax.bindn_eta_relax) 0)

let introStepConsT =
   introSwapStartT
   thenT introConsMidT
   thenT introFlattenPushT
   thenT alignIntT
   thenT introLeavesT

(* (A) *)
let introHypT =
   introStartT
   thenT introFlattenPushT
   thenT introLeavesT

let stepIntroLeafT =
   firstT [completeT introStepSnocT; completeT introStepConsT; completeT introHypT]

let resource sequent_wf_leaf += [
   << vbind{| <K> >- bsequent{'arg}{| <J> >- 'C |} |} = 'e in BTerm >>, stepIntroLeafT
]

(*
 * -*-
 * Local Variables:
 * Fill-column: 100
 * End:
 * -*-
 * vim:ts=3:et:tw=100
 *)
