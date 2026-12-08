doc <:doc<
   @module[Itt_hoas_sequent_term]

   Native sequent representation, based on the @hrefterm[fsequent] operator
   defined in the @hrefmodule[Itt_vec_sequent_term] theory.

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
extends Itt_vec_bind
extends Itt_vec_list1
extends Itt_vec_dform
extends Itt_vec_sequent_term
extends Itt_hoas_normalize
extends Itt_hoas_relax
extends Itt_hoas_vbind
extends Itt_hoas_sequent
extends Itt_hoas_sequent_bterm
extends Itt_theory
extends Itt_match

doc docoff

open Lm_printf

open Basic_tactics
open Base_trivial

open Itt_list2
open Itt_vec_util
open Itt_vec_sequent_term
open Itt_hoas_normalize
open Itt_hoas_sequent_bterm
open Itt_hoas_util

(************************************************************************
 * Itt_vec_bind --> Itt_hoas_vbind conversion.
 *)
doc <:doc<
   Define a conversion from @tt[Itt_vec_bind] terms to BTerms.
>>
define unfold_bterm_of_vterm :
   bterm_of_vterm{'e}
   <-->
   fix{f. lambda{e. dest_bind{'e; bind{x. 'f bind_subst{'e; 'x}}; e. 'e}}} 'e

interactive_rw reduce_bterm_of_mk_bind {| reduce |} :
   bterm_of_vterm{mk_bind{x. 'e['x]}}
   <-->
   bind{x. bterm_of_vterm{'e['x]}}

interactive_rw reduce_bterm_of_mk_core {| reduce |} :
   bterm_of_vterm{mk_core{'e}}
   <-->
   'e

interactive_rw reduce_bterm_of_mk_vbind {| reduce |} :
   bterm_of_vterm{mk_vbind{| <J> >- 'C |}}
   <-->
   vbind{| <J> >- bterm_of_vterm{'C} |}

interactive_rw reduce_bterm_of_mk_vbind_mk_core {| reduce |} :
   bterm_of_vterm{mk_vbind{| <J> >- mk_core{'C} |}}
   <-->
   vbind{| <J> >- 'C |}

(************************************************************************
 * hyps_bterms.
 *)
doc <:doc<
   Convert all the hypotheses in a list to their BTerm equivalents.
>>
define unfold_hyps_bterms : hyps_bterms{'l} <--> <:xterm<
   map{t. bterm_of_vterm{t}; l}
>>

interactive_rw reduce_hyps_bterms_nil {| reduce |} : <:xrewrite<
   hyps_bterms{[]}
   <-->
   []
>>

interactive_rw reduce_hyps_bterms_cons {| reduce |} : <:xrewrite<
   hyps_bterms{u::v}
   <-->
   bterm_of_vterm{u} :: hyps_bterms{v}
>>

interactive_rw reduce_hyps_bterms_append {| reduce |} : <:xrewrite<
   l1 in list -->
   hyps_bterms{append{l1; l2}}
   <-->
   append{hyps_bterms{l1}; hyps_bterms{l2}}
>>

doc <:doc<
   The << hyp_term{| <J> >- 'A |} >> term represents a single
   BTerm hypothesis.  The << hyp_context{| <J> >- hyplist{| <K> |} |} >>
   term represents a context in the scope of @code{<J>} binders.
>>
declare sequent [hyp_term] { Term : Term >- Term } : Term

prim_rw unfold_hyp_term : hyp_term{| <J> >- 'A |} <--> <:xterm<
   ["vbind"{| <J> >- A |}]
>>

declare sequent [hyp_context] { Term : Term >- Term } : Term

prim_rw unfold_hyp_context : hyp_context{| <J> >- 'A |} <--> <:xterm<
   hyps_bterms{hyps_flatten{"mk_vbind"{| <J> >- mk_core{A} |}}}
>>

interactive_rw reduce_hyps_bterms_hyplist_simple {| reduce |} : <:xrewrite<
   hyps_bterms{"hyplist"{| <K> |}}
   <-->
   "hyp_context"{| >- "hyplist"{| <K> |} |}
>>

interactive_rw invert_hyps_bterms_hyplist_simple : <:xrewrite<
   "hyp_context"{| >- "hyplist"{| <K> |} |}
   <-->
   hyps_bterms{"hyplist"{| <K> |}}
>>

interactive_rw reduce_hyps_bterms_hyplist {| reduce |} : <:xrewrite<
   hyps_bterms{hyps_flatten{"mk_vbind"{| <J> >- mk_core{"hyplist"{| <K> |}} |}}}
   <-->
   "hyp_context"{| <J> >- "hyplist"{| <K> |} |}
>>

doc <:doc<
   Conversions from the original representation to the BTerm
   representation.
>>
interactive_rw reduce_hyps_bterms_mk_vbind {| reduce |} : <:xrewrite<
   hyps_bterms{["mk_vbind"{| <J> >- mk_core{A} |}]}
   <-->
   "hyp_term"{| <J> >- A |}
>>

interactive_rw fold_hyp_term_cons : <:xrewrite<
   vbind{| <J> >- A |} :: l
   <-->
   append{hyp_term{| <J> >- A |}; l}
>>

interactive_rw hyp_term_of_hyp_context {| reduce |} : <:xrewrite<
   hyp_context{| <J> >- hyplist{| x: A |} |}
   <-->
   hyp_term{| <J> >- A |}
>>

(************************************************************************
 * Flattened form of the sequent.
 *)
doc <:doc<
   Form the flattened vector form of the sequent from the original triple.
>>
declare sequent [vsequent{'arg}] { Term : Term >- Term } : Term

prim_rw unfold_vsequent : vsequent{'arg}{| <J> >- 'C |} <--> <:xterm<
   "sequent"{arg; "vflatten"{| <J> |}; "vsubst_dummy"{| <J> >- C |}}
>>

define unfold_vsequent_of_triple : vsequent_of_triple{'e} <--> <:xterm<
   let arg, hyps, concl = e in
      vsequent{arg}{| hyps_bterms{hyps} >- bterm_of_vterm{concl} |}
>>

interactive_rw reduce_vsequent_of_triple {| reduce |} : <:xrewrite<
   vsequent_of_triple{(a, (b, c))}
   <-->
   vsequent{a}{| hyps_bterms{b} >- bterm_of_vterm{c} |}
>>

(*
 * Flattening append.
 *)
interactive_rw reduce_vsequent_append 'J : <:xrewrite<
   l1 in list -->
   l2 in list -->
   vsequent{arg}{| <J>; append{l1<||>; l2<||>}; <K> >- C |}
   <-->
   vsequent{arg}{| <J>; l1; l2; <K> >- C |}
>>

(************************************************************************
 * Bsequent.
 *)
doc <:doc<
   The << bsequent{'arg}{| <J> >- 'C |} >> is a << Sequent >> interpretation
   of the original sequent.
>>
prim_rw unfold_bsequent : <:xrewrite<
   "bsequent"{arg}{| <J> >- C |}
   <-->
   sequent_bterm{vsequent_of_triple{"fsequent"{arg}{| <J> >- C |}}}
>>

(************************************************************************
 * Well-formedness.
 *)
doc <:doc<
   Well-formedness reasoning.
>>
interactive hyp_term_wf {| intro [] |} : <:xrule<
   <H> >- "hyp_term"{| <J> >- A |} in list
>>

interactive hyps_bterms_wf {| intro [] |} : <:xrule<
   "wf" : <H> >- l in list -->
   <H> >- hyps_bterms{l} in list
>>

interactive hyp_context_wf {| intro [] |} : <:xrule<
   <H> >- "hyp_context"{| <J> >- "hyplist"{| <K> |} |} in list
>>

interactive_rw reduce_vflatten_hyp_context_singleton {| reduce |} : <:xrule<
   vflatten{| hyp_context{| <J> >- hyplist{| <K> |} |} |}
   <-->
   hyp_context{| <J> >- hyplist{| <K> |} |}
>>

(************************************************************************
 * hyp_context{| ... |} reductions.
 *)
doc <:doc<
   Reductions for << hyp_context{| <J> >- 'C |} >>.
>>
interactive_rw reduce_hyp_context_nil {| reduce |} : <:xrewrite<
   hyp_context{| <J> >- [] |}
   <-->
   []
>>

interactive_rw reduce_hyp_context_cons : <:xrewrite<
   hyp_context{| <J> >- hyplist{| x: A; <K[x]> |} |}
   <-->
   vbind{| <J> >- A |} :: hyp_context{| <J>; x: A >- hyplist{| <K[x]> |} |}
>>

interactive_rw reduce_hyp_context_split 'K : <:xrewrite<
   hyp_context{| >- hyplist{| <K>; <L> |} |}
   <-->
   append{hyp_context{| >- hyplist{| <K> |} |}; hyp_context{| <K> >- hyplist{| <L> |} |}}
>>

(************************************************
 * Relaxed theorems.
 *)
doc <:doc<
   Relaxed theorems.
>>
interactive hyp_context_relax {| intro |} : <:xrule<
   <H> >- "hyp_context"{| <J> >- "hyplist"{| <K> |} |} in CVarRelax{bdepth{vbind{| <J> >- mk_terms{hyplist{| <K> |}} |}}}
>>

interactive hyp_context_relax_base {| intro |} : <:xrule<
   <H> >- "hyp_context"{| >- "hyplist"{| <K> |} |} in CVarRelax{0}
>>

(************************************************
 * Context squashing.
 *)
interactive_rw squash_hyp_context Perv!bind{x. hyp_context{| <J['x]> >- 'e |}} : <:xrewrite<
   hyp_context{| <J[x]> >- 'e |}
   <-->
   hyp_context{| <J[it]> >- 'e |}
>>

(************************************************************************
 * Length theorems.
 *)
doc <:doc<
   Length theorems.  We try to produce a normal form.  The elements
   of the list don't matter, so the usual goal is to produce
   << length{vlist{| <J> |}} >>.
>>
interactive_rw reduce_hyps_bterms_length {| reduce |} : <:xrewrite<
   l in list -->
   length{hyps_bterms{l}}
   <-->
   length{l}
>>

interactive_rw reduce_hyp_context_length_left {| reduce |} : <:xrewrite<
   length{hyp_context{| x: A; <J[x]> >- hyplist{| <K[x]> |} |}}
   <-->
   length{hyp_context{| <J[it]> >- hyplist{| <K[it]> |} |}}
>>

interactive_rw reduce_length_hyplist {| reduce |} : <:xrewrite<
   length{hyplist{| <J> |}}
   <-->
   length{vlist{| <J> |}}
>>

interactive_rw reduce_length_hyp_context_nil {| reduce |} : <:xrewrite<
   length{hyp_context{| >- hyplist{| <J> |} |}}
   <-->
   length{vlist{| <J> |}}
>>

interactive_rw reduce_length_hyp_term {| reduce |} : <:xrewrite<
   length{hyp_term{| <J> >- e |}}
   <-->
   1
>>

(************************************************************************
 * Well-formedness of vsequents.
 *)
doc <:doc<
   Well-formedness of sequent terms.
>>
interactive vsequent_wf {| intro [] |} : <:xrule<
   "wf" : <H> >- arg in BTerm{0} -->
   "wf" : <H> >- vflatten{| <J> |} in CVar{length{vflatten{| |}}} -->
   "wf" : <H> >- C in BTerm{length{vflatten{| <J> |}}} -->
   <H> >- vsequent{arg}{| <J> >- C<|H|> |} in Sequent
>>

interactive vsequent_equal {| intro [] |} : <:xrule<
   "wf" : <H> >- arg1 = arg2 in BTerm{0} -->
   "wf" : <H> >- vflatten{| <J1> |} = vflatten{| <J2> |} in CVar{length{vflatten{||}}} -->
   "wf" : <H> >- C1 = C2 in BTerm{length{vflatten{| <J1> |}}} -->
   <H> >- vsequent{arg1}{| <J1> >- C1<|H|> |} = vsequent{arg2}{| <J2> >- C2<|H|> |} in Sequent
>>

interactive vsequent_wf1 {| intro [] |} : <:xrule<
(*   "wf" : <H> >- vflatten{| <J> |} in CVar{0} -->*)
   "wf" : <H> >- vflatten{| <J> |} in CVarRelax{0} -->
   "wf" : <H> >- C in Bind{length{vflatten{| <J> |}}} -->
   <H> >- vsequent{arg}{| <J> >- C<|H|> |} in SequentRelax
>>

interactive vsequent_equal1 {| intro [] |} : <:xrule<
   "wf" : <H> >- arg1 = arg2 in Bind{0} -->
   "wf" : <H> >- vflatten{| <J1> |} = vflatten{| <J2> |} in CVarRelax{0} -->
   "wf" : <H> >- C1 = C2 in Bind{length{vflatten{| <J1> |}}} -->
   <H> >- vsequent{arg1}{| <J1> >- C1<|H|> |} = vsequent{arg2}{| <J2> >- C2<|H|> |} in SequentRelax
>>

interactive vflatten_hyp_concl_wf {| intro [] |} : <:xrule<
   "wf" : <H> >- d IN "nat" -->
   <H> >- "vflatten"{| |} IN CVar{d}
>>

interactive vflatten_hyp_left_wf {| intro [] |} : <:xrule<
   "wf" : <H> >- "vlist"{| <K> |} IN list{"list"} -->
   "wf" : <H> >- A IN CVar{length{"vflatten"{| <K> |}}} -->
   "wf" : <H> >- "vflatten"{| <J[it]> |} IN CVar{length{"vflatten"{| <K>; x: A |}}} -->
   <H> >- "vflatten"{| x: A; <J[x]> |} IN CVar{length{"vflatten"{| <K> |}}}
>>

interactive hyp_term_cvar_wf {| intro [] |} : <:xrule<
   "wf" : <H> >- n in nat -->
   <H> >- vbind{| <J> >- e |} in BTerm{n} -->
   <H> >- hyp_term{| <J> >- e |} in CVar{n}
>>

(************************************************************************
 * Normalization.
 *)
doc <:doc<
   Define the rewrites that turn a @tt[bsequent] into a normalized @tt[vsequent].
>>
interactive_rw reduce_bsequent_start : <:xrewrite<
   bsequent{arg}{| <J> >- C |}
   <-->
   sequent_bterm{vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |} >- vbind{| <J> >- C |} |}}
>>

interactive_rw reduce_vsequent_nil {| reduce |} : <:xrewrite<
   vsequent{arg}{| hyp_context{| >- hyplist{||} |}; <J> >- C |}
   <-->
   vsequent{arg}{| <J> >- C |}
>>

interactive_rw reduce_vsequent_split 'J : <:xrewrite<
   vsequent{arg}{| hyp_context{| >- hyplist{| <J>; <K> |} |}; <L> >- C |}
   <-->
   vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |};
                   hyp_context{| <J> >- hyplist{| <K> |} |};
                   <L>
                   >- C
                |}
>>

interactive_rw reduce_vsequent_right : <:xrewrite<
   vsequent{arg}{| hyp_context{| >- hyplist{| <J>; A |} |}; <L> >- C |}
   <-->
   vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |};
                   hyp_term{| <J> >- A |};
                   <L>
                   >- C
                |}
>>

(*
 * A vector binding over the core of a sequent term whose hypotheses are a
 * context list moves inside: the depth grows by the number
 * of binders, the context list takes them as its prefix, and the
 * conclusion is bound.
 *)
interactive_rw vbind_sequent_bterm_hyp_context : <:xrewrite<
   d in nat -->
   vbind{| <K> >- sequent_bterm{d<||>; hyp_context{| >- hyplist{| <J> |} |}; C} |}
   <-->
   sequent_bterm{d +@ length{vlist{| <K> |}}; hyp_context{| <K> >- hyplist{| <J> |} |}; vbind{| <K> >- C |}}
>>

(*
 * The parts of a well-formed core sequent term at any depth.
 *)
interactive sequent_bterm_core_bterm_forward 'H : <:xrule<
   "wf" : <H>; x: sequent_bterm{d; hyps; concl} in BTerm; <J[x]> >- d in nat -->
   "wf" : <H>; x: sequent_bterm{d; hyps; concl} in BTerm; <J[x]> >- hyps in CVarRelax{d} -->
   "wf" : <H>; x: sequent_bterm{d; hyps; concl} in BTerm; <J[x]> >- concl in Bind{d +@ length{hyps}} -->
   <H>; x: sequent_bterm{d; hyps; concl} in BTerm; <J[x]>; hyps in CVar{d}; concl in BTerm{d +@ length{hyps}} >- C[x] -->
   <H>; x: sequent_bterm{d; hyps; concl} in BTerm; <J[x]> >- C[x]
>>

(*
 * Its relaxed premises, for a context list in the scope of <J> binders
 * and a conclusion that is a nested vector binding.
 *)
interactive hyp_context_relax_vlist : <:xrule<
   "wf" : <H> >- n = length{vlist{| <J> |}} in nat -->
   <H> >- hyp_context{| <J> >- hyplist{| <K> |} |} in CVarRelax{n}
>>

interactive vbind_vbind_in_bind : <:xrule<
   "wf" : <H> >- n in nat -->
   "aux" : <H> >- n <= length{vlist{| <J>; <K> |}} -->
   <H> >- vbind{| <J> >- vbind{| <K> >- e |} |} in Bind{n}
>>

interactive add_length_nat : <:xrule<
   "wf" : <H> >- d in nat -->
   "wf" : <H> >- l in list -->
   <H> >- d +@ length{l} in nat
>>

(*
 * The context list and the conclusion of a well-formed sequent term in the
 * scope of <K> binders, as the step term of a reflected sequent judgment
 * leaves it in an intro theorem (its conclusion's context L is the list's
 * context J with the hypothesis types squashed, so the aux premise holds).
 *)
interactive vbind_vsequent_hyp_context_forward 'H : <:xrule<
   "aux" : <H>; x: vbind{| <K> >- sequent_bterm{0; vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |} >- vbind{| <L> >- e |} |}} |} in BTerm; <M[x]> >-
      length{vlist{| <K> |}} +@ length{hyp_context{| <K> >- hyplist{| <J> |} |}} <= length{vlist{| <K>; <L> |}} -->
   <H>; x: vbind{| <K> >- sequent_bterm{0; vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |} >- vbind{| <L> >- e |} |}} |} in BTerm; <M[x]>;
      hyp_context{| <K> >- hyplist{| <J> |} |} in list{BTerm};
      hyp_depths{length{vlist{| <K> |}}; hyp_context{| <K> >- hyplist{| <J> |} |}};
      vbind{| <K>; <L> >- e |} in BTerm{length{vlist{| <K> |}} +@ length{hyp_context{| <K> >- hyplist{| <J> |} |}}} >- C[x] -->
   <H>; x: vbind{| <K> >- sequent_bterm{0; vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |} >- vbind{| <L> >- e |} |}} |} in BTerm; <M[x]> >- C[x]
>>

(*
interactive_rw reduce_bsequent 'J : <:xrewrite<
   bsequent{arg}{| <J>; x: A; <K[x]> >- C[x] |}
   <-->
   sequent_bterm{vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |};
                                 hyp_term{| <J> >- A |};
                                 hyp_context{| <J>; x: A >- hyplist{| <K[x]> |} |}
                                 >- vbind{| <J>; x: A; <K[x]> >- C[x] |}
                              |}}
>>
 *)

(************************************************************************
 * Forward reasoning.
 *)
doc <:doc<
   Forward reasoning.  The @tt[vsequent_wf_forward] rule has some auxiliary
   relaxed subgoals.  For the @tt[bsequent] form, these goals are automatically
   true, so we do the actual forward chaining on the @tt[bsequent] form.
>>
interactive vsequent_wf_forward {| forward |} 'H : <:xrule<
   <H>; <K[it]>;
      arg1 = arg2 in BTerm{0};
      vflatten{| <J1> |} = vflatten{| <J2> |} in CVar{length{vflatten{||}}};
      C1 = C2 in BTerm{length{vflatten{| <J1> |}}} >- D[it] -->
   <H>; x: vsequent{arg1}{| <J1> >- C1<|H|> |} = vsequent{arg2}{| <J2> >- C2<|H|> |} in Sequent; <K[x]> >- D[x]
>>

(*
 * For the following two bsequent forward-chaining theorems,
 * translate into a vsequent, then use a tactic to reduce
 * the vsequent hyps.
 *)
interactive bsequent_wf_forward 'H : <:xrule<
   <H>; bsequent{arg}{| <J> >- C |} in BSequent; <K>;
      arg in BTerm{0};
      hyp_context{| >- hyplist{| <J> |} |} in CVar{0};
      vbind{| <J> >- C |} in BTerm{length{vlist{| <J> |}}}
      >- D -->
   <H>; bsequent{arg}{| <J> >- C |} in BSequent; <K> >- D
>>

interactive bsequent_wf_forward2 'H : <:xrule<
   <H>; bsequent{arg}{| <J> >- C |} in BSequent; <K>;
      vsequent{arg}{| hyp_context{| >- hyplist{| <J> |} |} >- vbind{| <J> >- C |} |} in Sequent
      >- D -->
   <H>; bsequent{arg}{| <J> >- C |} in BSequent; <K> >- D
>>

(*
 * Hyps forward-chaining.
 *)
interactive vflatten_wf_forward_left {| forward [fwd_reduce_type (-1)] |} 'H : <:xrule<
   "wf" : <H>; <K[it]> >- n in nat -->
   "wf" : <H>; <K[it]> >- A in list{BTerm} -->
   "wf" : <H>; <K[it]> >- vflatten{| <J> |} in list{BTerm} -->
   <H>; <K[it]>; A in CVar{n}; vflatten{| <J> |} in CVar{n +@ length{A}} >- C[it] -->
   <H>; x: vflatten{| A; <J> |} in CVar{n}; <K[x]> >- C[x]
>>

interactive_rw reduce_vflatten_hyp_term {| reduce |} : <:xrewrite<
   vflatten{| hyp_term{| <J> >- e |} |}
   <-->
   [vbind{| <J> >- e |}]
>>
doc docoff

(************************************************************************
 * Tactics.
 *)
let fold_bterm_of_vterm = makeFoldC << bterm_of_vterm{'e} >> unfold_bterm_of_vterm
let fold_hyp_term = makeFoldC << hyp_term{| <J> >- 'A |} >> unfold_hyp_term
let fold_hyp_context = makeFoldC << hyp_context{| <J> >- 'A |} >> unfold_hyp_context

(*
 * hyp_context{| <J> >- 'A |}
 *)
let hyp_context_arg_term = << hyp_context >>
let hyp_context_arg_opname = opname_of_term hyp_context_arg_term
let is_hyp_context_arg_term = is_no_subterms_term hyp_context_arg_opname

let is_hyp_context_term t =
   is_sequent_term t && is_hyp_context_arg_term (sequent_args t)

let dest_hyp_context_term t =
   let { sequent_args = arg;
         sequent_hyps = hyps;
         sequent_concl = concl
       } = explode_sequent t
   in
      if is_hyp_context_arg_term arg then
         hyps, concl
      else
         raise (RefineError ("dest_hyp_context_term", StringTermError ("not a hyp_context term", t)))

(*
 * vsequent{| <J> >- 'A |}
 *)
let vsequent_arg_term = << vsequent{'arg} >>
let vsequent_arg_opname = opname_of_term vsequent_arg_term
let is_vsequent_arg_term = is_dep0_term vsequent_arg_opname
let dest_vsequent_arg_term = dest_dep0_term vsequent_arg_opname

let is_vsequent_term t =
   is_sequent_term t && is_vsequent_arg_term (sequent_args t)

let dest_vsequent_term t =
   let { sequent_args = arg;
         sequent_hyps = hyps;
         sequent_concl = concl
       } = explode_sequent t
   in
   let arg = dest_vsequent_arg_term arg in
      arg, hyps, concl

(*
 * vsequent reduction.
 *)
let reduce_vsequent_conv t =
   let _, hyps, _ = dest_vsequent_term t in
      if SeqHyp.length hyps = 0 then
         raise (RefineError ("reduce_vsequent_conv", StringTermError ("empty hypotheses", t)));
      match SeqHyp.get hyps 0 with
         Context _ ->
            raise (RefineError ("reduce_vsequent_conv", StringTermError ("illegal context", t)))
       | Hypothesis (_, t) ->
            let hyps, concl = dest_hyp_context_term t in
            let hyps = dest_hyplist_term concl in
            let len = SeqHyp.length hyps in
               if len = 0 then
                  reduce_vsequent_nil
               else if len = 1 then
                  match SeqHyp.get hyps 0 with
                     Hypothesis _ ->
                        reduce_vsequent_right thenC reduce_vsequent_nil
                   | Context _ ->
                        raise (RefineError ("reduce_vsequent_conv", StringTermError ("already reduced", t)))
               else
                  let finish =
                     match SeqHyp.get hyps 0 with
                        Hypothesis _ ->
                           reduce_vsequent_right thenC reduce_vsequent_nil
                      | Context _ ->
                           idC
                  in
                  let rec collect i =
                     if i = 0 then
                        finish
                     else
                        match SeqHyp.get hyps i with
                           Hypothesis _ ->
                              reduce_vsequent_right thenC collect (pred i)
                         | Context _ ->
                              reduce_vsequent_split (succ i) thenC collect (pred i)
                  in
                     collect (pred len)

let reduce_vsequent = termC reduce_vsequent_conv

let reduce_bsequent =
   reduce_bsequent_start
   thenC addrC [Subterm 1] (tryC reduce_vsequent)

let resource reduce +=
    [<:xterm< vsequent{arg}{| hyp_context{| <J> >- C |}; <K> >- D |} >>, wrap_reduce reduce_vsequent]

(*
 * Perform reduction during forward-chaining.
 *)
let forward_bsequent_wf i =
    bsequent_wf_forward2 i
    thenT rw (addrC [Subterm 2] (tryC reduce_vsequent)) (-1)
    thenT rw (addrC [Subterm 3] (tryC reduce_vsequent)) (-2)

(*
 * The hypothesis list of a step term's sequent, after unfold_vsequent, is a
 * one-item vflatten of a map over the context list.
 *)
interactive_rw bind_sequent_bterm_vflatten_map : <:xrewrite<
   n in nat -->
   d in nat -->
   l in list -->
   bind{n; x. sequent_bterm{d; "vflatten"{| map{z. g[z; x]; l} |}; c[x]}}
   <-->
   sequent_bterm{d +@ n; map{z. bind{n; x. g[z; x]}; l}; bind{n; x. c[x]}}
>>

(*
 * The conclusion side of a step term: the new hypothesis first, then the map.
 *)
interactive_rw bind_sequent_bterm_vflatten_cons_map : <:xrewrite<
   n in nat -->
   d in nat -->
   l in list -->
   bind{n; x. sequent_bterm{d; "vflatten"{| cons{h[x]; []}; map{z. g[z; x]; l} |}; c[x]}}
   <-->
   sequent_bterm{d +@ n; cons{bind{n; x. h[x]}; map{z. bind{n; x. g[z; x]}; l}}; bind{n; x. c[x]}}
>>

(*
 * A context entry under the step's new hypothesis: n bindings, then one more.
 *)
interactive_rw bind_bind1_substl_snoc : <:xrewrite<
   n in nat -->
   bind{n; x. bind{1; y. substl{e; append{x; cons{lof_nth{y; 0}; []}}}}}
   <-->
   bind{n +@ 1; v. substl{e; v}}
>>

(*
 * Well-formedness leaves of a reflected sequent judgment (the terms
 * term_concl_<s> and term_step_<s>_<i> of a declared sequent):
 *    bind{n; x. sequent_bterm{0; vsequent{arg}{| <J> >- c |}}} in BTerm
 * and its depth, or, in an intro theorem, the same under
 * vbind{| <K> >- bsequent{arg}{| <J> >- c |} |}.  normalizeBTermC does
 * not reach inside sequent_bterm{d; vsequent{...}}: the closer unfolds the
 * bsequent and the vsequent, reduces the sequent_bterm to its mk_bterm form,
 * normalizes, moves a remaining bind inside a sequent term whose hypotheses
 * are a map (a step term), and finishes with proofRuleWFT (autoT under the
 * relaxed reductions, depth and arithmetic).  It must make progress with the
 * unfolding and complete its goal, so a goal it does not close is left as
 * it was.
 *)
(*
 * In an intro theorem of a step term, the typings of the step rule's
 * context parameter (its list in CVar, the list's depths) rest on the
 * premise's sequent term in the scope of the intro's binders
 * (vbind{| <K> >- sequent_bterm{0; vsequent{...}} |} in BTerm): the
 * composite forward rule takes its parts; the aux premise and the depth
 * are lengths of contexts (reduceC, then autoT or omega).  A depth whose
 * binding has its contexts out of order is reduced on the goal (the
 * swap entry of Itt_hoas_sequent_term_wf's depth reduction) and closed by
 * arithmetic.  It must complete its goal.
 *)
let stepContextLeafT =
   let auxT = tryT (completeT (rw reduceC 0 thenT autoT)) thenT tryT (completeT Itt_omega.omegaT) in
   let depthT =
      rw reduceC 0
      thenT tryT (rw reduceC (-1))
      thenT tryT (completeT autoT)
      thenT tryT (completeT (Itt_int_arith.arithT ttca))
   in
   let mainT =
      tryT (completeT autoT)
      thenT tryT (completeT (rw reduceC (-2) thenT autoT))
      thenT tryT (completeT depthT)
   in
      completeT (onSomeHypT (fun i -> vbind_vsequent_hyp_context_forward i thenLT [auxT; mainT]))

(*
 * Closers of sequent wf leaves whose proofs rest on lemmas of theories that
 * extend this one (Itt_hoas_sequent_term_wf: the leaves of a step term's
 * intro theorem, whose bindings are swapped).  An entry is keyed on the
 * leaf's conclusion; the matching entries are tried in turn, each under
 * completeT.
 *)
let extract_sequent_wf_leaf_data tbl =
   funT (fun p ->
      let t = Sequent.concl p in
         match Term_match_table.lookup_bucket tbl Term_match_table.select_all t with
            Some tacs ->
               firstT (List.map completeT tacs)
          | None ->
               raise (RefineError ("Itt_hoas_sequent_term.sequentWFLeafT", StringTermError ("no leaf closer for", t))))

let resource (term * tactic, tactic) sequent_wf_leaf =
   Term_match_table.table_resource_info extract_sequent_wf_leaf_data

let sequentWFLeafTableT =
   funT (fun p -> get_resource_arg p get_sequent_wf_leaf_resource)

let sequentWFLeafT =
   completeT (progressT (tryT (rw (higherC reduce_bsequent_start thenC reduceC) 0)
                         thenT tryT (rw (higherC unfold_vsequent thenC reduceC) 0))
              thenT tryT (rw normalizeBTermC 0)
              thenT tryT (rw (higherC (bind_sequent_bterm_vflatten_map orelseC bind_sequent_bterm_vflatten_cons_map)) 0)
              thenT tryT (rw (higherC bind_bind1_substl_snoc) 0)
              thenT Itt_hoas_bterm_wf.proofRuleWFT)
   orelseT stepContextLeafT
   orelseT sequentWFLeafTableT

let forward_sequent_bterm = {
   forward_loc = (LOCATION);
   forward_prec = forward_normal_prec ;
   forward_tac = (fun i -> rwh reduce_bsequent i thenT rwh normalizeBTermC i thenMT sequent_bterm_forward i)
}

let resource forward += [
   << bsequent{'arg}{| <J> >- 'C |} = sequent_bterm{'s} in BTerm >>, forward_sequent_bterm;
   << sequent_bterm{'s} = bsequent{'arg}{| <J> >- 'C |} in BTerm >>, forward_sequent_bterm;
]

(*
 * JYH: we don't need this for now because the Itt_hoas_sequent_proof.provable_forwardT
 * calls it manually.
let resource forward +=
    [<:xterm< bsequent{arg}{| <J> >- C |} in BSequent >>,
        { forward_loc  = (LOCATION);
          forward_prec = forward_trivial_prec;
          forward_tac  = forward_bsequent_wf
        }]
 *)

(************************************************
 * Squash as much as possible in the << hyp_context{| <J> >- 'e |} >> hyp list.
 *)
let squash_hyp_contextC = termC (fun t -> squash_hyp_context (squash_rewrite_arg t))

let resource reduce +=
    [<< hyp_context{| <J> >- 'e |} >>, wrap_reduce squash_hyp_contextC]

(************************************************************************
 * Tests.
 *)
interactive bsequent_test_intro1 : <:xrule<
   <H> >- bsequent{it}{| <J> >- 1 +@ 2 |} IN "top"
>>

interactive bsequent_test_elim1 'J : <:xrule<
   <H> >- bsequent{it}{| <J>; x: A; <K[x]> >- 1 +@ 2 |} IN "top"
>>

(************************************************************************
 * Display.
 *)
dform vsequent_df : vsequent{'arg}{| <H> >- 'C |} =
   szone pushm[0] pushm[3] `"vsequent[" slot{'arg} `"] {" hspace
   hspace display_sequent{vsequent{it}{| <H> >- 'C |}}
   popm hspace `"}" popm ezone

dform vsequent_hyp_df : display_hyp{vsequent{'arg}; v. 'e} =
   slot{'e}

dform vsequent_concl_df : display_concl{vsequent{'arg}; 'C} =
   hspace szone pushm[3] Mpsymbols!vdash `" " slot{'C} popm ezone

(*
 * -*-
 * Local Variables:
 * End:
 * -*-
 *)
