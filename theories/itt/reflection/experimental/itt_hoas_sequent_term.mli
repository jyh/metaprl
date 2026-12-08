doc <:doc<
   Native sequent representation.  This representation of sequents
   is not a BTerm itself.  If you want to work in a theory where
   sequents are not part of your language, then you should probably
   use this representation, because it is easier to use.

   ----------------------------------------------------------------

   @begin[license]
   Copyright (C) 2005 Mojave Group, Caltech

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

   Author: Jason Hickey
   @email{jyh@cs.caltech.edu}
   @end[license]

   @parents
>>
extends Itt_hoas_vbind
extends Itt_hoas_sequent
extends Itt_vec_sequent_term
extends Itt_vec_list1

open Basic_tactics

(*
 * Individual hypotheses.
 *)
declare sequent [hyp_term] { Term : Term >- Term } : Term

(*
 * Context variables are represented with the << hyp_context >> term.
 *)
declare sequent [hyp_context] { Term : Term >- Term } : Term

(*
 * BTerm sequent.  Hyps are in normal "pretty" form.
 *)
declare sequent [bsequent{'arg}] { Term : Term >- Term } : Term

(*
 * BTerm sequent.  Hyps are in "ugly" form.
 *)
declare sequent [vsequent{'arg}] { Term : Term >- Term } : Term

(*
 * ML code.
 *)

(*
 * Exported so that the reflected-rule wf pass
 * (Itt_hoas_sequent_proof.provableRuleT) can apply it.
 *)
val unfold_hyp_term : conv

topval fold_hyp_term : conv
topval fold_hyp_context : conv
topval fold_bterm_of_vterm : conv

topval reduce_bsequent : conv
topval reduce_vsequent : conv

topval forward_bsequent_wf : int -> tactic

(*
 * Closes a well-formedness leaf of a reflected sequent judgment's concl or
 * step term (completes its goal or fails).  The generated wf theorems of a
 * declared sequent's terms call it after proofRuleWFT; provableRuleT,
 * elimRuleT and elimProofCheckT end with it.
 *)
topval sequentWFLeafT : tactic

(*
 * Closers of sequent wf leaves whose proofs rest on lemmas of theories that
 * extend this one (Itt_hoas_sequent_term_wf: the leaves of a step term's
 * intro theorem).  An entry is keyed on the leaf's conclusion;
 * sequentWFLeafT tries the matching entries last, each under completeT.
 *)
resource (term * tactic, tactic) sequent_wf_leaf

(*
 * Exported for those closers.
 *)
val reduce_bsequent_start : conv
val unfold_vsequent : conv
val bind_sequent_bterm_vflatten_map : conv
val bind_sequent_bterm_vflatten_cons_map : conv
val bind_bind1_substl_snoc : conv
val vbind_sequent_bterm_hyp_context : conv
val reduce_vflatten_hyp_context_singleton : conv
val vbind_vsequent_hyp_context_forward : int -> tactic

(*
 * Terms.
 *)
val is_vsequent_term : term -> bool
val dest_vsequent_term : term -> term * seq_hyps * term

val is_hyp_context_term : term -> bool
val dest_hyp_context_term : term -> seq_hyps * term

(*!
 * @docoff
 *
 * -*-
 * Local Variables:
 * Caml-master: "compile"
 * End:
 * -*-
 *)
