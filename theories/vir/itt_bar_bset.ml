(*
 * O95 VIR L1, PARTIALITY THEORY column, fourth rule (NOT-AT-PIN): admissibility
 * of an ARBITRARY predicate subset of BTerm.  Posted on the bus before it was
 * written (2026-11-03 05:1x, mojave), arm (a) of the semantic-type-soundness
 * question; UNCOUNTED until a non-author refuter pass reports.  Kept in its own
 * module so itt_bar_strict stays as the third pass read it (61f9090a8).
 *
 * adm_bterm_set.  adm{{x: BTerm | P[x]}} for any type family P over BTerm.
 * PER: the argument of adm_bterm (itt_bar_bterm) and adm_bterm_depth
 * (itt_bar_strict), which the third pass re-drove from the definitions: BTerm
 * is an antichain modulo ~ under approximation (a var leaf returns its raw
 * argument, a node is a lazy map of subst; a <= b at every argument forces
 * equal leaves, equal operators and equal arities), so every approximation
 * chain e[f^j] in BTerm is ~-constant and its limit is ~ e[f^0].  A chain in
 * the subset is a chain in BTerm; its limit is ~ e[f^0], which satisfies P;
 * and P[x] respects ~ because every type family does (a ~ rewrite of a type
 * expression denotes the same type).  So the limit is in the subset.  Smith's
 * paradox needs a base type with strictly increasing chains; BTerm has none,
 * so P may observe computation (even halts) without harm.  This is the shape
 * of BTerm{n} itself (Itt_hoas_bterm: BTerm{n} = {e: BTerm | bdepth{e} = n in
 * nat}), so adm_bterm_depth is DERIVABLE from it (adm_bterm_depth2 below);
 * the prim adm_bterm_depth is retired only after a pass rules on this one.
 * Needed for semantic type soundness (den{e} in bar{[[tau]]}, [[tau]] the closed
 * values of type tau, a predicate subset of BTerm): fix_intro asks adm of the
 * codomain, which adm_fun and adm_bar reduce to adm{[[tau]]}.
 *)
extends Itt_bar_strict

open Basic_tactics

prim adm_bterm_set {| intro [] |} :
   [wf] sequent { <H>; x: BTerm >- "type"{'P['x]} } -->
   sequent { <H> >- adm{{ x: BTerm | 'P['x] }} }
   = it

(* Derived: the depth subsets, by unfolding BTerm{n}. *)
interactive adm_bterm_depth2 :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- adm{BTerm{'n}} }
