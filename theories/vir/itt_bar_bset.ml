(*
 * O95 VIR L1, PARTIALITY THEORY column, fourth rule (NOT-AT-PIN):
 * admissibility of an ARBITRARY predicate subset of a subtype of BTerm.
 * Posted on the bus before it was written (2026-11-03 05:1x, mojave), arm (a)
 * of the semantic-type-soundness question; read by a non-author refuter pass
 * before it was counted.  Kept in its own module so itt_bar_strict stays as
 * the third pass read it (61f9090a8). The fourth pass (2026-11-03,
 * wf_35836518-395, at 06cf7a69e) ruled it SOUND; this header carries its one
 * text repair.
 *
 * adm_bterm_sub.  adm{{x: T | P[x]}} for any type T that is a subtype of BTerm
 * and any type family P over T (revised 05:1x from adm_bterm_set, the T =
 * BTerm case, before any refuter read it: the value types of the semantic
 * soundness need T = L1Lang{sig1}, whose membership is not a predicate). PER:
 * the argument of adm_bterm (itt_bar_bterm) and adm_bterm_depth
 * (itt_bar_strict), which the third pass re-drove from the definitions: BTerm
 * is an antichain modulo ~ under approximation (a var leaf returns its raw
 * argument, a node is a lazy map of subst; a <= b at every argument forces
 * equal leaves, equal operators and equal arities), so every approximation
 * chain e[f^j] of BTerm members is constant modulo ≈ (Howe's computational
 * equivalence; the e[f^j] are <=-increasing by precongruence). The least-
 * upper-bound theorem, assumed of MetaPRL's rewrite base as in itt_bar_bterm,
 * puts e[fix f] ≈ e[f^0].  T is a subtype of BTerm, so a chain in the subset
 * is a chain in BTerm (equal in T implies equal in BTerm); its limit is ~
 * e[f^0], which is in T and satisfies P (every PER of the model is closed
 * under ≈, which MetaPRL's ~ is read as; squiggleSubstitution is the syntactic
 * face of this); and P[x] respects ~ because every type family does (a ~
 * rewrite of a type expression denotes the same type).  So the limit is in the
 * subset.  Smith's paradox needs a base type with strictly increasing chains;
 * BTerm has none, so P may observe computation (even halts) without harm.
 * This is the shape of BTerm{n} itself (Itt_hoas_bterm: BTerm{n} = {e: BTerm |
 * bdepth{e} = n in nat}), so adm_bterm_depth is DERIVABLE from it
 * (adm_bterm_depth2 below); the prim adm_bterm_depth is retired only after a
 * pass rules on this one. Needed for semantic type soundness (den{e} in
 * bar{[[tau]]}, [[tau]] the closed values of type tau, a predicate subset of
 * L1Lang{sig1}): fix_intro asks adm of the codomain, which adm_fun and adm_bar
 * reduce to adm{[[tau]]}.
 *)
extends Itt_bar_strict

open Basic_tactics

prim adm_bterm_sub {| intro [] |} :
   [wf] sequent { <H> >- "type"{'T} } -->
   [wf] sequent { <H> >- 'T subtype BTerm } -->
   [wf] sequent { <H>; x: 'T >- "type"{'P['x]} } -->
   sequent { <H> >- adm{{ x: 'T | 'P['x] }} }
   = it

(* Derived: an arbitrary predicate subset of BTerm itself. *)
interactive adm_bterm_set :
   [wf] sequent { <H>; x: BTerm >- "type"{'P['x]} } -->
   sequent { <H> >- adm{{ x: BTerm | 'P['x] }} }

(* Derived: the depth subsets, by unfolding BTerm{n}. *)
interactive adm_bterm_depth2 :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- adm{BTerm{'n}} }
