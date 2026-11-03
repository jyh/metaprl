(*
 * O95 VIR L1, PARTIALITY THEORY column (NOT-AT-PIN, amend-14): what the typing
 * of the denotation (OBJECT-L1 s6, plan group E) needs beyond itt_bar and
 * itt_bar_bterm.  Posted on the bus before it was written (2026-11-03 04:3x,
 * mojave), with a non-author refuter pass asked for before anything built on
 * it is counted.  Two prims; everything else here is derived.
 *
 * bar_decide.  PER: decide{x; a. b; c. d} evaluates its principal argument x
 * first and reduces only on inl{a} or inr{c}, so it halts only if x halts.
 * Given x1 = x2 in bar{A + B}: if x1 diverges so does x2 (co-halting), and both
 * decides diverge, so they are equal in bar{C}.  If x1 halts, x1 = x2 in A + B,
 * both are inl (or both inr) of equal members, and the decides reduce to the
 * branches, equal in bar{C} by the premises (functionality in a, resp. c).
 * The branch premises carry x1's value as a hypothesis, as unionElimination
 * does, and halts{x1}: a branch is reached only after x1 has evaluated, and
 * halts{x1} is a type there because x1 is in bar{A + B} (halts_univ).  It is
 * what lets a branch use bar_elim on x1 (the let clause of den substitutes x1).  This is the strictness that application already has in itt_bar
 * (bar_apply, strict in its head), for the sum eliminator.
 *
 * valuetype_bterm.  PER: a member of BTerm is a binder bind{x.t} = inl{lambda}
 * or a node mk_term{op; st} = inr{pair} (Itt_hoas_base), each a canonical
 * form, so every member halts and equal members are equal canonical forms.
 * BTerm is DEFINED as a union type, Union n:nat. BT{n} with BT{n+1} =
 * Img{dom{BT{n}}; x. mk{x}} (Itt_hoas_bterm), and itt_bar excludes "anything
 * defined from" top, intersections or bar types.  BTerm is defined from none of
 * them: a member of the union is a member of some BT{n}, a member of an image
 * is computationally a value mk{x}, and mk{x} is a bind or a node; so the PER
 * relates only terms that evaluate to inl{lambda} or inr{pair}, as the
 * valuetype rules require.  The union's own PER (the transitive closure of
 * its members' PERs) adds no term that is not already a member of some BT{n}.
 * Needed because bar_subtype (a total member is a partial one) asks for
 * valuetype{T}, and itt_bar's valuetype rules cover type, int, unit, void,
 * prod, union, fun and equal only.  Stated for BTerm and not for its depth
 * subsets, which follow by the set rule below only if one is added; none is.
 *)
extends Itt_bar_bterm

open Basic_tactics

prim bar_decide 'A 'B :
   [wf] sequent { <H> >- "type"{'A} } -->
   [wf] sequent { <H> >- "type"{'B} } -->
   [wf] sequent { <H> >- "type"{'C} } -->
   [main] sequent { <H> >- 'x1 = 'x2 in bar{'A + 'B} } -->
   [main] sequent { <H>; a: 'A; u: 'x1 = inl{'a} in 'A + 'B; v: halts{'x1} >- 'b1['a] = 'b2['a] in bar{'C} } -->
   [main] sequent { <H>; c: 'B; u: 'x1 = inr{'c} in 'A + 'B; v: halts{'x1} >- 'd1['c] = 'd2['c] in bar{'C} } -->
   sequent { <H> >- decide{'x1; a. 'b1['a]; c. 'd1['c]} = decide{'x2; a. 'b2['a]; c. 'd2['c]} in bar{'C} }
   = it

prim valuetype_bterm {| intro [] |} :
   sequent { <H> >- valuetype{BTerm} }
   = it

(* Derived: a partial member of a subtype is a partial member of the supertype. *)
interactive bar_mono 'T1 :
   [wf] sequent { <H> >- "type"{'T2} } -->
   [wf] sequent { <H> >- 'T1 subtype 'T2 } -->
   [main] sequent { <H> >- 't1 = 't2 in bar{'T1} } -->
   sequent { <H> >- 't1 = 't2 in bar{'T2} }
