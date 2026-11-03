(*
 * O95 VIR L1, PARTIALITY THEORY column (NOT-AT-PIN, amend-14): what the typing
 * of the denotation (OBJECT-L1 s6, plan group E) needs beyond itt_bar and
 * itt_bar_bterm.  Posted on the bus before it was written (2026-11-03 04:3x,
 * mojave), with a non-author refuter pass asked for before anything built on
 * it is counted.  Three prims; everything else here is derived.
 *
 * bar_wdt.  PER: weak_dest_terms{bt; b; l. c[l]} is, by its (non-opaque)
 * definition in Itt_hoas_base, decide{bt; x. b; l. c[l]}: it evaluates bt
 * first and reduces only on inl (a bind) or inr (a node), so it halts only if
 * bt halts.  Given x1 = x2 in bar{BTerm}: if x1 diverges so does x2
 * (co-halting) and both diverge, so they are equal in bar{C}.  If x1 halts,
 * x1 = x2 in BTerm (bar_elim), both are binds or both nodes (equal members of
 * BTerm), and the eliminations reduce to the branches, equal in bar{C} by the
 * premises.  Each branch carries halts{x1}: it is reached only after x1 has
 * evaluated, and halts{x1} is a type there because x1 is in bar{BTerm}
 * (halts_univ); it is what lets a branch use bar_elim on x1 (the let clause of
 * den substitutes x1 itself).  The node branch's argument is typed top: the
 * clause that uses this rule ignores it.  Stated for BTerm and not for a
 * general sum because bind and mk_term are opaque outside Itt_hoas_base, so
 * no sum type containing BTerm is provable from here (2026-11-03 04:4x; a
 * general bar_decide was written first and replaced before any refuter read
 * it).  This is the strictness that application already has in itt_bar
 * (bar_apply, strict in its head), for the bterm eliminator.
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
 * prod, union, fun and equal only.  Stated for BTerm, not its depth subsets:
 * bar{BTerm{n}} comes from bar_intro 'BTerm, so no valuetype rule for a set
 * type is added.
 *
 * adm_bterm_depth.  adm{BTerm{n}}, BTerm{n} = {e: BTerm | bdepth{e} = n in
 * nat}.  itt_bar omits set types on purpose (Smith's paradox lives there,
 * and Crary's predicate conditions are needed in general).  The argument here
 * is adm_bterm's own (itt_bar_bterm): BTerm is an antichain modulo ~ under
 * approximation, so every approximation chain in it is ~-constant.  A chain in
 * a subset is a chain in BTerm, hence ~-constant, and its limit is ~ an
 * approximant, which is in the subset (membership is invariant under ~).
 * Stated for depth subsets only, the ones the denotation needs (its domain and
 * codomain are BTerm{0}: the let clause substitutes E(e1) itself, once it
 * has halted, into a depth-1 body), not for an arbitrary predicate.
 *)
extends Itt_bar_bterm

open Basic_tactics

prim bar_wdt :
   [wf] sequent { <H> >- "type"{'C} } -->
   [main] sequent { <H> >- 'x1 = 'x2 in bar{BTerm} } -->
   [main] sequent { <H>; v: halts{'x1} >- 'b1 = 'b2 in bar{'C} } -->
   [main] sequent { <H>; l: top; v: halts{'x1} >- 'c1['l] = 'c2['l] in bar{'C} } -->
   sequent { <H> >- weak_dest_terms{'x1; 'b1; l. 'c1['l]} = weak_dest_terms{'x2; 'b2; l. 'c2['l]} in bar{'C} }
   = it

prim valuetype_bterm {| intro [] |} :
   sequent { <H> >- valuetype{BTerm} }
   = it

prim adm_bterm_depth {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- adm{BTerm{'n}} }
   = it

(* Derived: a partial member of a subtype is a partial member of the supertype. *)
interactive bar_mono 'T1 :
   [wf] sequent { <H> >- "type"{'T2} } -->
   [wf] sequent { <H> >- 'T1 subtype 'T2 } -->
   [main] sequent { <H> >- 't1 = 't2 in bar{'T1} } -->
   sequent { <H> >- 't1 = 't2 in bar{'T2} }
