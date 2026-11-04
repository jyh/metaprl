(*
 * O95 VIR L2, PARTIALITY THEORY column, the two rules the store-passing
 * denotation needs (D4, OBJECT-L2 s6), NOT COUNTED until a non-author pass
 * rules on them.  Posted on the bus before they were written (2026-11-03
 * 16:2x, mojave: the den (D4) adm question and its addendum).  Kept in their
 * own module so the files the earlier passes read stay as they read them.
 *
 * adm_heap.  adm{list{int * int}} (the store's two halves; Store = Heap * Heap,
 * Heap = list{int * int}).  Narrowed before any reader from the posted
 * adm_list (adm{A} => adm{list{A}}): the denotation needs only this instance,
 * and it is a new axiom, argued by adm_bterm's scheme (itt_bar_bterm) re-run
 * for this type (no binders), not by a compactness argument.
 * PER: list{int * int} = tunion{nat; n. list{n; int * int}} relates only terms
 * that evaluate, all the way down, to a FINITE tree of canonical forms
 * (inl it, inr (h, t), pairs of integer numerals); every member is ~ (Howe's
 * computational equivalence, which MetaPRL's ~ is read as) its full normal
 * form, and two such normal forms are related by approximation only when
 * they are equal (a numeral approximates only itself; inl/inr/pair are
 * constructors, approximated argumentwise), by induction on the length n of
 * list{n; int * int} (itt_list.ml:75-79, unfold_listn and unfold_list).  So
 * the type is an antichain modulo ~ under approximation, every approximation
 * chain e[f^j] of members (<=-increasing by precongruence) is constant modulo
 * ≈ (Howe's computational equivalence), and its limit e[fix f] (the least-upper-bound theorem, assumed of
 * the rewrite base as in itt_bar_bterm) is ~ e[f^0], a member.  Smith's paradox
 * needs a base type with a strictly increasing chain; this type has none.
 *
 * bar_spread.  Strictness of spread into a bar type, the shape of bar_wdt
 * (itt_bar_strict) for a pair: the let clause of the store-passing meaning is
 * strict, so it forces a PARTIAL pair.  PER: spread{x; a, b. c} has exactly
 * one redex, spread on a pair-headed term (reduceSpread, itt_dprod.ml:136,
 * spread's only reduction in the rewrite base), so if x1 diverges spread{x1; ...}
 * diverges, and x1 = x2 in bar{A * B} makes x1 and x2 co-halt, so both sides
 * diverge together; if x1 halts then x1 = x2 in A * B (a value type), both
 * evaluate to pairs with equal components, and both sides reduce to instances
 * of c1, c2 at equal arguments, which the main premise makes equal in bar{C}
 * (the sequent is functional in a, b; bar{C} is closed under ≈, as every PER
 * of the model is).  The premise holds halts{x1} so it may use that x1 has
 * halted.  halts{x1} is a type there, and the same type on both sides of a
 * substitution, because x1 is in bar{A * B} (halts_univ; equal members of a
 * bar type co-halt), as in bar_wdt.
 *
 * The fifth non-author pass (2026-11-03, read at 5203f3300) ruled both rules
 * SOUND as argued; this header carries its text repairs.
 *)
extends Itt_bar_strict
extends Itt_list

open Basic_tactics

prim adm_heap {| intro [] |} :
   sequent { <H> >- adm{list{int * int}} }
   = it

prim bar_spread 'A 'B :
   [wf] sequent { <H> >- "type"{'A} } -->
   [wf] sequent { <H> >- "type"{'B} } -->
   [wf] sequent { <H> >- "type"{'C} } -->
   [main] sequent { <H> >- 'x1 = 'x2 in bar{'A * 'B} } -->
   [main] sequent { <H>; a: 'A; b: 'B; v: halts{'x1} >- 'c1['a; 'b] = 'c2['a; 'b] in bar{'C} } -->
   sequent { <H> >- spread{'x1; a, b. 'c1['a; 'b]} = spread{'x2; a, b. 'c2['a; 'b]} in bar{'C} }
   = it
