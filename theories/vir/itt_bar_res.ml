(*
 * O95 VIR L2, PARTIALITY THEORY column, the one rule the store-passing
 * meaning's ADEQUACY needs (OBJECT-L2 s6).  Posted on the bus before it was
 * written (2026-11-04 00:4x, mojave: row 382 (b), arm (a) as ruled by vir
 * 11-03 18:08); read by the sixth non-author pass (2026-11-04, wf_86201b85-bbf,
 * at 37b871ec8), which ruled it SOUND; this header carries that pass's text
 * repairs (U1 KC4 (5)).
 *
 * adm_res_set.  adm{{r: BTerm{0} * (list{int * int} * list{int * int}) | Q[r]}}
 * for a predicate Q that is a type over that product.  The product is the L2
 * meaning's configuration and result type written over its definition (a
 * closed term and two lists of integer pairs), stated over the definition as
 * adm_heap is, so neither the rule nor this file names a VIR term (arm (B),
 * ruled by vir 2026-11-04 00:53).  The base type is fixed; the predicate is
 * not inspected, and it is GENERAL on purpose (the sixth pass): an instance
 * would make the axiom's content depend on definitions in object files, so an
 * edit there would change what the axiom asserts while this text stayed the
 * same.
 *
 * A NEW AXIOM, NOT DERIVABLE from the rules already here: adm_prod
 * (itt_bar.ml) is non-dependent, and a predicate subset of a product is not a
 * product; adm_bterm_sub (itt_bar_bset) needs a base that is a subtype of
 * BTerm, and this base is a product; adm_heap (itt_bar_list) has no subset
 * form.  It is the census's 34th prim under theories/vir (33 before it).
 *
 * WHY SET TYPES ARE ADMITTED HERE.  itt_bar.ml's admissibility intro rules
 * exclude set types "on purpose ... until Crary's predicate conditions", since
 * Smith's paradox lives there.  This rule does not add those conditions; it
 * replaces them by a condition on the BASE, as itt_bar_bset does: the base is
 * an antichain modulo ~ under approximation, so no approximation chain of its
 * members strictly increases, and Smith's construction has nothing to use.
 *
 * PER, the scheme of adm_bterm_depth (itt_bar_strict) re-run for this base:
 * (1) The product is an antichain modulo ~ under approximation: BTerm{0}
 * by adm_bterm's argument (itt_bar_bterm, adm_bterm_depth; its binders are
 * parametric codes, inl{lambda}, separated by instantiating them at distinct
 * integers), each list{int * int} by adm_heap's (itt_bar_list).  Members of a
 * product evaluate to pairs (valuetype_prod, itt_bar.ml), and Howe's
 * approximation on a pair-headed canonical form relates the components, so
 * a <= b between members gives a ~ b componentwise and then as pairs.
 * (2) For an approximation chain e[f^j] (<=-increasing by PRECONGRUENCE of
 * Howe's <=) whose members lie in the set, the chain lies in the product,
 * hence is constant modulo Howe's computational equivalence ≈ (which
 * MetaPRL's ~ is read as), and its limit e[fix f] is ≈ an approximant e[f^0]
 * (the least-upper-bound theorem, ASSUMED of the rewrite base exactly as
 * adm_bterm assumes it).
 * (3) That approximant is in the set, and membership in the set is invariant
 * under ~: every PER is closed under ~ (squiggleSubstitution, itt_squiggle.ml,
 * is its syntactic face), and the wf premise is read as FUNCTIONALITY: r = r'
 * in the product gives Q[r] = Q[r'] as types (the type-family premise of
 * setType).  So the limit is in the set; the equality form (two chains) is
 * the same argument pairwise.
 * COMPACTNESS still enters through adm_bar (itt_bar.ml): this rule admits the
 * set; a partial-function type into its bar type is admitted by adm_fun and
 * adm_bar, which is how the consumer uses it.
 * Smith's paradox ({f: nat -> bar{nat} | f is not total}) needs a base type
 * with a strictly increasing approximation chain; this base has none, which
 * is why Q may be arbitrary here and why the rule is stated for this one base.
 * LIMITS (the sixth pass's): relative to reading ~ as Howe's ≈ and to the lub
 * theorem assumed of the rewrite base, as passes 4 and 5.
 *)
extends Itt_bar_list

open Basic_tactics

prim adm_res_set {| intro [] |} :
   [wf] sequent { <H>; r: BTerm{0} * (list{int * int} * list{int * int}) >- "type"{'Q['r]} } -->
   sequent { <H> >- adm{{r: BTerm{0} * (list{int * int} * list{int * int}) | 'Q['r]}} }
   = it
