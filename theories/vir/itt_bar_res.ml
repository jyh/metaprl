(*
 * O95 VIR L2, PARTIALITY THEORY column, the one rule the store-passing
 * meaning's ADEQUACY needs (OBJECT-L2 s6), NOT COUNTED until a non-author
 * pass rules on it.  Posted on the bus before it was written (2026-11-04
 * 00:4x, mojave: row 382 (b), arm (a) as ruled by vir 11-03 18:08).
 *
 * adm_res_set.  adm{{r: BTerm{0} * (list{int * int} * list{int * int}) | Q[r]}}
 * for a predicate Q that is a type over that product.  The product is the L2
 * meaning's configuration and result type written over its definition (a
 * closed term and two lists of integer pairs), stated over the definition as
 * adm_heap is, so neither the rule nor this file names a VIR term (posted
 * 2026-11-04 00:5x, arm (B)).  The base type is fixed; the predicate is not
 * inspected.
 * PER, the scheme of adm_bterm_depth (itt_bar_strict) re-run for this base:
 * (1) The product is an antichain modulo ~ under approximation: BTerm{0}
 * by adm_bterm's argument (itt_bar_bterm, adm_bterm_depth), each list{int * int}
 * by adm_heap's (itt_bar_list); members of a product evaluate to pairs, which
 * are approximated componentwise, so a <= b between members gives a ~ b.
 * (2) A chain of members of the set is a chain in the product, hence
 * ~-constant, and its limit is ~ an approximant (the least-upper-bound
 * theorem, assumed of the rewrite base exactly as adm_bterm assumes it).
 * (3) That approximant is in the set, and membership in the set is invariant
 * under ~: the product's PER is closed under ~, and the wf premise makes Q
 * functional over the product's equality.  So the limit is in the set; the
 * equality form (two chains) is the same argument pairwise.
 * Smith's paradox ({f: nat -> bar{nat} | f is not total}) needs a base type
 * with a strictly increasing approximation chain; this base has none, which
 * is why Q may be arbitrary here and why the rule is stated for this one base.
 *)
extends Itt_bar_list

open Basic_tactics

prim adm_res_set {| intro [] |} :
   [wf] sequent { <H>; r: BTerm{0} * (list{int * int} * list{int * int}) >- "type"{'Q['r]} } -->
   sequent { <H> >- adm{{r: BTerm{0} * (list{int * int} * list{int * int}) | 'Q['r]}} }
   = it
