(*
 * O95 VIR L1, PARTIALITY THEORY column (NOT-AT-PIN, amend-14): admissibility
 * of BTerm, for the bar types of itt_bar.
 *
 * Posted on the bus before it was written (2026-11-02 18:3x).  Justification
 * (rewritten 2026-11-02 19:4x on the refuter pass, R1): BTerm DOES have
 * function members (a binder bind{x.t} is inl{lambda}, Itt_hoas_base), so the
 * first draft's "finite first-order data" was false.  Rewritten again
 * 2026-11-02 20:2x on the second refuter pass (S2): the argument is that BTerm
 * is an antichain modulo ~ under approximation.  Instantiate a member's binders
 * at distinct integers (bind is inl{lambda}, mk_term is inr{pair},
 * Itt_hoas_base).  Every member then evaluates to a finite, bottom-free tree of
 * integers, operators (Operator is sqsimple) and finite lists, and <= between
 * such trees is equality, so by induction on the BT level a <= b implies
 * a ~ b.  Sqsimplicity alone would NOT suffice: Img{nat; k. lambda n. if n < k
 * then 0 else bot} is sqsimple and not admissible.  Hence any approximation
 * chain in BTerm is ~-constant, and the least-upper-bound theorem puts its
 * limit ~ an approximant.  This is a modelling claim after Crary's
 * admissibility analysis, not a proof, and is counted as 1 prim beside
 * itt_bar's.
 *
 * adm_set_bterm and halts_apply were removed the same evening: neither had a
 * consumer once bar_apply (itt_bar) took K2's applications.
 *)
extends Itt_bar
extends Itt_hoas_bterm

open Basic_tactics

prim adm_bterm {| intro [] |} :
   sequent { <H> >- adm{BTerm} }
   = it
