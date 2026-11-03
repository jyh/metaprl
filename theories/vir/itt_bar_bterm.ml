(*
 * O95 VIR L1, PARTIALITY THEORY column (NOT-AT-PIN, amend-14): admissibility
 * of BTerm, for the bar types of itt_bar.
 *
 * Posted on the bus before it was written (2026-11-02 18:3x).  Justification
 * (rewritten 2026-11-02 19:4x on the refuter pass, R1): BTerm DOES have
 * function members (a binder bind{x.t} is inl{lambda}, Itt_hoas_base), so the
 * first draft's "finite first-order data" was false.  The argument: BTerm is
 * sqsimple (bterm_sqsimple, Itt_hoas_bterm: equal members are ~), so its
 * members form an antichain modulo ~ under the approximation order, and a
 * chain of approximants that converges has a limit equal to one of its
 * stages.  This is a modelling claim after Crary's admissibility analysis, not
 * a proof, and is counted as 1 prim beside itt_bar's.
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
