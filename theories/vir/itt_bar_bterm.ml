(*
 * O95 VIR L1, PARTIALITY THEORY column (NOT-AT-PIN, amend-14): admissibility
 * of BTerm and of sets of BTerms, for the bar types of itt_bar.
 *
 * Posted on the bus before it was written (2026-11-02 18:3x).  BTerm is
 * computationally discrete: every member is finite first-order data and its
 * equality is structural, so a convergent limit of an approximation chain
 * reaches its canonical value at a finite stage (compactness), and that value
 * is an approximant's value; a set over such a type inherits its predicate
 * (ITT predicates respect ~).  Smith's paradox needs a set over a type with
 * function members; L1's functions are lambda/fix SYNTAX inside BTerm.  This
 * is a modelling claim after Crary's admissibility analysis, not a proof, and
 * is counted as 2 prims beside itt_bar's 24.
 *)
extends Itt_bar
extends Itt_hoas_bterm

open Basic_tactics

prim adm_bterm {| intro [] |} :
   sequent { <H> >- adm{BTerm} }
   = it

prim adm_set_bterm {| intro [] |} :
   [wf] sequent { <H>; x: BTerm >- "type"{'P['x]} } -->
   sequent { <H> >- adm{ { x: BTerm | 'P['x] } } }
   = it

(*
 * Application is strict in its head (posted on the bus 2026-11-02 19:08,
 * before it was written).  In CTT's lazy operational semantics the principal
 * argument of apply is the function: f a is evaluated by first evaluating f
 * to a canonical form, so if f a converges then f converged.  Fixpoint
 * induction quantifies over an arbitrary approximant f in bar{T} (possibly
 * divergent), and this is the only way to learn that such an f halts.  It
 * says nothing about the argument.  Counted as 1 prim in the column.
 *)
prim halts_apply 'a :
   [main] sequent { <H> >- halts{'f 'a} } -->
   sequent { <H> >- halts{'f} }
   = it
