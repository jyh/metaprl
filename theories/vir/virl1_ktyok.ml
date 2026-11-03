(*
 * O95 VIR L1, the MetaPRL arm: the five programs pass the type-position check
 * (tyok, virl1_subst), by computation.  OBJECT-L1 section 2's grammar has no
 * variables in types; this is that fact for K1-K5, an addition to step 2's
 * well-formedness that the substitution lemma (virl1_tsub) needs.
 *)
extends Virl1_tsub

open Basic_tactics

interactive tyok_k2 :
   sequent { <H> >- tyok{k2} = btrue in bool }
