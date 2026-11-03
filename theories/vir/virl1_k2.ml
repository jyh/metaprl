(*
 * O95 VIR L1, the MetaPRL arm: K2 = (fix loop(x). loop x) 0 has no meaning,
 * written not{halts{den{k2}}} (OBJECT-L1 section 7: "not Dom" for K2).
 *
 * K2 is a 1-cycle of Phi: l1phi{E; k2} ~ E k2 for every E (lit0 is num_z,
 * whose atom value is itself, so the substituted body is k2 again).  So the
 * meaning's fixed point is typed, by itt_bar's fixpoint induction, at
 * singleton{k2} -> bar{void} (Itt_simple_singleton: every member is ~ k2;
 * {e:BTerm | e ~ k2} is not a type, since t ~ s is a type only when it
 * holds); the domain is the orbit, so adm needs only adm_fun, adm_bar and
 * adm_void.  An approximant E is applied through itt_bar's bar_apply, and
 * the lambda enters bar by bar_subtype (a function type is a value type).
 *)
extends Virl1_den
extends Itt_simple_singleton

open Basic_tactics

define unfold_k2dom : k2dom <--> singleton{k2}

define unfold_k2ty : k2ty <--> (k2dom -> bar{void})

define unfold_denfix : denfix <--> fix{E. lambda{e. l1phi{'E; 'e}}}

(* Phi sends K2 to the meaning of K2: the loop, one level. *)
interactive_rw phi_k2 : l1phi{'E; k2} <--> 'E k2

interactive_rw den_denfix : den{'e} <--> denfix 'e

interactive k2ty_type {| intro [] |} :
   sequent { <H> >- "type"{k2ty} }

interactive k2_k2dom {| intro [] |} :
   sequent { <H> >- k2 in k2dom }

(* Fixpoint induction: every approximant, and so the meaning, sends K2 into bar{void}. *)
interactive denfix_bar :
   sequent { <H> >- denfix in bar{k2ty} }

(* The meaning of K2 is a partial result that never becomes defined. *)
interactive den_k2_bar :
   sequent { <H> >- den{k2} in bar{void} }

(* OBJECT-L1 section 7, K2: its meaning is undefined. *)
interactive k2_diverges :
   sequent { <H> >- "not"{halts{den{k2}}} }
