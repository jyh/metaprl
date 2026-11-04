(*
 * O95 VIR L2, the MetaPRL arm: ADEQUACY of den2 (OBJECT-L2 s6, DECLARATIONS D4), the halting direction,
 * LOCAL UNCOUNTED DRAFT (it rests on itt_bar_res's adm_res_set, posted 2026-11-04 00:4x before it was written,
 * which a non-author pass has not read).
 *
 * If den2c{c} halts, c reaches a terminal configuration (ret a, s') with aeval2 a = v and den2c{c} = (v, s').
 * By fixpoint induction (fix_intro) at the type adqT, whose codomain at c is the subset of results that c
 * reaches: adm{adqT} by adm_fun, adm_bar and adm_res_set.  The let clause uses the NON-dependent bar_spread:
 * the value and the store each carry a run of the first configuration to a terminal, and by determinism
 * (l2iter stops at a terminal) the two runs end at the same terminal.
 *)
extends Virl2_den
extends Virl2_rules
extends Itt_bar_res

open Basic_tactics

(* r is the result c reaches: a run of c ends at a terminal c1 whose value is fst r and whose store is snd r
 * (the triple's own notion of a terminal value, retv). *)
define unfold_adq : adq{'c; 'r} <-->
   (exst c1: BTerm{0} * Store. (reach{'c; 'c1} & is_terminal{fst{'c1}} = btrue in bool &
      retv{fst{'c1}} = inl{fst{'r}} in BTerm + unit & snd{'c1} = snd{'r} in Store))

(* The results c reaches, and the fixpoint-induction type: a partial meaning whose every halting result is reached. *)
define unfold_adqS : adqS{'c} <--> {r: BTerm{0} * Store | adq{'c; 'r}}
define unfold_adqT : adqT <--> (c: (BTerm{0} * Store) -> bar{adqS{'c}})

interactive adq_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'r in BTerm{0} * Store } -->
   sequent { <H> >- "type"{adq{'c; 'r}} }

interactive adqS_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- "type"{adqS{'c}} }

interactive adm_adqS {| intro [] |} :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- adm{adqS{'c}} }

interactive adqT_wf {| intro [] |} : sequent { <H> >- "type"{adqT} }

interactive adm_adqT {| intro [] |} : sequent { <H> >- adm{adqT} }

(* Divergence is in every adqS (fix_id_bar at an admissible type). *)
interactive adq_bot :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- l1bot in bar{adqS{'c}} }

(* A partial member of adqT, applied. *)
interactive adq_app 'E :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- 'E 'c in bar{adqS{'c}} }

(* A result of the configuration c steps to is a result of c. *)
interactive adq_front 'c1 :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 't in bar{adqS{'c1}} } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 't in bar{adqS{'c}} }

(* THE CONTINUATION CLAUSE (app, if, eff): E at the configuration c steps to. *)
interactive adqk 'c :
   [wf] sequent { <H> >- 'E in bar{adqT} } -->
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l2step{'c} ~ 'r } -->
   sequent { <H> >- den2k{'E; 'r} in bar{adqS{'c}} }

(* THE FIXPOINT INDUCTION: den2's fix is a partial member of adqT. *)
interactive den2_fix_adq : sequent { <H> >- fix{E. lambda{c. den2phi{'E; 'c}}} in bar{adqT} }

(* ADEQUACY, the halting direction. *)
interactive den2_adequate :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   sequent { <H> >- halts{den2c{'c}} } -->
   sequent { <H> >- adq{'c; den2c{'c}} }
