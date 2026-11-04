(*
 * O95 VIR L2, the MetaPRL arm: ADEQUACY of L1's meaning den (the halting direction), proved HERE (no virl1_* edit)
 * because CONS clause 3 direction (ii) needs it.  LOCAL UNCOUNTED DRAFT.
 *
 * If den{e} halts at v, e reaches a terminal e1 with retval{e1} = inl{v}.  By fixpoint induction (fix_intro) at
 * adqT1, whose codomain at e is the subset of BTerm{0} results that e reaches: adm{adqT1} by adm_fun, adm_bar and
 * adm_bterm_sub (Itt_bar_bset).  ⚠️ So Itt_bar_bset ENTERS L2's trusted base with this file (pre-announced
 * 2026-11-04 01:3x; vir: counted BESIDE Y1).  The let clause goes through bar_wdt (L1's let forces its bound
 * value with ONE weak_dest_terms, den_seq), where virl2_adeq's went through bar_spread.
 *)
extends Virl2_cons
extends Itt_bar_bset

open Basic_tactics

(* r is the result e reaches: an L1 run of e ends at a terminal e1 that returns r. *)
define unfold_adq1 : adq1{'e; 'r} <-->
   (exst e1: BTerm{0}. ((exst n: nat. l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit) & is_terminal{'e1} = btrue in bool &
      retval{'e1} = inl{'r} in BTerm{0} + unit))

(* The value a closed term returns is typed (retv0_wf's argument, for L1's retval). *)
interactive retval0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- retval{'e} in BTerm{0} + unit }

define unfold_adqS1 : adqS1{'e} <--> {r: BTerm{0} | adq1{'e; 'r}}
define unfold_adqT1 : adqT1 <--> (e: BTerm{0} -> bar{adqS1{'e}})

interactive adq1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'r in BTerm{0} } -->
   sequent { <H> >- "type"{adq1{'e; 'r}} }

interactive adqS1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "type"{adqS1{'e}} }

interactive adm_adqS1 {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- adm{adqS1{'e}} }

interactive adqT1_wf {| intro [] |} : sequent { <H> >- "type"{adqT1} }

interactive adm_adqT1 {| intro [] |} : sequent { <H> >- adm{adqT1} }

interactive adq1_bot :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- l1bot in bar{adqS1{'e}} }
