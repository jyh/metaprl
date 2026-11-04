(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 2, LOCAL UNCOUNTED DRAFT.  tc2r is total on closed
 * terms (the Tait-style motive of virl1_tot4, over L2's operators).  This part starts with the
 * well-formedness of the type readers and name-list helpers tc2r calls.
 *)
extends Virl2_semc

open Basic_tactics

(* L2 type equality is a boolean on all terms (it recurses on the two arrow components). *)
interactive ty_eq2_aux :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   sequent { <H> >- all t2: BTerm. ty_eq2{'t1; 't2} in bool }

interactive ty_eq2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't1 in BTerm } -->
   [wf] sequent { <H> >- 't2 in BTerm } -->
   sequent { <H> >- ty_eq2{'t1; 't2} in bool }

interactive no_cap_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- no_cap{'t} in bool }

interactive tc_arrow2_wf :
   [wf] sequent { <H> >- 'tfun in BTerm } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} in BTerm + unit }

interactive tc_arrow20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tfun in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm } -->
   sequent { <H> >- tc_arrow2{'tfun; 'targ} in BTerm{0} + unit }

interactive lmem_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lmem{'k; 'l} in bool }

interactive lrem_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- lrem{'k; 'l} in list{int} }

(* Tokens, three-sorted: a type placeholder, a capability placeholder, a runtime capability. *)
define unfold_tok2 : tok2{'y} <--> decide{'y; ty. a_tvar{'ty}; r. decide{'r; k. a_cvar{'k}; p. capv{'p}}}

(* The motive: tc2r lands in BTerm{0} + unit on t with ALL its outer binders instantiated by tokens,
   for every mode, name counter and live-name list. *)
define unfold_tc2rP : tc2rP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int =>
      all m: bool. all n: int. all dl: list{int}.
         tc2r{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}} in BTerm{0} + unit)

interactive tok20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tok2{'y} in BTerm{0} }

interactive toks20_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- map{y. tok2{'y}; 'l} in list{BTerm{0}} }

(* The checker on a token. *)
interactive tc2r_tok {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; tok2{'y}} in BTerm{0} + unit }

(* A variable instantiates to a token. *)
interactive tc2rP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- tc2rP{var{'l; 'r}} }
