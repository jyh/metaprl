(*
 * O95 VIR SLang (amend-20), the MetaPRL arm, SL6: the sorts of L1SLang agree with amend-19's recognisers, both directions,
 * for type (sort 0, is_tyterm) · atom (sort 2, wfs{0}) · expression (sort 3, wfs{2}). Not under VIR_SLANG_ROOT (SL4): the
 * recognisers and their lemmas are cited here freely. The recognisers are the REAL ones, named through virl1_induct.mli
 * (D-S10: interface-only declarations, 2246bce1f).
 * => : one slang_induction at ssig1 with a motive sl6m{a; t} computed per sort (every sort's recogniser fact, so the
 *      numeral, operator and argument-list children carry what their parents' recognisers read).
 * <= : by l1_induction (amend-19) over L1Lang{sig1}.
 *)
extends Vir_l1slang

open Basic_tactics

doc terms

(* The recogniser fact per sort (the sort map is vir_l1slang's). Sort 4 has no term (no entry, not the variable sort). A pure
   operator (5, 6) carries the prim branch of wfs{0} for any argument list of its arity. *)
define unfold_sl6m : sl6m{'a; 't} <-->
   ifthenelse{beq_int{'a; 0}; is_tyterm{'t} = btrue in bool;
   ifthenelse{beq_int{'a; 1}; isNum{'t} = btrue in bool;
   ifthenelse{beq_int{'a; 2}; wfs{0; 't} = btrue in bool;
   ifthenelse{beq_int{'a; 3}; wfs{2; 't} = btrue in bool;
   ifthenelse{beq_int{'a; 4}; "false";
   ifthenelse{bor{beq_int{'a; 5}; beq_int{'a; 6}};
      (all args: BTerm. (band{wfs{1; 'args}; beq_int{length{argl{'args}}; 'a -@ 4}} = btrue in bool =>
         dest_bterm{'t; l, r. bfalse; d1, p, s1. band{opmem{'p; sig_p{sig1}}; band{wfs{1; 'args}; beq_int{length{argl{'args}}; ar{'p}}}}} = btrue in bool));
   ifthenelse{bor{beq_int{'a; 7}; bor{beq_int{'a; 8}; beq_int{'a; 9}}};
      band{wfs{1; 't}; beq_int{length{argl{'t}}; 'a -@ 7}} = btrue in bool;
   wfs{1; 't} = btrue in bool}}}}}}}

doc rules

(* wf helpers for this module's autoT (the recognisers' booleans are virl1_induct's _aux forms, which carry no tag). *)
interactive sigp1_wf {| intro [] |} :
   sequent { <H> >- sig_p{sig1} in list{Operator} }

interactive opmem1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- opmem{'o; sig_p{sig1}} in bool }

interactive argl1_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- argl{'t} in list{BTerm} }

interactive argl1_list_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- argl{'t} in list }

interactive isNum1_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum{'t} in bool }

interactive wfs1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wfs{'k; 't} in bool }

interactive ar1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- ar{'p} in int }

interactive sl6m_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- sl6m{'a; 't} Type }

(* => in one induction: every term of sort a satisfies sl6m{a}. *)
interactive l1s_recog :
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{sl6m{'a; 't}} }

(* SL6, the three => directions (slots type-> · atom-> · expr->): a term of the sort is an L1 term whose recogniser is btrue. *)
interactive sl6_type_fwd :
   [wf] sequent { <H> >- 't in L1SLang{0} } -->
   sequent { <H> >- 't in L1Lang{sig1} & is_tyterm{'t} = btrue in bool }

interactive sl6_atom_fwd :
   [wf] sequent { <H> >- 't in L1SLang{2} } -->
   sequent { <H> >- 't in L1Lang{sig1} & wfs{0; 't} = btrue in bool }

interactive sl6_expr_fwd :
   [wf] sequent { <H> >- 't in L1SLang{3} } -->
   sequent { <H> >- 't in L1Lang{sig1} & wfs{2; 't} = btrue in bool }
