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

(* The <= motive: each recogniser at btrue puts the term in its sort; an argument list is also placed by its length. A
   membership is a type only where it holds, so this is no type family; lang_elim does not ask for one. *)
define unfold_sl6b : sl6b{'t} <-->
   ((is_tyterm{'t} = btrue in bool) => ('t in L1SLang{0})) &
   (((isNum{'t} = btrue in bool) => ('t in L1SLang{1})) &
   (((wfs{0; 't} = btrue in bool) => ('t in L1SLang{2})) &
   (((wfs{2; 't} = btrue in bool) => ('t in L1SLang{3})) &
    ((wfs{1; 't} = btrue in bool) => (('t in L1SLang{10}) &
       (((length{argl{'t}} = 0 in int) => ('t in L1SLang{7})) &
       (((length{argl{'t}} = 1 in int) => ('t in L1SLang{8})) &
        ((length{argl{'t}} = 2 in int) => ('t in L1SLang{9})))))))))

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

(* <= helpers: the approximations are monotone in the level, and a node over children of known sorts is in its entry's sort
   (stated per number of children; the entry's shape is given as a squiggle so the children's sorts are rule arguments). *)
interactive sbt1_le :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- 'm <= 'n } -->
   sequent { <H> >- SBT{ssig1; 2; 'm; 's} subtype SBT{ssig1; 2; 'n; 's} }

interactive sbt1_un_bdepth 's :
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in Union n: nat. SBT{ssig1; 2; 'n; 's} } -->
   sequent { <H> >- bdepth{'t} in int }

interactive sbt1_bdepth_int {| intro [intro_typeinf <<'t>>] |} SBT{ssig1; 2; 'n; 's} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in SBT{ssig1; 2; 'n; 's} } -->
   sequent { <H> >- bdepth{'t} in int }

interactive l1s_node0 'e :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [aux] sequent { <H> >- sshape{'e} ~ nil } -->
   [aux] sequent { <H> >- 'op ~ sop{'e} } -->
   [aux] sequent { <H> >- 's = ssort{'e} in int } -->
   sequent { <H> >- mk_bterm{'d; 'op; nil} in L1SLang{'s} }

interactive l1s_node1 'e 'a1 'b1 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'a1 in nat } -->
   [wf] sequent { <H> >- 'b1 in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [aux] sequent { <H> >- sshape{'e} ~ (('a1, 'b1) :: nil) } -->
   [aux] sequent { <H> >- 'op ~ sop{'e} } -->
   [aux] sequent { <H> >- 's = ssort{'e} in int } -->
   sequent { <H> >- 'k1 in L1SLang{'b1} } -->
   sequent { <H> >- bdepth{'k1} = 'd +@ 'a1 in int } -->
   sequent { <H> >- mk_bterm{'d; 'op; 'k1 :: nil} in L1SLang{'s} }

interactive l1s_node2 'e 'a1 'b1 'a2 'b2 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'a1 in nat } -->
   [wf] sequent { <H> >- 'b1 in nat } -->
   [wf] sequent { <H> >- 'a2 in nat } -->
   [wf] sequent { <H> >- 'b2 in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [aux] sequent { <H> >- sshape{'e} ~ (('a1, 'b1) :: ('a2, 'b2) :: nil) } -->
   [aux] sequent { <H> >- 'op ~ sop{'e} } -->
   [aux] sequent { <H> >- 's = ssort{'e} in int } -->
   sequent { <H> >- 'k1 in L1SLang{'b1} } -->
   sequent { <H> >- bdepth{'k1} = 'd +@ 'a1 in int } -->
   sequent { <H> >- 'k2 in L1SLang{'b2} } -->
   sequent { <H> >- bdepth{'k2} = 'd +@ 'a2 in int } -->
   sequent { <H> >- mk_bterm{'d; 'op; 'k1 :: 'k2 :: nil} in L1SLang{'s} }

interactive l1s_node3 'e 'a1 'b1 'a2 'b2 'a3 'b3 :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 'a1 in nat } -->
   [wf] sequent { <H> >- 'b1 in nat } -->
   [wf] sequent { <H> >- 'a2 in nat } -->
   [wf] sequent { <H> >- 'b2 in nat } -->
   [wf] sequent { <H> >- 'a3 in nat } -->
   [wf] sequent { <H> >- 'b3 in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [aux] sequent { <H> >- sshape{'e} ~ (('a1, 'b1) :: ('a2, 'b2) :: ('a3, 'b3) :: nil) } -->
   [aux] sequent { <H> >- 'op ~ sop{'e} } -->
   [aux] sequent { <H> >- 's = ssort{'e} in int } -->
   sequent { <H> >- 'k1 in L1SLang{'b1} } -->
   sequent { <H> >- bdepth{'k1} = 'd +@ 'a1 in int } -->
   sequent { <H> >- 'k2 in L1SLang{'b2} } -->
   sequent { <H> >- bdepth{'k2} = 'd +@ 'a2 in int } -->
   sequent { <H> >- 'k3 in L1SLang{'b3} } -->
   sequent { <H> >- bdepth{'k3} = 'd +@ 'a3 in int } -->
   sequent { <H> >- mk_bterm{'d; 'op; 'k1 :: 'k2 :: 'k3 :: nil} in L1SLang{'s} }

(* Reading a sort off sl6b (the IH of the <= induction). *)
interactive sl6b_0 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- is_tyterm{'t} = btrue in bool } --> sequent { <H> >- 't in L1SLang{0} }
interactive sl6b_1 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- isNum{'t} = btrue in bool } --> sequent { <H> >- 't in L1SLang{1} }
interactive sl6b_2 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{0; 't} = btrue in bool } --> sequent { <H> >- 't in L1SLang{2} }
interactive sl6b_3 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{2; 't} = btrue in bool } --> sequent { <H> >- 't in L1SLang{3} }
interactive sl6b_10 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{1; 't} = btrue in bool } --> sequent { <H> >- 't in L1SLang{10} }
interactive sl6b_7 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{1; 't} = btrue in bool } --> sequent { <H> >- length{argl{'t}} = 0 in int } --> sequent { <H> >- 't in L1SLang{7} }
interactive sl6b_8 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{1; 't} = btrue in bool } --> sequent { <H> >- length{argl{'t}} = 1 in int } --> sequent { <H> >- 't in L1SLang{8} }
interactive sl6b_9 :
   sequent { <H> >- sl6b{'t} } --> sequent { <H> >- wfs{1; 't} = btrue in bool } --> sequent { <H> >- length{argl{'t}} = 2 in int } --> sequent { <H> >- 't in L1SLang{9} }

(* Small arithmetic on a list length (the cons cases of <=). *)
interactive len_succ_ne0 'l :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} +@ 1 = 0 in int } -->
   sequent { <H> >- 'C }

interactive len_succ_1 :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} +@ 1 = 1 in int } -->
   sequent { <H> >- length{'l} = 0 in int }

interactive len_succ_2 :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} +@ 1 = 2 in int } -->
   sequent { <H> >- length{'l} = 1 in int }

(* <= in one induction: lang_elim over L1Lang (it asks no type family of its motive), the operator found by splitting
   each recogniser's computed ifthenelse. *)
interactive l1s_recog_bwd 'H :
   sequent { <H>; t: L1Lang{sig1}; <J['t]> >- sl6b{'t} }

(* SL6, the three <= directions (slots type<- · atom<- · expr<-). *)
interactive sl6_type_bwd :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- is_tyterm{'t} = btrue in bool } -->
   sequent { <H> >- 't in L1SLang{0} }

interactive sl6_atom_bwd :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- wfs{0; 't} = btrue in bool } -->
   sequent { <H> >- 't in L1SLang{2} }

interactive sl6_expr_bwd :
   [wf] sequent { <H> >- 't in L1Lang{sig1} } -->
   sequent { <H> >- wfs{2; 't} = btrue in bool } -->
   sequent { <H> >- 't in L1SLang{3} }
