(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §2: L1 SAFETY IN SURFACE SYNTAX (design (A), declared D-SU7).
 * The typing judgement styp{e; tau} is the arm's checker in expression mode (tc).  A sorted surface term is tyok
 * (s2_tyok_all), so the tie to the existing theorems is that lemma plus the definition: nothing proved is thrown away.
 * A step and a run are named (l1steps, l1reach, l1final), so the four theorems below (over closed e: L1Exp, tau: L1Ty,
 * from virl1_pres) name no mk_bterm, bdepth, BTerm, L1Lang or tyok.  The checker enters a binder with an a_tvar token,
 * which is not an L1Atom; the per-form rules for binders are stated in HOAS form (all x: L1Atom. ...), never with a token.
 *)
extends Virs1_induct
extends Virl1_pres

open Basic_tactics

doc terms

(* THE JUDGEMENT: e has type tau. *)
define unfold_styp : styp{'e; 'tau} <--> (tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit)

(* e steps to e1; e reaches e1 in n steps; e is terminal or steps. *)
define unfold_l1steps : l1steps{'e; 'e1} <--> (l1step{'e} = inl{'e1} in BTerm{0} + unit)
define unfold_l1reach : l1reach{'n; 'e; 'e1} <--> (l1iter{'n; 'e} = inl{'e1} in BTerm{0} + unit)
define unfold_l1final : l1final{'e} <--> (bor{is_terminal{'e}; stepsB{'e}} = btrue in bool)

(* The tyok induction's motive: tyok, plus what a parent's type check reads of a child (a type term at sort 0, a node at
   the operator sorts 5 and 6). *)
define unfold_tkm : tkm{'a; 't} <-->
   ((tyok{'t} = btrue in bool) & ((ifthenelse{beq_int{'a; 0}; is_tyterm{'t} = btrue in bool; "true"}) &
    (ifthenelse{bor{beq_int{'a; 5}; beq_int{'a; 6}}; is_node{'t} = btrue in bool; "true"})))

doc rules

interactive tkm_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tkm{'a; 't} Type }

(* EVERY SORTED SURFACE TERM IS tyok: the sorts already put a type term in every type position. *)
interactive s2_tyok_all :
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{tkm{'a; 't}} }

interactive s2_exp_tyok :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   sequent { <H> >- tyok{'e} = btrue in bool }

(* The surface sorts inside the old world (the bridge every theorem below uses). *)
interactive s2_exp_lang :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   sequent { <H> >- 'e in L1Lang{sig1} }

interactive s2_exp_depth :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   sequent { <H> >- bdepth{'e} = 0 in int }

interactive s2_exp_bterm :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   sequent { <H> >- 'e in BTerm{0} }

interactive s2_ty_bterm :
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- 'tau in BTerm{0} }

interactive styp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- styp{'e; 'tau} Type }

interactive l1steps_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   sequent { <H> >- l1steps{'e; 'e1} Type }

interactive l1reach_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   sequent { <H> >- l1reach{'n; 'e; 'e1} Type }

interactive l1final_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   sequent { <H> >- l1final{'e} Type }

(* PRESERVATION: a step of a typed surface expression to a surface expression keeps its type. *)
interactive s2_preservation 'e :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   sequent { <H> >- styp{'e; 'tau} } -->
   sequent { <H> >- l1steps{'e; 'e1} } -->
   sequent { <H> >- styp{'e1; 'tau} }

(* PROGRESS: a typed surface expression is terminal or steps. *)
interactive s2_progress 'tau :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   sequent { <H> >- styp{'e; 'tau} } -->
   sequent { <H> >- l1final{'e} }

(* SAFETY: whatever a typed surface expression reaches is terminal or steps. *)
interactive s2_safety 'n 'e 'tau :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'tau in L1Ty } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   sequent { <H> >- styp{'e; 'tau} } -->
   sequent { <H> >- l1reach{'n; 'e; 'e1} } -->
   sequent { <H> >- l1final{'e1} }

(* DETERMINISM: a surface expression steps to at most one expression. *)
interactive s2_determinism 'e :
   [wf] sequent { <H> >- 'e in L1Exp } -->
   [wf] sequent { <H> >- 'e1 in L1Exp } -->
   [wf] sequent { <H> >- 'e2 in L1Exp } -->
   sequent { <H> >- l1steps{'e; 'e1} } -->
   sequent { <H> >- l1steps{'e; 'e2} } -->
   sequent { <H> >- 'e1 = 'e2 in L1Exp }
