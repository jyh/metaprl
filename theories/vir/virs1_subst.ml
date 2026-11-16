(*
 * O95 OBJECT-SURFACE-L1, the MetaPRL arm, §1 stage 1: SORTED SUBSTITUTION, for L1's sorted language.
 * A member of SLang{ssig; vs; a} stays a member of sort a when its outer binders are instantiated by CLOSED members of
 * the variable sort vs (slang_substl), and when it is weakened by dummy outer binders (slang_weaken). The surface
 * induction rule (virs1_induct) strengthens its motive over closing substitutions, and needs both.
 * Specialised to L1SLang (ssig1, variable sort 2): L1SLang is inside L1Lang, so inside BTerm.
 * Template: virl1_lsub (wkL, fwdL: the unsorted L1Lang versions). The node case is generic (kmap maps a child tuple).
 *)
extends Vir_l1slang
extends Vir_l1sl6

open Basic_tactics

doc terms

(* Map a function over a child tuple, keeping its shape. *)
define unfold_kmap : kmap{'kids; 'sh; c. 'f['c]} <-->
   (list_ind{'sh; lambda{k. it}; h, t, r. lambda{k. ('f[fst{'k}], 'r snd{'k})}}) 'kids

(* The CLOSED members of an L1 sort (SURFACE-E1). L1C{2}, the closed atoms, is what a closing substitution instantiates
   binders with. *)
define unfold_L1C : L1C{'k} <--> {x: L1SLang{'k} | bdepth{'x} = 0 in int}

doc rules

interactive_rw kmap_nil {| reduce |} : kmap{'kids; nil; c. 'f['c]} <--> it

interactive_rw kmap_cons {| reduce |} :
   kmap{'kids; 'h :: 't; c. 'f['c]} <--> ('f[fst{'kids}], kmap{snd{'kids}; 't; c. 'f['c]})

interactive l1c_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- L1C{'k} Type }

interactive l1c_slang {| intro [intro_typeinf <<'x>>] |} L1C{'k} :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'x in L1C{'k} } -->
   sequent { <H> >- 'x in L1SLang{'k} }

interactive l1c_bterm0 {| intro [intro_typeinf <<'x>>] |} L1C{'k} :
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'x in L1C{'k} } -->
   sequent { <H> >- 'x in BTerm{0} }

(* kidl of a mapped tuple is the mapped list. *)
interactive kidl_kmap :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   sequent { <H> >- all kids: top. kidl{kmap{'kids; 'sh; c. 'f['c]}; 'sh} ~ map{c. 'f['c]; kidl{'kids; 'sh}} }

(* A mapped tuple is a tuple at the shifted depth, when f maps each child into its sort and shifts its depth by m. *)
interactive kmap_wf 'd bind{s. 'X['s]} :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   [wf] sequent { <H> >- all a: nat. ('Y['a] Type & all k: 'Y['a]. bdepth{'k} in nat) } -->
   [wf] sequent { <H> >- 'kids in SKids{s. 'X['s]; 'sh; 'd} } -->
   [wf] sequent { <H> >- 'd +@ 'm in nat } -->
   sequent { <H> >- SAll{'kids; 'sh; a, k. squash{('f['k] in 'Y['a] & bdepth{'f['k]} = bdepth{'k} +@ 'm in int)}} } -->
   sequent { <H> >- kmap{'kids; 'sh; c. 'f['c]} in SKids{s. 'Y['s]; 'sh; 'd +@ 'm} }

(* A node whose children are in SLang is in SLang (the union's bound is the max of the children's). The bound is stated
   through an EQUAL tuple (a membership is a type only when it holds, so `kids in SKids{SBT n}` cannot be quantified);
   list{BTerm} is sqsimple, so the equality becomes a squiggle at the use. *)
interactive skids_sbt_kidl_wf 'n 'd :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'k in SKids{s. SBT{ssig1; 2; 'n; 's}; 'sh; 'd} } -->
   sequent { <H> >- kidl{'k; 'sh} in list{BTerm} }

interactive skids_l1s_kidl_wf 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'k in SKids{s. L1SLang{'s}; 'sh; 'd} } -->
   sequent { <H> >- kidl{'k; 'sh} in list{BTerm} }

interactive skids_slang_bound :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   sequent { <H> >- all kids: SKids{s. L1SLang{'s}; 'sh; 'd}. squash{exst n: nat. exst k2: SKids{s. SBT{ssig1; 2; 'n; 's}; 'sh; 'd}.
      kidl{'k2; 'sh} = kidl{'kids; 'sh} in list{BTerm}} }

interactive slang_intro_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{ssig1; SEntry} } -->
   [wf] sequent { <H> >- 'kids in SKids{s. L1SLang{'s}; sshape{'e}; 'd} } -->
   sequent { <H> >- mk_bterm{'d; sop{'e}; kidl{'kids; sshape{'e}}} in L1SLang{ssort{'e}} }

(* CHOOSING a witness tuple: when each child k (depth >= d) satisfying G has an equal member of its sort at depth
   bdepth k + m, the tuple of children has an equal tuple at depth d + m (the node case of weakening and substitution). *)
interactive skids_choose 'd 'm bind{c. 'f['c]} bind{a, k. 'G['a; 'k]} :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- 'd +@ 'm in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'kids in SKids{s. L1SLang{'s}; 'sh; 'd} } -->
   [wf] sequent { <H> >- all a: nat. all k: L1SLang{'a}. ('G['a; 'k] Type) } -->
   sequent { <H> >- all a: nat. all k: {k: L1SLang{'a} | 'd <= bdepth{'k}}. ('G['a; 'k] =>
      squash{exst w: {w: L1SLang{'a} | bdepth{'w} = bdepth{'k} +@ 'm in int}. 'w = 'f['k] in BTerm}) } -->
   sequent { <H> >- SAll{'kids; 'sh; a, k. squash{'G['a; 'k]}} } -->
   sequent { <H> >- squash{exst k2: SKids{s. L1SLang{'s}; 'sh; 'd +@ 'm}. kidl{'k2; 'sh} = map{c. 'f['c]; kidl{'kids; 'sh}} in list{BTerm}} }

(* WEAKENING by m dummy outer binders. The ∀m sits OUTSIDE an inner squash: squash does not commute with ∀, so a
   squash{∀m. ∃w} could not be built from the children's squashed facts. The motive names an EQUAL member (a membership is a type only when it holds);
   bind{m; t} is in BTerm by Virl1_lsub's wkL_all, and BTerm is sqsimple. The depth is wkL_all's. *)
interactive l1s_bind_bterm 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- bind{'m; 't} in BTerm }

interactive slang_weaken_depth 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- bdepth{bind{'m; 't}} = bdepth{'t} +@ 'm in int }

interactive slang_weaken_all :
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{(all m: nat. squash{exst w: L1SLang{'a}. 'w = bind{'m; 't} in BTerm})} }

interactive slang_weaken 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- bind{'m; 't} in L1SLang{'a} }

(* Equal depths give the same weakening. *)
interactive bindn_sq_int :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'a = 'b in int } -->
   sequent { <H> >- bind{'a; 't} ~ bind{'b; 't} }

(* substl through a variable, by a prefix s of the outer binders: before the variable's binder it stays a variable; past it,
   the variable becomes its closed instance under the binders that remain. (Through a node: Virl1_tot4's substl_mk_aux.) *)
interactive substl_var_pre :
   sequent { <H> >- all s: list. all l: nat. all r: nat. (length{'s} <= 'l => substl{var{'l; 'r}; 's} ~ var{'l -@ length{'s}; 'r}) }

interactive substl_var_post :
   sequent { <H> >- all s: list. all l: nat. all r: nat. (('l < length{'s} & length{'s} <= 'l +@ 'r +@ 1) =>
      substl{var{'l; 'r}; 's} ~ bind{('l +@ 'r +@ 1) -@ length{'s}; nth{'s; 'l}}) }

(* THE SORTED SUBSTITUTION LEMMA. Motive as for weakening: an equal member, at the right depth; substl{t; s} is in
   L1Lang (so in BTerm) by Virl1_lsub's lang_substl. *)
interactive slang_substl_all :
   sequent { <H> >- all a: nat. all t: L1SLang{'a}. squash{(all s: list{L1C{2}}. (length{'s} <= bdepth{'t} =>
      squash{exst w: {w: L1SLang{'a} | bdepth{'w} = bdepth{'t} -@ length{'s} in int}. 'w = substl{'t; 's} in BTerm}))} }

interactive slang_substl 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 's in list{L1C{2}} } -->
   sequent { <H> >- length{'s} <= bdepth{'t} } -->
   sequent { <H> >- substl{'t; 's} in L1SLang{'a} }

interactive slang_substl_depth 'a :
   [wf] sequent { <H> >- 'a in nat } -->
   [wf] sequent { <H> >- 't in L1SLang{'a} } -->
   [wf] sequent { <H> >- 's in list{L1C{2}} } -->
   sequent { <H> >- length{'s} <= bdepth{'t} } -->
   sequent { <H> >- bdepth{substl{'t; 's}} = bdepth{'t} -@ length{'s} in int }
