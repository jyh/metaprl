(*
 * O95 VIR SLang (amend-20), the MetaPRL arm: a SORTED language over a signature, built BY CONSTRUCTION the way
 * Virl1_hoas_lang builds Lang{'sop} (a Union over approximations), each approximation here a FAMILY over sorts.
 * Generic (SL3): this module names no L1 operator and no sort literal; the L1 signature lives in Vir_l1slang.
 * Representation: tools l2/slang/DESIGN.md (departures D-S1..D-S4).
 *   a signature ENTRY  (op, (result sort, sorted shape)),  a sorted shape = list of (binding depth, sort)
 *   SKids{X; sh; d}    the children as a TUPLE by sort: the j-th in X (sort_j), at binding depth d + depth_j
 *   SDom/smk/SBT       one approximation: a variable (at the variable sort vs only) or a node built from an ENTRY of the
 *                      signature and its children; the node carries the ENTRY, not its index, because Img's map must be
 *                      closed (img_type: f<||>) and so cannot read the signature (D-S4)
 *   SLang{ssig; vs; s} Union n: nat. SBT{ssig; vs; n; s}
 *)
extends Itt_hoas_destterm
extends Itt_image2
extends Itt_tunion
extends Itt_list2
extends Itt_subset2

open Basic_tactics
open Itt_list2

let resource private select +=
   intensional_wf_option, OptionIgnore

doc terms

define unfold_SEntry : SEntry <--> (o: Operator * (r: nat * list{nat * nat}))

define unfold_SSig : SSig <--> list{SEntry}

define unfold_sop : sop{'e} <--> fst{'e}

define unfold_ssort : ssort{'e} <--> fst{snd{'e}}

define unfold_sshape : sshape{'e} <--> snd{snd{'e}}

(* The binding depths of a sorted shape. *)
define unfold_sdepths : sdepths{'sh} <--> list_ind{'sh; nil; h, t, r. fst{'h} :: 'r}

(* Well formed: each entry's depths are its operator's shape, and no operator has two entries. *)
define unfold_ssig_wf : ssig_wf{'ssig} <-->
   (all e: listmem_set{'ssig; SEntry}. sdepths{sshape{'e}} = shape{sop{'e}} in list{int})
   & (all a: listmem_set{'ssig; SEntry}. all b: listmem_set{'ssig; SEntry}. ((sop{'a} = sop{'b} in Operator) => ('a = 'b in SEntry)))

define unfold_SKids : SKids{s. 'X['s]; 'sh; 'd} <-->
   list_ind{'sh; unit; h, t, r. ({k: 'X[snd{'h}] | bdepth{'k} = 'd +@ fst{'h} in int} * 'r)}

define unfold_kidl : kidl{'kids; 'sh} <-->
   (list_ind{'sh; lambda{k. nil}; h, t, r. lambda{k. fst{'k} :: ('r snd{'k})}}) 'kids

define unfold_SDomV : SDomV{'vs; 's} <--> {v: nat * nat | 's = 'vs in int}

define unfold_SDomN : SDomN{'ssig; s. 'X['s]; 's} <-->
   (d: nat * e: listmem_set{'ssig; SEntry} * {kids: SKids{s1. 'X['s1]; sshape{'e}; 'd} | ssort{'e} = 's in int})

define unfold_SDom : SDom{'ssig; 'vs; s. 'X['s]; 's} <--> SDomV{'vs; 's} + SDomN{'ssig; s. 'X['s]; 's}

define unfold_smk : smk{'x} <-->
   decide{'x; v. spread{'v; l, r. var{'l; 'r}}; t. spread{'t; d, rest. spread{'rest; e, kids. mk_bterm{'d; sop{'e}; kidl{'kids; sshape{'e}}}}}}

define unfold_SBT : SBT{'ssig; 'vs; 'n; 's} <-->
   (ind{'n; lambda{s2. void}; Y. lambda{s2. Img{SDom{'ssig; 'vs; s3. 'Y 's3; 's2}; x. smk{'x}}}}) 's

define unfold_SLang : SLang{'ssig; 'vs; 's} <--> Union n: nat. SBT{'ssig; 'vs; 'n; 's}

doc rules

interactive sentry_wf {| intro [] |} :
   sequent { <H> >- SEntry Type }

interactive ssig_type_wf {| intro [] |} :
   sequent { <H> >- SSig Type }

interactive sop_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in SEntry } -->
   sequent { <H> >- sop{'e} in Operator }

interactive ssort_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in SEntry } -->
   sequent { <H> >- ssort{'e} in nat }

interactive ssort_int_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in SEntry } -->
   sequent { <H> >- ssort{'e} in int }

interactive sshape_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in SEntry } -->
   sequent { <H> >- sshape{'e} in list{nat * nat} }

interactive_rw sdepths_nil {| reduce |} : sdepths{nil} <--> nil

interactive_rw sdepths_cons {| reduce |} : sdepths{'h :: 't} <--> fst{'h} :: sdepths{'t}

interactive_rw skids_nil {| reduce |} : SKids{s. 'X['s]; nil; 'd} <--> unit

interactive_rw skids_cons {| reduce |} :
   SKids{s. 'X['s]; 'h :: 't; 'd} <--> ({k: 'X[snd{'h}] | bdepth{'k} = 'd +@ fst{'h} in int} * SKids{s. 'X['s]; 't; 'd})

interactive_rw kidl_nil {| reduce |} : kidl{'kids; nil} <--> nil

interactive_rw kidl_cons {| reduce |} : kidl{'kids; 'h :: 't} <--> fst{'kids} :: kidl{snd{'kids}; 't}

interactive sdepths_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   sequent { <H> >- sdepths{'sh} in list{int} }

interactive ssig_wf_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   sequent { <H> >- ssig_wf{'ssig} Type }

interactive skids_wf {| intro [] |} :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   sequent { <H> >- SKids{s. 'X['s]; 'sh; 'd} Type }

interactive sdomv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- SDomV{'vs; 's} Type }

interactive sdomn_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   sequent { <H> >- SDomN{'ssig; s. 'X['s]; 's} Type }

interactive sdom_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   sequent { <H> >- SDom{'ssig; 'vs; s. 'X['s]; 's} Type }

interactive_rw sbt_reduce_base {| reduce |} : SBT{'ssig; 'vs; 0; 's} <--> void

interactive_rw sbt_reduce_step :
   'n in nat -->
   SBT{'ssig; 'vs; 'n +@ 1; 's} <--> Img{SDom{'ssig; 'vs; s2. SBT{'ssig; 'vs; 'n; 's2}; 's}; x. smk{'x}}

interactive smk_bdepth_var {| intro [] |} :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- bdepth{smk{inl{('l, 'r)}}} in nat }

interactive sbt_wf_and_bdepth {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- all s: nat. (SBT{'ssig; 'vs; 'n; 's} Type & all t: SBT{'ssig; 'vs; 'n; 's}. bdepth{'t} in nat) }

interactive sbt_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- SBT{'ssig; 'vs; 'n; 's} Type }

interactive sbt_bdepth_wf {| intro [intro_typeinf <<'t>>] |} SBT{'ssig; 'vs; 'n; 's} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in SBT{'ssig; 'vs; 'n; 's} } -->
   sequent { <H> >- bdepth{'t} in nat }

interactive slang_wf {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- SLang{'ssig; 'vs; 's} Type }

interactive slang_bdepth_wf {| intro [intro_typeinf <<'t>>] |} SLang{'ssig; 'vs; 's} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- 't in SLang{'ssig; 'vs; 's} } -->
   sequent { <H> >- bdepth{'t} in nat }

(* Act 2: monotonicity of the approximations, and the intro rules. *)

interactive skids_monotone {| intro [] |} :
   [wf] sequent { <H> >- 'sh in list{nat * nat} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   [wf] sequent { <H> >- all a: nat. ('Y['a] Type & all k: 'Y['a]. bdepth{'k} in nat) } -->
   sequent { <H> >- all a: nat. ('X['a] subtype 'Y['a]) } -->
   sequent { <H> >- SKids{s. 'X['s]; 'sh; 'd} subtype SKids{s. 'Y['s]; 'sh; 'd} }

interactive sdom_monotone {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   [wf] sequent { <H> >- all a: nat. ('X['a] Type & all k: 'X['a]. bdepth{'k} in nat) } -->
   [wf] sequent { <H> >- all a: nat. ('Y['a] Type & all k: 'Y['a]. bdepth{'k} in nat) } -->
   sequent { <H> >- all a: nat. ('X['a] subtype 'Y['a]) } -->
   sequent { <H> >- SDom{'ssig; 'vs; s. 'X['s]; 's} subtype SDom{'ssig; 'vs; s. 'Y['s]; 's} }

interactive sbt_monotone_all :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- all a: nat. (SBT{'ssig; 'vs; 'n; 'a} subtype SBT{'ssig; 'vs; 'n +@ 1; 'a}) }

interactive sbt_monotone {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- SBT{'ssig; 'vs; 'n; 's} subtype SBT{'ssig; 'vs; 'n +@ 1; 's} }

interactive sbt_subtype_slang {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- SBT{'ssig; 'vs; 'n; 's} subtype SLang{'ssig; 'vs; 's} }

interactive_rw smk_var_fold : var{'l; 'r} <--> smk{inl{('l, 'r)}}

interactive_rw smk_node_fold : mk_bterm{'d; sop{'e}; kidl{'kids; sshape{'e}}} <--> smk{inr{('d, ('e, 'kids))}}

interactive sbt_intro_var {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- var{'l; 'r} in SBT{'ssig; 'vs; 'n +@ 1; 'vs} }

interactive slang_intro_var {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- var{'l; 'r} in SLang{'ssig; 'vs; 'vs} }

interactive sbt_intro_node {| intro [] |} :
   [wf] sequent { <H> >- 'ssig in SSig } -->
   [wf] sequent { <H> >- 'vs in nat } -->
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'e in listmem_set{'ssig; SEntry} } -->
   sequent { <H> >- 'kids in SKids{s. SBT{'ssig; 'vs; 'n; 's}; sshape{'e}; 'd} } -->
   sequent { <H> >- mk_bterm{'d; sop{'e}; kidl{'kids; sshape{'e}}} in SBT{'ssig; 'vs; 'n +@ 1; ssort{'e}} }
