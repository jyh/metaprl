# DECLARATIONS — OBJECT-SURFACE-L1, the MetaPRL arm

Object: vir `object-SURFACE/OBJECT-SURFACE-L1.md` (frozen at vir 5f2f9cf, blob 2e4e65d4a4f4); errata
`errata/ERRATA-SURFACE.md` (E1–E3, found at the price read, 11-15). Build GO on the Captain's word "go for both" (11-16
council; helm @104,192,363), value premise for §3 (E3(a)). Branch `mojave/vir-surface` from mojave/vir-l5 2d9a6c7f0.
Modules: `virs1_subst` (sorted substitution), `virs1_induct` (§1). No L1–L5 module is edited; nothing is a `prim`.

## The sort map (the object's §1 names → this arm)
| object | here | note |
|---|---|---|
| L1Ty, L1Num, L1Atom, L1Exp | `L1C{0}`, `L1C{1}`, `L1C{2}`, `L1C{3}` | E1: `L1C{k} = {x: L1SLang{k} \| bdepth{x} = 0 in int}` |
| L1Args | `L1C{10}` | argument list of any length |
| L1Op1, L1Op2 | `listmem_set{[not_op]; Operator}`, `listmem_set{[add … or]; Operator}` | E2: operators, the lists read off ssig1's sort-5/6 entries |
| L1Eff | `listmem_set{nil; Operator}` | E2; sort 4 has no entry in ssig1, so E3 (the e_eff premise) is vacuous |

## Departures
- **D-SU1** `s1args` is vir_l1slang's `l1args`, restated with the same body: `vir_l1slang.mli` declares no term, so
  `l1args` cannot be named outside that module (the same situation as D-S9 for argl). The E3 premise uses it.
- **D-SU2** (representation) Every "is a member" fact proved by induction is stated through an EQUAL member
  (`exst w: L1SLang{a}. w = X in BTerm`), because a membership is a type only when it holds, and so cannot be a motive or
  the body of a quantifier. `BTerm` and `list{BTerm}` are sqsimple, so the equality becomes a squiggle at the use.
- **D-SU3** (helper) `virs1_subst` restates no L1 lemma; it cites Virl1_tot4 (`substl_mk_aux`, `map_map_sq`), Virl1_lsub
  (`wkL_all`, `lang_substl`), vir_l1sl6 (`sbt1_le`, `sbt1_un_bdepth`) and vir_l1slang (`sbt1_lang_all`).
- **D-SU4** (method, no statement change) The binder premises (A4 lam, A5 fix, E2 let) carry the hypothesis
  `a_lam{ty; x. e x} in L1Atom` (resp. a_fix, e_let), which is a type only when it holds, so they cannot be turned into
  formulas (`assumT`), and `cutMem` gives only an extensional `e = λx.F` that does not reach under `bind`. They are used
  through `letAtT` (Itt_pairwise `let_rule`, part of Itt_theory): it introduces `ty`, `e` with `s ~ x` and rewrites the
  context, after which `nthAssumT` matches the premise sequent itself (lemmas `s1_use_a4`, `s1_use_e2`, `s1_use_a5`).
  The statement of `l1_surface_induction` is as frozen; E3 (e_eff) needs no such lemma because sort 4 is empty.
- **D-SU5** (helpers, all derived) `substl_mk_len`, `s1_kid0_mem`, `s1_kid0`, `s1_kid0_e`, `s1_eta`, `s1_eta2`,
  `s1_bind_mem`, `s1_snoc`, `s1_body1`, `s1_body2`, `s1_fun2`: a child's closed substitution, its IH at the closing
  substitution, eta for binder children (`bind_eta`, `bind_vec_eta`, `substl_append_right`), and the snoc of `all_list`.

- **D-SU6** (§3, form (a) of SURFACE-E3, the Captain's choice) `s3_let_atom` (virs3_probe): for `ty in L1Ty`, `a in L1Atom`,
  `e2 in L1Atom -> L1Exp` and the value premise `aeval{a} = inl{a} in BTerm + unit`,
  `den{e_let{ty; e_ret{a}; x. e2 x}} = den{e2 a} in bar{BTerm{0}}`; no mk_bterm or bdepth in the statement. "Well-typed" is
  read as the surface SORTS (L1Ty, L1Atom, L1Atom -> L1Exp); no typing judgement is a premise, because the proof uses none
  (the theorem is the stronger for it; §2's typing judgement does not exist yet). The value premise is an equality in
  `BTerm + unit` (aeval's type, Virl1_tot `aeval_wf`), turned into a squiggle by sqsimple (lemma `s3_aeval_sq`). The proof
  is computation: den_let, den_ret, reduceDecideInl, unfold_den_seq, Virl1_dent `wdt_val` (forcing a closed term), reduce_subst,
  den_wf. Control: with the value step removed the proof stops at the force (`weak_dest_terms` over an unevaluated
  `aeval{a}`), which is where SURFACE-E3 separates form (a) from form (b).

- **D-SU7** (§2, design (A), posted 12:33 and read by maestro and vir, no prediction departs) `virs2_safe`. The judgement is
  `styp{e; tau} := tc{btrue; e} = inl{tau} in BTerm{0} + unit`, which is the arm's checker in expression mode. A step, a run and
  "terminal or steps" are named (`l1steps`, `l1reach`, `l1final`). The tie to the existing theorems is `s2_tyok_all`: every
  `L1SLang` term is `tyok`, so the sorts already put a type term in every type position. It is one `slang_induction` at ssig1
  (36 entries, the sl6 machinery), 366,642 primitive steps. With the definition, that lemma carries virl1_pres's preservation,
  progress, safety and determinism to `s2_preservation`, `s2_progress`, `s2_safety` and `s2_determinism` over closed `e: L1Exp`,
  `tau: L1Ty`. No statement names mk_bterm, bdepth, BTerm, L1Lang or tyok. `BTerm` and `tyok` remain inside the definitions;
  this is vir's report 1 (ERRATA SURFACE-E4).
  - `s2_preservation` takes the step's result as `e1: L1Exp`, so it does not by itself claim that L1Exp is closed under a step.
    That closure is a separate item: progress with a witness in L1Exp.
  - `s2_determinism` concludes `e1 = e2 in L1Exp`.
  - The per-form rules come next (vir's report 2). Binder rules take the HOAS form (vir's report 3). Introduction for a binder needs the converse of
    virl1_tsub's token replacement; until that lemma exists, it is declared NOT DERIVED. e_eff gets a negative rule (tc gives inr on eff).

- **D-SU8** (§2, the per-form rules; vir's report 2) `virs2_rules`: 25 rules, all grounded.
  - The atom judgement is `atyp{a; tau} := tc{bfalse; a} = inl{tau} in BTerm{0} + unit`.
  - TYPING RULES on surface forms, with no SU2 token in any statement: `r_ret`, `r_app`, `r_if`; `r_num_z`, `r_num_b0`, `r_num_b1`,
    `r_num_neg`, `r_true`, `r_false`; `r_not`; and one rule per binary operator: `r_add`, `r_sub`, `r_mul`, `r_lt`, `r_le`, `r_eq`, `r_and`, `r_or`.
    Operators get a rule each rather than one through `pty`, so no `BTerm` appears in a premise.
  - INVERSION: `r_ret_inv`.
  - e_eff: `r_eff_none` (not styp of any e_eff whose operator is in L1Eff) holds VACUOUSLY. L1Eff is empty because ssig1 has no
    sort-4 entry (E2/E3), so no e_eff is a surface expression. The checker's own clause (inr on eff) is not what the proof uses.
  - Helper: `s2_tyeq_all` (ty_eq is reflexive on every sort-0 term; one slang_induction, 356,806 steps) and `s2_ty_refl`.
  - NOT YET (HOAS binder rules, vir's report 3): inversion for let, lam and fix, derivable from virl1_tsub; introduction for them
    needs the converse token lemma. Until those exist, both are declared not derived.
    (SUPERSEDED: inversion was derived in D-SU9 at 13:4x; introduction was derived in D-SU10 at 14:2x.)

- **D-SU9** (§2, binder rules in HOAS form; vir's report 3). Modules `virs2_bind`, `virs2_lam`, `virs2_fix`: 14 rules, all grounded.
  - INVERSION is proved for every binder, with no token in any statement:
    - `r_let_inv_e1`: styp of a let ⇒ styp of its bound expression at the declared type.
    - `r_let_inv_body`: styp of a let ⇒ ∀x: L1Atom. atyp{x; t1} ⇒ styp{e2 x; t2}.
    - `r_lam_inv`: atyp of a lam at ty_arrow{t1; t2} ⇒ ∀x. atyp{x; t1} ⇒ styp{e x; t2}.
    - `r_fix_inv`: atyp of a fix at the arrow ⇒ ∀f x. atyp{f; arrow} ⇒ atyp{x; t1} ⇒ styp{e f x; t2}.
    Each rests on virl1_tsub's `subst_lemma` / `subst_lemma2` (token → typed atom keeps inl).
  - The body facts (BTerm, depth, tyok) come out of the node through itt_hoas_bterm_wf's `mk_bterm_wf_forward2` and `bind0_is_top`
    (`s2_let_body`, `s2_lam_body`, `s2_fix_body`). Helpers: `ite_inl_inv`, `s2_arrow_inj` (outl plus ty_eq), `s2_atom_tyok`, `atyp_wf_arrow`.
  - The point lemmas (`r_*_body_at`) take the atom as a rule variable, so no tactic names an introduced binder (LESSONS B-trap: dT renames).
  - INTRODUCTION for let, lam and fix is NOT DERIVED. It needs the converse of token replacement (a typed atom → its token keeps inl),
    which the arm does not have. Priced at 0.2–0.4 seat-day (Tait-style, the mirror of virl1_tsub).
    (SUPERSEDED 11-16 14:2x: introduction is now DERIVED, D-SU10.)

- **D-SU10** (§2, binder INTRODUCTION; row 716). Modules `virs2_rsub` (22 rules) and `virs2_intro` (16 rules), all grounded.
  - THE CONVERSE TOKEN LEMMA (`virs2_rsub`): `rsubst_lemma` / `rsubst_lemma2`. In a tyok body of one or two binders, the binder's token may
    REPLACE a closed v with tc{bfalse; v} = inl{ty}, and every inl result of tc is kept.
    - ONE PREMISE BEYOND THE FORWARD LEMMA: `ratom{v}` (expression-mode tc, tcRest and tcArgs at v give inr). It is semantically redundant
      for an atom-typed v (its operator is an atom operator). It is stated, not derived, and every witness discharges it by computation.
    - Method: virl1_tsub's case lemmas are direction-free and are reused. Its motives, uses, prim case, node cases and induction are a
      textual rename of its proof trees (rsubP_mk is 120,669 primitive steps). The variable case is new (`rvar_core`, `rrest_core`,
      `rargs_core`), as is `ragree_snoc`.
  - EVERY L1 TYPE HAS AN ATOM (`s2_inhab_all`, by `l1_surface_induction`): num_z, a_true, and a_lam{t1; x. e_ret{w}} with w an atom of t2.
    Introduction needs this because the HOAS premise (all x: L1Atom. atyp{x; t1} ⇒ …) has to be instantiated at some atom. Their sorted
    memberships are built through virs1_subst's `slang_intro_node` (`s2_node_l1c`).
  - INTRODUCTION, with no token in any statement:
    - `r_let_intro`: styp{e1; t1} and ∀x: L1Atom. atyp{x; t1} ⇒ styp{e2 x; t2} give styp{e_let{t1; e1; x. e2 x}; t2}.
    - `r_lam_intro`: ∀x. atyp{x; t1} ⇒ styp{e x; t2} gives atyp{a_lam{t1; y. e y}; ty_arrow{t1; t2}}.
    - `r_fix_intro`: ∀f x. atyp{f; arrow} ⇒ atyp{x; t1} ⇒ styp{e f x; t2} gives atyp{a_fix{…}; ty_arrow{t1; t2}}.
    Their side premises are the same memberships as the inversion rules (the node in its sort, the types in L1Ty, the body as a function).
  - MUTANT (red backwards): when r_let_intro's body premise types at t1 instead of t2, and r_lam_intro's binder at t2 instead of t1,
    exactly those two rules go incomplete (14/16) on the same script. No mutant was run for the converse lemma: its extra premise
    is redundant, so dropping it would not falsify the statement.

- **D-SU11** (§2, row 717, optional: L1Exp IS CLOSED UNDER A STEP). Module `virs2_step`: 27 rules, all grounded.
  - THE THEOREM: `s2_step_exp`: for e in L1Exp and e1 in BTerm{0}, l1step{e} = inl{e1} gives e1 in L1Exp. So the e1 premise of
    `s2_preservation` (D-SU7) is discharged by the step itself, and a run of l1steps from a surface expression stays in L1Exp.
    It is the corollary of `s2_step_all` (by `l1_surface_induction`), whose motive also says a returned value is an atom:
    retval{e} = inl{v} gives v in L1Atom. The let-ret step needs that second half for the bound expression.
  - THE VALUES (15 rules, h179): every value aeval gives of an atom is an atom (`s2_aeval_all`, `s2_aeval_atom`), through the
    numerals, vencn/venc/vbool and interp.
  - THE LET NODE'S SORTED BODY (no SLang node inversion existed in the arm, D-SU9): `s2_let_entry` (the let entry is the only
    ssig1 entry at let_op; a 36-way split of the signature), `s2_let_kid_sbt` (an SBT{n} node of sort 3 equal to a let node has its
    third child in L1SLang{3}; the variable arm is empty because the variable sort is 2), `s2_let_kid`, `s2_let_body_sort`.
    Helper `s2_sbt_bterm`.
  - THE LET NODE, CONSTRUCTED: `s2_let_exp` (by virs2_intro's `s2_node_l1c` at the let entry) and `s2_let_swap` (a let with a
    new bound expression in L1Exp is in L1Exp again).
  - THE CLOSURE: `s2_retval0_wf` (retval of a closed term is in BTerm{0} + unit; the arm had no such wf rule), `s2_appval_all` /
    `s2_appval_exp` (only lam and fix apply, and their results are surface expressions), `s2_step_all`, `s2_step_exp`.
  - No statement elsewhere changes; no prediction is asked of this row (vir 15:06: row 717 is unpredicted).
  - MUTANT (red backwards): stating the let entry's third child at depth 0 instead of 1 leaves `s2_let_entry` and its consumer
    `s2_let_kid_sbt` incomplete (25/27) on the same script; restored by sha and re-run 27/27.

## Status (11-16 16:20, by `date`)
§2 row 717: `virs2_step` 27/27, all grounded on a clean replay (reset + all.mp + check_all); exported 16:16, a fresh replay from the .prla 27/27.
§2: `virs2_safe` 15/15 and `virs2_rules` 25/25 complete, all grounded; plus `virs2_bind` 5/5, `virs2_lam` 5/5, `virs2_fix` 4/4; all grounded; the five exported together 13:49 (one lock hold); a fresh replay of each from its .prla is complete (6ba475a00).
§3: `virs3_probe` 2/2, both grounded; exported 12:32, a fresh replay from the .prla 2/2 (82d96343e).
`virs1_subst` 24/24 and `virs1_induct` 32/32 exported; a fresh replay of both from the `.prla` reads complete.
`s1_strong` is one refine of 289,543 primitive steps; `l1_surface_induction` follows from it at s = nil (2,448 steps).
