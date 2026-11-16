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

## Status (11-16 12:21, by `date`)
`virs1_subst` 24/24 and `virs1_induct` 32/32 exported; a fresh replay of both from the `.prla` reads complete.
`s1_strong` is one refine of 289,543 primitive steps; `l1_surface_induction` follows from it at s = nil (2,448 steps).
