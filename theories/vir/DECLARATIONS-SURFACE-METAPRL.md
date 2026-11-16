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
