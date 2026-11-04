# DECLARATIONS — L1, MetaPRL arm (dated additions; base ec912bd80 = L1-closed)

Representation deviations of the MetaPRL arm's L1 from OBJECT-L1, declared for scoring. Each entry is dated, and none
edits a `virl1_*` definition, rule or stored proof.

## N1 · Numerals are binary terms, and the literal set is larger than ℤ (declared 2026-11-03, vir's ruling (5) of 18:08)
- OBJECT-L1's integer literal is `n ∈ ℤ`. The arm's literal is a TERM built from `num_z`, `num_b0{k}`, `num_b1{k}`,
  `num_neg{k}` (`virl1_syntax`), decoded by `vdec` and encoded by `venc` (`virl1_eval`).
- The set is a strict superset: `num_b0{num_z}` is a well-formed literal, decodes to 0, and differs from `num_z` as a
  term. Proved in one direction only: `vdec{venc{i}} = i` (`vdec_venc`); there is no `venc{vdec{k}} = k`, which is false.
- Arithmetic results are canonical: every computed integer literal is `venc` of an integer (`interp`, reached from `aeval`).
- **Where 0 and 00 come apart:** any theorem that equates VALUES AS TERMS (`= … in BTerm{0}`) rather than as integers.
  At this arm's heads (L1 3772fdf7e, L2 a99bea205), no counted theorem compares a program's meaning to a literal: `den_sound` / `den2_sound`
  equate a configuration's meaning with its successor's, and a step either keeps a literal as written or replaces an
  arithmetic node by `venc`'s output, so they hold for every literal, canonical or not. The acceptance-program meanings
  (Y6: 7 · 5 · 55) are not yet built on this arm; when they are, a program written with a non-canonical literal has a
  term meaning that differs from the canonical one, and that limit rides beside them.
- **AMENDMENT 2026-11-04 (U2 KC3 (d)(3) of the sixth pass; the text above is left as declared):** the sentence "no counted
  theorem compares a program's meaning to a literal" becomes FALSE when L2's `den2_adequate` (virl2_adeq, local 11a8e8737) is
  counted: it equates the meaning's value with the reached terminal's `retv` AS TERMS (in BTerm + unit). It holds for every
  literal, canonical or not, because both sides are the same run's term; the 0-vs-00 limit rides beside it: adequacy says the
  meaning and the run agree on the TERM, and says nothing about two literals with one integer reading.

## N2 · The three-sorted induction rule `l1_induction` (amend-19), in the arm's representation (declared 2026-11-03)
Module `virl1_induct` (new; appended to MetaprlInfo). Against amend-19's statement:
- **Depth is the term's own binding depth.** Predicates take a term, not a pair (n, t); each premise states its
  children's depths as equations (`bdepth{'k} = 'd`, `'d +@ 1`, `'d +@ 2` under binders).
- **Types are a sort of terms.** The first conclusion is `∀t ∈ L1Lang{sig1}. is_tyterm{t} = btrue ⇒ Pt[t]`, not ∀τ.
  The atom and expression conclusions read wf as `wfs{0; t}` and `wfs{2; t}` (`wfs{1; ·}` is the argument-list sort).
- **Three [wf] premises** (`Pt`, `Pa`, `Pe` are type families over `L1Lang{sig1}`): MetaPRL needs them to form the
  motive; they carry no mathematical content.
- **T1 is two premises** (int, bool). **A2 is one premise per literal form**: num_z, num_b0, num_b1, num_neg, true,
  false; the three with a child carry `isNum{k}` and no IH (a literal's child is a literal, not an atom).
- **A1 holds at every variable** `var{l; r}`; scope is the depth, implicit.
- **A3 is ONE premise for all of P** (`opmem{p; sig_p{sig1}}`), with the arity as `length{argl{args}} = ar{p}` and the
  IH as `all_list{argl{args}; a. Pa[a]}` over the argument list, which is itself an L1 term.
- **E3 is present** with `opmem{o; sig_o{sig1}}`; on sig1, `sig_o{sig1} = nil`, so it is vacuous on L1's programs.
- **Every IH carries its sort premise** (`is_tyterm{·} = btrue`, `wfs{k; ·} = btrue` beside `P·[·]`): the strong rule,
  the fork (A) the helm concurred with on 2026-11-03 20:45.
- Auxiliary definitions, all in the new module: `opmem`, `ar`, `isNum`, `argl`, `wfs`. 0 prims.
