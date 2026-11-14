# O95 L5 — DECLARATIONS of the MetaPRL arm (amend-24), before its first L5 file

Written 2026-11-13 by mojave (the MetaPRL arm), on branch `mojave/vir-l5` of a local metaprl clone (push disabled), on parent
**d257d2f29** = the arm's L4-closed sha (RESULTS-10's MetaPRL column; LV1's base). This file is the branch's first L5 artifact: at
its commit no `virl5_*` file exists, and `git log --all -S` in this clone reads 0 commits each for `virl5`, `L1prime` and `tc5m`
(control `virl4` reads 79).

**What the arm had read when it wrote this:** `object-L5/OBJECT-L5.md` at its pin (vir a35589c, blob fd022757),
`errata/ERRATA-L5.md` (L5-E1) and `predictions/PREDICTIONS-amend-24.md` at vir origin/master; RESULTS-7 and RESULTS-10 (their
MetaPRL columns, for the price); its own L2 and L4 files and declarations. **NOT read:** any file under vir's `l1/`…`l4/`,
`lean/`, `deflate/` or `compiler/`, any Lean L5 file or declaration, and the second paragraph of vir's 11-13 11:2x post (vir's
own V-F5 notice). The arm's price post (bus @101,647,530) was written before this file and is quoted in G7.

## G0. Where L5 lives, and the no-edit rule (LV1)
- Files: `theories/vir/virl5_*.ml` (+ `.prla`) on `mojave/vir-l5`. Planned, in chain order: `virl5_sig` (Σ₅: the annotated
  arrow, the call binder, the lending return) · `virl5_step` (⟶₅) · `virl5_typing` (⊢₅) · `virl5_cons` (CE, LV3) ·
  `virl5_lib` (the five routines as ⊢₅ terms) · `virl5_triple` (the routine triples, LV7) · `virl5_router` (part 3, declared
  separately before its first file, G6). `virl5_sem` (semantic typing, LV4) only if the pace ruling keeps it (G7).
- **L1′ is a NEW type former and a NEW judgement with an embedding of ⊢₂, NOT an edit of L2's types** (amend-24's owed choice).
  No `virl1_*` … `virl4_*` file is edited. Every L5 module is `virl5_*`; a module may be split.
- LV2: everything DEFINED (`define` + `interactive`); 0 `prim` in any `virl5_*`. No framework file is added; if one is needed
  it is declared here first, as an amendment, and counted beside.

## G1. Σ₅: the syntax (OBJECT-L5 J1 (a) as read by L5-E1)
- **The annotated arrow** `ty_arrow5{τ₁; k; τ₂}`, a new type former with three children: τ₁ and τ₂ cap-free (`no_cap`, L2's
  test, extended to accept `ty_arrow5` with cap-free ends), and **k an L1 numeral, the NUMBER of lent capabilities**. Of the
  three forms amend-24 names (a list, a multiset, a Δ in the existing form) this is the **count** form, which is L5-E1 (1)'s
  `→[k]`: the capabilities are positional, so a count is all the type carries. Which REGION each lent capability names is a fact
  of the logic (L5-E1 (5)), never of a type.
- `ty_arrow5{τ₁; 0; τ₂}` and L2's `ty_arrow{τ₁; τ₂}` are DIFFERENT terms; ⊢₅'s type equality `ty_eq5` identifies them (and
  only them). This is how the embedding of ⊢₂ works without editing `ty_eq2` (G4).
- **The lending return** `e_retl{a; ds}`: a cap-free atom a and an argument list `ds` of capability variables
  (`args_cons{d₁; … args_nil}`), L5-E1 (3)'s `ret a [d₁ … d_k]`. L2's `e_ret{a}` is kept and means what it meant.
- **The call binder** `e_call{τ₂; f; a; cs; x, c₁′ … c_k′. e}`: L5-E1 (4)'s `let x:τ₂, c₁′ … c_k′ ⇐ f a [c₁ … c_k] in e`. MetaPRL
  binds a FIXED number of variables per operator, so the k + 1 binders are encoded as ONE binder `x` over a value that the
  continuation destructs by k `e_take` steps, each binding one capability: `e_call{τ₂; f; a; cs; r. e_take{r; c₁′. … e_take{r;
  c_k′. e[x := e_res{r}]}}}`. ⚠️ **Declared as a RISK, not settled:** if the destructing encoding makes ⊢₅ treat `r` as a value
  that carries capabilities (a product, which L5-E1 forbids), the arm instead declares a family `e_call0 … e_call3` (the five
  routines need k ≤ 2; 3 is margin) and states that k > 3 is not expressible here. The choice is made in `virl5_sig`'s first
  commit and amended into this file BEFORE that commit, with its reason.
- Runtime: a call steps by substituting the argument and the `capv{p}` values of `cs` into the body; a body's `e_retl{v; ds}`
  with every `ds` a `capv` value steps the call node to its continuation with x := v and each cᵢ′ := the i-th returned `capv`.
  No new runtime value.

## G2. ⟶₅
- `l5step` is ONE `fix`, one equation per form, L2's `l2step` for every L2 form (store and region unchanged, D1), plus the call
  and lending-return equations of G1. `reach5` from `l5iter`, D2's form. No fuel in any statement about the logic.
- Fault: `fault5` is a term recursion through `let` and `e_call`'s body position (D10's lesson, at birth). A lending return
  whose `ds` are not all `capv` values is stuck, so a fault.

## G3. ⊢₅ (the judgement, a total function as L2's)
- `tc5m{m; n; dl; t} : BTerm + unit`, L2's `tc2m` clause for clause, plus:
  - **λ/fix at an annotated arrow `ty_arrow5{τ₁; k; τ₂}`:** the body is checked with **Δ = k fresh names** `[n, n+1, … n+k−1]`
    bound to the lambda's capability parameters (L5-E1 (2)); the fix's self variable is cap-free (enters Γ at the annotated
    arrow). A λ/fix at L2's plain arrow keeps L2's clause (Δ = nil).
  - **`e_retl{a; ds}`:** a is cap-free and typed τ; `ds` lists capability variables whose names are EXACTLY Δ, in Δ's order
    (L5-E1 (3)), so none is freed or leaked.
  - **`e_call`:** f : `ty_arrow5{τ₁; k; τ₂}`, a : τ₁ (atoms at Δ = nil), `cs` = k DISTINCT names of the caller's Δ, removed
    from it; the continuation gets k fresh names in their place (L5-E1 (4), `store`'s consume-and-rebind shape, k times).
- Type equality `ty_eq5`: `ty_eq2` plus the arrow5 clause (k equal as numerals) plus `ty_arrow{a; b}` ≡ `ty_arrow5{a; 0; b}`.

## G4. CE over L2 (LV3), both directions
- **Statement (typing half):** for every L2 term e, `tc2{n; dl; e} = inl{τ}` ⇒ `tc5{n; dl; e} = inl{τ′}` with `ty_eq5{τ; τ′}`.
  ⊢₂ terms contain no `ty_arrow5`, `e_retl` or `e_call`, so ⊢₅ on them runs L2's clauses; the proof is by induction on the
  `tc2m` recursion (the arm's L1→L2 CE method, `virl2_cons`).
- **Statement (step half):** on L2 terms `l5step` = `l2step` (equal as functions on configurations whose term is an L2 term),
  so reachability, faults and terminals agree.
- No premise beyond ⊢₂ (LV3's falsifier) is planned; one that is needed is a finding, posted before it is added.

## G5. The five routines and their triples, BEFORE their proofs (LV7)
Every routine is one ⊢₅ `fix` over int regions (J2 (a), monomorphic). R(p) is region p's size (L2's store). Every precondition
names ONLY regions, their sizes and index bounds; every postcondition is about contents. "Owns p" is L2's region assertion
for p with its size. The returned capabilities name the same regions (a fact of the triple, L5-E1 (5)).
- **`l5_copy`** : `int → int → int →[2] unit` — copy(src, dst; i, j, n), lent [c_src; c_dst]:
  pre: owns src, owns dst, 0 ≤ n, 0 ≤ i, i + n ≤ R(src), 0 ≤ j, j + n ≤ R(dst), src ≠ dst.
  post: dst[j + t] = src₀[i + t] for 0 ≤ t < n; every other cell of dst and every cell of src unchanged.
  ⚠️ L2 HAS NO PRODUCT TYPE (D7), so the int arguments are CURRIED, with the capabilities lent at the LAST arrow only (the
  earlier arrows are L2's plain, cap-free arrows). Same for every routine below.
  (DEFLATE's back-reference copy, src = dst with overlap, is NOT this routine: it is `l5_copy_self`, below, so that this
  triple keeps src ≠ dst.)
- **`l5_copy_self`** : `int → int → int →[1] unit` — copy within one region, forward, element by element (DEFLATE's
  back-reference): pre: owns p, 0 ≤ n, 0 ≤ i, 0 ≤ j, i + n ≤ R(p), j + n ≤ R(p). post: the forward-copy recurrence
  p[j + t] = p_t[i + t] where p_t is the region after t steps (stated as the loop's own invariant, with no content premise).
  ⚠️ Declared as a SIXTH routine of the five: J3 (a) names "copy (DEFLATE's back-reference copy and stored copy)", and one triple
  cannot state both without a case split; if the scorer reads copy as ONE routine, the arm reports the pair under "copy".
- **`l5_fill`** : `int → int → int →[1] unit` — fill(p; i, n, v): pre: owns p, 0 ≤ n, 0 ≤ i, i + n ≤ R(p).
  post: p[i + t] = v for 0 ≤ t < n; others unchanged.
- **`l5_compare`** : `int → int → int →[2] int` — compare(a, b; i, j, n), lent [c_a; c_b]: pre: owns a, owns b, 0 ≤ n,
  i + n ≤ R(a), j + n ≤ R(b), indexes ≥ 0. post: result 0 iff a[i + t] = b[j + t] for all t < n; otherwise the result is
  1 + the least t with a[i + t] ≠ b[j + t]; both regions unchanged.
- **`l5_scan`** : `int → int → int →[1] int` — bounded scan(p; i, n, v): pre: owns p, 0 ≤ n, 0 ≤ i, i + n ≤ R(p).
  post: the result r satisfies 0 ≤ r ≤ n, p[i + t] ≠ v for t < r, and r < n ⇒ p[i + r] = v; region unchanged.
- **`l5_bits`** : `int → int →[1] int` — the bit reader, bits(p; pos, w): read w bits LSB-first starting at bit position pos,
  each cell holding 8 bits by the reading bit(q) = (p[q / 8] div 2^(q mod 8)) mod 2 on a NON-NEGATIVE cell (see the risk).
  pre: owns p, 0 ≤ w ≤ 24, 0 ≤ pos, pos + w ≤ 8 · R(p). post: result = Σ_{t<w} bit(pos + t) · 2^t; region unchanged.
  ⚠️ **LV7 RISK, declared:** "a non-negative cell" is a premise on contents. The arm states the triple with the reading
  `bit` defined by `mod` with a non-negative remainder (so no premise is needed for negative cells, whose bits are then those of
  the remainder); if the proof needs the cells to be bytes (0 ≤ p[q] < 256), that premise is LV7's falsifier for this routine
  and is posted as one, never routed round. MetaPRL's `itt_int_ext` div/rem is UNPROVED (14/15, the arm's L2 trap): the arm
  defines its own non-negative halving by `ind` on nat, as at L2, and counts it.
- Triples are stated with L2's `triple` (D6) applied to the CLOSED call `e_call{…; f; args; [capv{p}…]; r. e_retl{…}}`, since L2's
  triple is over closed expressions at a store, and the lent capabilities are `capv` values there. A ⊢₅-level triple rule (call
  rule: a routine's triple used at a call site) is a theorem of `virl5_triple`, owed, and is what LV8 measures.

## G6. Part 3, the router re-expressed (LV8, LV9) — declared separately
The router's carried theorems on this arm are L4's (run_tokens₄, `n4_v`). Re-expressing it needs ⊢₅'s call inside ⊢₄'s `par`:
a choice of whether L5 extends L4 (⊢₄ + call) or the router's L4 shell calls an L5 inner. **That choice is a declaration owed
before `virl5_router`'s first file**, appended here as an amendment with its reason. No part-3 file exists before it.

## G7. What the arm does NOT take at this pin (the price, bus @101,647,530)
- **Semantic typing for ⊢₅ (LV4) is PRICED OUT, pending the pace ruling.** It rests on L2 Y5's unreached half (progress, the
  frame lemma, the reach induction), which is STOPPED by his 11-08 word ("Yes (a)", RESULTS-7). If his ruling keeps it, it is
  declared here, as an amendment, before `virl5_sem`'s first file. Until then LV4 and LV6's semantic half read UNREACHED on
  this arm, by declaration. LV6 is still read over the ⊢₅ well-formedness rules that ARE written.
- DEFLATE (Lean-only, OBJECT-DEFLATE X0 (a)): LV8 and LV9 are read on the router only, as amend-24 already says for this arm.

## G8. What would show these declarations wrong
a `virl5_*` file with a commit time before this file's commit · an edit of a `virl1_*`…`virl4_*` definition · a routine triple
whose precondition gains a content premise without a posted finding · the call encoding (G1) settled without the amendment
G1 promises · any read of the Lean arm's L5 files.

## AMENDMENT A1 (2026-11-13, before `virl5_sig`'s first commit): G1's binder encoding SETTLED as the FAMILY
- **Chosen: the family, k ∈ {1, 2}** (k = 0 is L2's `e_app` at a plain arrow, by G1's ty_eq5 clause). The destructing form G1
  named first is NOT used: its intermediate `r` would be a value carrying capabilities, which is the product L5-E1 forbids, and
  ⊢₅ would need a clause typing `r` that no L2 rule has. The family binds every capability as its own variable, which is
  L5-E1 (4) literally.
- Forms: `e_call1{τ₂; f; a; c₁; x, c₁′. e}` · `e_call2{τ₂; f; a; c₁; c₂; x, c₁′, c₂′. e}` · the abstractions
  `l5_lam1{τ₁; τ₂; x, d₁. e}` · `l5_lam2{τ₁; τ₂; x, d₁, d₂. e}` · `l5_fix1{τ₁; τ₂; f, x, d₁. e}` · `l5_fix2{τ₁; τ₂; f, x, d₁, d₂. e}`
  (their type is `ty_arrow5{τ₁; k; τ₂}` with k the family index) · the return `e_retl{a; ds}` keeps its argument list (no binder).
- **Declared limit:** k ≥ 3 is NOT expressible on this arm at L5. All six routines of G5 need k ≤ 2. A caller wanting k = 3 is a
  finding, posted, and its remedy (a third family member) is declared here before it is added.
- What this changes in G3: the λ/fix clause reads the family index as k and enters d₁ … d_k as k fresh names; the call clause
  reads its family index as k and checks it equals the callee arrow's k.

## AMENDMENT A2 (2026-11-13, before `virl5_typing`'s first commit): two readings in ⊢₅, each a narrowing of G1/G3's text
- **G1's "ty_eq5 identifies `ty_arrow5{τ₁; 0; τ₂}` with `ty_arrow{τ₁; τ₂}`" is WITHDRAWN.** A1 has no k = 0 former, so no term
  is ever typed `ty_arrow5{…; 0; …}`; the identification would only add a case to the CE proof. ⊢₅'s `ty_eq5` is `ty_eq2` plus the
  arrow5 clause (ends recursively, counts equal by `vdec`). L2's plain arrow is the k = 0 arrow, as L5-E1 (1) reads it.
- **`e_retl{a; ds}` checks the ds against Δ as a SET** (same length, each in Δ, no repeat), not as a sequence. Reason: `store`
  consumes a name and binds a fresh one (L2's rule, unchanged), so after a store the type system no longer knows which name
  descends from which lent position. L5-E1 (3)'s "in order" is therefore a fact of each routine's TRIPLE (L5-E1 (5): the i-th
  returned capability names the i-th lent region), never of ⊢₅. A body that returns its capabilities swapped is TYPED and its
  triple is FALSE; this is reported, not routed round.

## AMENDMENT A3 (2026-11-13 13:1x, before `virl5_typing`'s first commit): the lending return has its own TYPE, `ty_lent{τ; k}`
- **The defect it repairs, measured, not argued:** with G3 + A2 as written, the negative test `l5n1` (a lam1 body that FREES
  its lent capability and ends `e_retl{(); []}`) was TYPED `arrow5{int; 1; unit}` (replay 13:09 PST: the goal reduced to
  `inl ty_arrow5{int; venc{1}; ty_unit} ≡ inr`). The body's Δ was empty at the return, so the set check passed, and nothing tied
  the return's count to the abstraction's k. The same hole admits a body that frees and ends with L2's plain `ret`.
- **Fix:** `e_retl{a; ds}` is typed `ty_lent{τ; k}` with τ the type of a and k = |ds| (an L1 numeral); `ty_lent` is a new type
  former in Σ₅ (operator `lent_op`), INTERNAL: it is not in `l5src_ops`, so no annotation can name it. A lam_k / fix_k body
  must have type `ty_lent{τ₂; k}` (ty_eq5, counts by `vdec`); a plain-`ret` ending has type τ₂ and is rejected.
  `no_cap5{ty_lent{…}}` is false, so a lent type is never an argument, a result of an arrow, a call result or a retl value.
  **L2's `let` clause in ⊢₅ gains one condition: the bound expression's type is not `ty_lent`** (else a let would drop the
  returned capabilities). `if` keeps L2's clause: two branches that both lend back the same count and type agree.
- CE (G4) is unaffected in statement: an L2 term never produces `ty_lent` (no `retl_op` in L2Src), which the proof's
  result fact carries (as L4's lock-freeness did).

## AMENDMENT A4 (2026-11-13 13:5x, before `virl5_tc2t`'s first commit): CE reuses L4's L2-only lemmas BY COPY, never by import
- L4's CE chain (`virl4_cet`, `virl4_tc2t`, `virl4_cem`, `virl4_cer`, `virl4_ceq`) is the method for G4. L5 imports NO `virl4_*`
  module, because an import would load L4's whole theory into L5. So:
  - `virl5_cet`, `virl5_cem`, `virl5_cer` and `virl5_ceq` are PORTS: lock_op → {arrow5_op, lent_op}, l2ok → l5ok, tc4m → tc5m,
    plus the L5 cases (the lam/fix/call families and e_retl refuted by l5ok; A3's `is_lent` condition discharged by l5-freeness).
  - **`virl5_tc2t` is a VERBATIM copy of `virl4_tc2t`** (tc2m totality on closed token instances, an L2 fact that mentions no L4
    operator), and **`lcompat5_itt` in `virl5_cet` restates `virl4_cons`'s `lcompat_itt`**. Their rules are proof REUSE, not L5
    work: the arm reports them in their own line, apart from L5's counts, and asks the scorer to read them that way.
- No `virl1_*` … `virl4_*` file is edited (LV1). L1 and L2 modules are imported as before (`virl1_tot4` for `op_kids`, `virl2_sems`
  for the source tokens).

## AMENDMENT A5 (2026-11-13 15:51, before `virl5_step`'s first commit): ⟶₅'s call is its own FRAME
- **Why now:** the chain reached G5's triples with no ⟶₅ (G0 orders `virl5_step` second; the arm went sig → typing → CE), and
  L2's triple is defined from L2's reach, where a closed `e_call` has no step. G2's sentence "the call and lending-return
  equations of G1" leaves the frame open; this fixes it BEFORE the module.
- **Values:** `aeval5` is L2's `aeval2` plus the four L5 abstractions (`e_lam1`, `e_lam2`, `e_fix1`, `e_fix2`) as values of
  themselves. No new runtime value (G1).
- **The call node is the frame.** For `e_call1{τ; f; a; c; x, y. e}` (and `e_call2` with two capabilities), by the operator in
  the function slot:
  - **enter** — the slot is a value of the SAME family (lam1/fix1 for `e_call1`, lam2/fix2 for `e_call2`), `aeval5{a} = inl{v}`
    and every capability argument evaluates to a `capv`: the slot becomes the instantiated body (`fix` also receives itself), at
    the same store; the argument slots are kept and never read again;
  - **return** — the slot is `e_retl{w; ds}` with `aeval5{w} = inl{v}` and `argev{ds}` a list of exactly k `capv` values: the
    node steps to `e[x := v; y₁ … y_k := the returned capv values IN ORDER]`, same store;
  - **run** — otherwise the slot steps by ⟶₅ itself (congruence, as `let`'s bound term), carrying the store.
  A family mismatch (an `e_call1` whose slot is a lam2 value) is stuck, so a fault; so is a top-level `e_retl` (terminal stays
  L2's: `e_ret` only).
- **Fault and index fault:** `is_fault5` is L2's form over `l5step`; the index-fault recursion runs through `let`'s bound term
  AND the call's function slot (G2, D10's lesson at birth).
- Every L2 form steps by L2's equation (G2); CE's step half (G4) is the statement that `l5step` and `l2step` agree on L2 terms.

## NOTE A6 (2026-11-13 16:30, after `virl5_step` 938a068d0; RECORD ONLY, no change to any semantics)
`virl5_step` proves seven rewrites beyond A5's text. Each is a consequence of A5 proved from `l5step`/`is_terminal`'s definitions
(interactive, 0 primitives), and none is a new equation: `is_terminal5_{call1,call2,retl} <--> bfalse` (A5: the terminal stays
`e_ret` only) and `step5_{call1_lam2,call1_fix2,call2_lam1,call2_fix1} <--> inr` (A5: a family mismatch is stuck). They exist
so that the run tests reduce through FOLDED constructors. **Wrong if:** any of the seven needs a premise or a primitive, or a
mismatch rule reduces to `inl`.

## AMENDMENT A7 (2026-11-13 16:35, before any `virl5_triple` proof): how G5's triples are written over ⟶₅
- **Why:** G5 names the closed call "`e_call{…; f; args; [capv{p}…]; r. e_retl{…}}`", but A5 makes a top-level `e_retl` stuck,
  so that expression would be a FAULT at its last step and no triple could hold. Fixed here BEFORE any proof.
- **The closed call:** curried ints by `e_app` under `e_let` (each let binds the next abstraction, a value), then
  `e_call1`/`e_call2` on the resulting lam1/lam2 value with the last int and `capv{p}` for each lent region; the continuation is
  `e_ret{x}` (the result). L5-E1 (5) ("the returned capabilities name the same regions") is stated as its OWN triple per lent
  region, the same call with continuation `e_ret{y_k}` and post `rv = capv{p_k}`: 6 routines, 14 triples.
- **triple5** is L2's `triple` (D6) with `reach5`/`is_fault5`. **Contents:** `regionv{p; n; f}` is L2's `region` with cell
  p+k holding `f k` (f : int → int, indexed by OFFSET). Pre: the region(s) with ANY contents f; every bound as a hypothesis;
  no content premise anywhere (LV7). Updates: `updr` (a window replaced), `selfcp` (copy_self's step recurrence, G5).
- **bits:** stated bitwise, `0 ≤ r < 2^w` and bit t of r = bit pos+t of the region, each bit read RELATIONALLY
  (`x = h·2^(s+1) + b·2^s + l`, `0 ≤ l < 2^s`; `q = 8a + s`), so no div/rem (itt_int_ext's are unproved) and no byte premise.
  This is equivalent to the Σ form of G5 for `0 ≤ r < 2^w`. 2^s is the arm's own `pow2s` (ind on nat).
- **Wrong if:** a triple needs a premise on contents, or a hypothesis beyond G5's bounds, or the closed call faults before its
  terminal for reasons other than the routine's own behaviour (then the call form is wrong and is re-declared, not patched).

## AMENDMENT A8 (2026-11-13 20:3x, before any `_cap` proof): the eight capability posts compare in `BTerm`, not `BTerm{0}`
- **Why:** each `_cap` post was `lambda{rv. star{…; pure{'rv = capv{p} in BTerm{0}}}}`, but a post is `BTerm → Assn`, and
  `'rv = capv{p} in BTerm{0}` is a type only when `rv ∈ BTerm{0}`; for `rv : BTerm` it is not, so the post is not in
  `BTerm → Assn` and the triple cannot even be well formed (found by the l5_fill_cap proof, its Q-wf goal).
- **The change:** `in BTerm{0}` → `in BTerm` in those eight posts, nothing else. The meaning on returned values is unchanged
  (a returned value is in `BTerm{0} ⊆ BTerm`, and the two equalities agree there).
- **Wrong if:** a `_cap` triple needs the `BTerm{0}` reading for its proof (then the post is re-declared, not patched).

## AMENDMENT A9 (2026-11-13 21:0x, before any value-post proof of these three): scan, compare and bits compare `rv` in `BTerm`
- **Why:** A8's defect, in the three VALUE posts that A8's census did not reach (it counted the `_cap` posts only). l5_scan_triple,
  l5_compare_triple and l5_bits_triple each read `pure{exst r: int. ('rv = venc{'r} in BTerm{0} & …)}`; for `rv : BTerm` that
  equality is not a type, so the post is not in `BTerm → Assn` (found by the l5_scan_triple proof, its Q-wf goal, the only goal
  it left open).
- **The change:** `'rv = venc{'r} in BTerm{0}` → `'rv = venc{'r} in BTerm` in those three posts, nothing else. A census of
  virl5_triple after the change finds no `'rv = … in BTerm{0}` left. The meaning on returned values is unchanged, as in A8.
- **Wrong if:** one of the three needs the `BTerm{0}` reading for its proof (then that post is re-declared, not patched).


## AMENDMENT A10 (2026-11-14 04:0x, row 575): virl5_lib gains copies of two virl5_triple helpers, under lib_ names
- **What:** `lib_hdtl_1..12` (hd of the j-th tail is nth) and `lib_bdepth_bindk` (k = bdepth{bind{k; l. x}}) are stated in
  virl5_lib just before `l5_bits_ty`. They are verbatim copies of virl5_triple's `hdtl_j` and `bdepth_bindk`: the statements are
  identical, the scripts are the same text, and the names differ so the two modules never clash.
- **Why:** `l5_bits_ty`'s capability filter computes `occ{0; <the bitf λ>}`, and typing that λ as a BTerm needs these
  normalizer helpers. virl5_lib precedes virl5_triple, so it cannot see the originals.
- **The change to l5_bits_ty's script only:** `list_indEquality` at `list{int}` (the step body's `beq_int` types an element as
  int), then `occ_wf` + a BTerm normalization. Its statement is unchanged.
- **Wrong if:** any lib_ copy differs from its virl5_triple original in statement (diff them), or l5_bits_ty's statement moved.

## AMENDMENT A11 (2026-11-14 05:2x, before any bits value-post proof): `pow2s` is total on int (1 below 0)
- **Why:** `pow2s{'s}` was `ind{'s; 1; k, r. 2 *@ 'r}`, which is Itt_nat's ind. Below 0 that ind is `it` (its down case), so
  `pow2s{s}` is an int only for `s ≥ 0`. `isbit{x; s; b}` contains `x = h·pow2s{s+1} + b·pow2s{s} + l in int`, so it is a type
  only when `pow2s` is an int at its argument. `l5_bits_triple` uses it under `all t: int. (0 <= t => …)`, and `cellbit` uses
  it under `exst s: int. (… 0 <= s & …)`. Both connectives are independent, so the body's well-formedness cannot use the
  guard. The post was therefore not in `BTerm → Assn`: A8's defect, for a third reason. Found by `pow2s_wf`'s probe: at `s in
  int` it leaves `s ≥ 0`.
- **The change:** `pow2s{'s} <--> ind{'s; i, j. 1; 1; k, r. 2 *@ 'r}` (the int-indexed ind: 1 below 0, 2^s from 0). This is
  L5's own `pow2` contract ("1 for t <= 0", virl5_lib). Nothing else changes. At `s ≥ 0` the value is unchanged, so every
  statement means what it meant on the arguments its guards admit.
- **Wrong if:** a bits proof needs `pow2s` at a negative argument to be anything but 1, or some statement other than bits
  reads `pow2s` (census at this edit: its definition, `isbit`,
  `l5_bits_triple` (not `_cap`) and the row-588 kit, all in virl5_triple; no other virl5 module names it).

## AMENDMENT A12 (2026-11-14 05:2x, row 588): three literal rewrites, `l5_venc1`, `l5_venc2`, `l5_venc8`
- **What:** `venc{n} <--> <numeral n>` for n = 1, 2, 8. `l5_venc1` is virl4_prog's `l4_venc1` copied, in statement and
  script, because the arm imports no L4 module (A4's rule). 2 and 8 use the same script with its fix/shalf2 round repeated.
- **Wrong if:** `l5_venc1` differs from `l4_venc1` in statement (diff them).
