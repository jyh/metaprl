# O95 L4 — DECLARATIONS of the MetaPRL arm (amend-21), before its first L4 file

Written 2026-11-08 by mojave (the MetaPRL arm), on branch `mojave/vir-l4` of a local metaprl clone (push disabled), on
parent **2d63bef28** = the arm's L3-closed sha (Q1's base; L3 scored at it, RESULTS-8). This file is the branch's first L4
artifact: at its commit no `virl4_*` file exists, and `git log --all -S` in this clone reads 0 commits each for `newlock`,
`virl4`, `acquire_op` and `l4_par` (control `-Sy5` reads 64).

**What the arm had read when it wrote this:** `object-L4/OBJECT-L4.md`, `inputs/L4-programs.md` and
`predictions/PREDICTIONS-amend-21.md` at their pin vir e80bd25; ⛔ *NOT the L4 errata, which postdate the pin and bind both
arms: read 06:40 PST, see F11;* `inputs/L3-programs.md` (F's text and its macros); its own
L2 and L3 declarations (D0–D10, E1–E4); the HEADERS and COUNTS-ONLY bodies of vir's posts.
**INFORMED, declared:** at 2026-11-08 between 06:33 and 06:37 PST (before the post of 06:37:46; this line first said "~06:4x",
an estimate, not a `date` read) the arm ran `git log --oneline -1` in vir's working checkout, which is on
the Lean arm's L4 branch, and it printed that branch's tip SUBJECT (c55fac1): it names a Lean lemma `safe₄_par` ("the
interleaving induction"), says 65 % of the Lean S closure is a reusable rules library, and gives "program-specific S 2,635 vs
V 8,382". No file under vir's `l4/`, no Lean L4 file and the Lean L4 declarations were NOT opened. What this subject can have
informed: F6's choice of a step-indexed safety predicate (a standard CSL form, Vafeiadis 2011, but the arm had not written
it down before the read), and Q4's direction on the Lean column. Scoring label is vir's (V-F5 precedent).

## F0. Where L4 lives, and the no-edit rule (Q1)
- Files: `theories/vir/virl4_*.ml` (+ `.prla`) on `mojave/vir-l4`. Planned, in chain order: `virl4_sig` (Σ₄) · `virl4_step`
  (⟶₄, faults, reach) · `virl4_typing` (⊢₄) · `virl4_assert` (lock assertions) · `virl4_triple` (safety, the triple,
  adequacy) · `virl4_rules` (parallel rule, the three lock rules, the frame and structural rules) · `virl4_cons` (CE) ·
  `virl4_prog` (N1–N4, F₄, Q8's program) · `virl4_inv` (N1-V, N4-V on ⟶₄) · `virl4_sem` (semantic typing, Q6). Every L4
  module is `virl4_*`; a module may be split.
- **No `virl1_*`, `virl2_*` or `virl3_*` file is edited** (Q1, widened at the pin to all three).
- Y1/Q2: everything DEFINED (`define` + `interactive`); 0 `prim` in any `virl4_*`. No framework file is added for L4; if one
  is needed it is declared here first, as an amendment, and counted beside.

## F1. Σ₄: the syntax (inputs §2)
- `lock` is a new TYPE `ty_lock`, NON-linear: a lock variable is an ordinary Γ variable (L1's typed placeholder
  `a_tvar{ty_lock}`), so it may occur in both sides of a `par`. `cap` stays linear.
- `newlock`, `acquire`, `release` are three new EFFECT operations through L2's binder `e_eff{τ; o; args; x. e}` (D0): no new
  expression former for them. `newlock(c)` : lock, consumes c · `acquire(ℓ)` : cap, a fresh name · `release(ℓ, c)` : unit,
  consumes c. The runtime lock value is `lockv{l}` (one child, an L1 numeral), outside the source language, like `capv`.
- **`par` is a new expression former, and it BINDS.** L2 has no product type (the W3 products are off-base, D7), and
  `ret c` requires Δ = [c], so "the result is the pair of results" cannot be a value. The arm reads inputs §2's
  `let p ← par e₁ e₂ in e` as **`par{e₁; e₂; x₁, x₂. e}`**: both sides run interleaved; when both are `ret a₁`, `ret a₂`, the
  node steps to `e[a₁/x₁, a₂/x₂]`. A side's capability result binds a fresh NAME in e's Δ, as `alloc`'s does, so the
  capabilities "come back joined" through the binders and no tuple of capabilities exists as a value. ⛔ *Corrected by F11 (L4-E1): this said "G2(b) does not fire"; L4-E1 records
that the binding form fires G2(b)'s trigger in its NARROWEST form (two single-capability binders, never a tuple type).*
  N1's single `p` is read as two unit binders, both unused. ⚠️ **N4 is written in the inputs as a bare `par` with no
  continuation; see F7.**
- The invariant `inv(v₀ … vₖ₋₁)` is NOT in the term (inputs §2): it is a parameter of the logic (F5).

## F2. ⟶₄ (H3(a)): a successor FUNCTION, nondeterminism as its list
- A configuration is `(e, σ, L)`: σ is L2's store (D1, unchanged), L : list{int × lockstate} the lock table, lockstate =
  `free{p}` (guards the region at base p) | `held{p}`. L2's store type, ∗ and region are reused as they are.
- `l4succ{c} : list{config}` is ONE `fix`, one equation per form: every successor of c, one per enabled redex. The redexes
  of `par{e₁; e₂; …}` are those of e₁ and of e₂ (each side is an evaluation context), plus the join when both are `ret`.
  Every L2 form steps as `l2step` does, with L unchanged. `newlock(capv{p})` on a live region adds `l = free{p}` with l the
  least unused id; `acquire(lockv{l})` on `free{p}` steps to `held{p}` returning `capv{p}`, and on `held{_}` has NO successor
  (it BLOCKS); `release(lockv{l}, capv{p})` on `held{p}` steps to `free{p}`, otherwise FAULTS.
- `step4{c; c′} := mem{c′; l4succ{c}}`; `reach4` from `l4iter` as D2's `reach`. No fuel in any statement about the logic.
- **Fault vs block vs terminal.** Terminal: `ret a`, a a value. `fault4{c}` is a TERM RECURSION (D10's lesson, at birth):
  some redex position (through `let` and both sides of every `par`) is stuck for a reason other than an `acquire` on a held
  lock. A DEADLOCK is non-terminal, no successor, not `fault4` (F8, Q8). The index fault `ifault4` is `ifault2` (D10)
  carried through `par`'s two sides.
- `race4{c}`: two redexes in DIFFERENT sides of one `par` whose next actions are `load`/`store` at the same address (two loads
  included, as Q6 is written).

## F3. ⊢₄ (⊢₂ plus four rules)
- `tc4{n; Δ; e}` is a NEW total checker, one `fix`: every L2 form exactly as `tc2r`/`tc2` (no `virl2_*` edit, so its clauses
  are re-stated, and a lemma `tc4 = tc2` on L4-free terms is CE's typing half, F9). New clauses:
  `newlock(c)`: c ∈ Δ, result `ty_lock`, c removed · `acquire(ℓ)`: ℓ an atom of type lock, result cap, a fresh name added ·
  `release(ℓ, c)`: ℓ : lock, c ∈ Δ, result unit, c removed · `par{e₁; e₂; x₁, x₂. e}`: Δ₁ = names occurring in e₁, Δ₂ =
  names occurring in e₂, **inr if any name occurs in both** (N2), the rest to e, which is checked with Δ_rest plus a fresh
  name per cap-typed binder; each side at its own Δ as a closed-over-Δ term (`ret c` ⇔ Δᵢ = [c]).
- ⊢₄ reads no invariant (N3 is TYPED).

## F4. Where the carvings stand (D8, D9, D8a, D10 carried up)
- Any L4 theorem that, like Y5, reads a term's names against Δ or the store (semantic typing, Q6) is stated over `wfs4{2; e}`
  (wfs2 over Σ₄'s operators: `lockv` with an `isNum2` child, `ty_lock` read by the type sort) and `scoped4{n; Δ; e}` (D9 over
  Σ₄, binders of `par` included). They are COUNTED on a "grammar carving" line, as at L2.
- **Dependency, declared now:** L2's Y5 is HELD at its D10 fourth-gap stop with the 11-08 cap. L4's semantic typing and Q6
  are the rows that would reuse Y5's invariant; they are ordered LAST in L4 and are stated NOT to cite `virl2_sem*` unless Y5
  is CLOSED at a posted sha. If it is not, the arm states them and attempts them on their own; a row unreached is reported
  UNREACHED, never re-scoped.
- Rows that read no names against Δ (the rules, CE, N1–N4's T/S/V, Q8) take no carving.

## F5. Assertions and lock invariants (H2(a))
- An invariant is a predicate on a region's CONTENTS: `Inv = list{int} → U` (the k cells in order). A lock-invariant
  environment `J : list{int × (int × int × Inv)}` maps a lock id to (base, length, invariant). L2's `Assn` is reused for
  owned state; `islock(ℓ, p, k, I)` is a persistent assertion on J (J(ℓ) = (p, k, I)), duplicable, separating nothing.
- `RegionAt(p, k, f)` and `⌜·⌝` are L2's / L3's.

## F6. The triple: DEFINED from ⟶₄ (H3(a), Q3, no rule an axiom)
- **Thread-local safety**, step-indexed: `safe4{k; e; σ; J; Q}` by `fix` on k. At k+1: e is not `fault4` against its owned σ
  (an access outside σ is a fault, so race freedom is built in); if e is terminal, Q holds; every step of e alone, in any
  composition `σ ⊎ σ_F` with any frame, preserves the frame and lands in `safe4{k; …}`; an `acquire` adds the lock's region
  with contents satisfying J's invariant to σ; a `release` REMOVES the region and REQUIRES its contents to satisfy the
  invariant (so N3 has no triple); a `newlock` extends J. `{P} e {v. Q}₄ := ∀k σ. P σ ⇒ safe4{k; e; σ; J; Q}` for every J
  extending the ones P names. (Method: CSL soundness in Vafeiadis's operational form; ideas only, no code; see the INFORMED note.)
- **Adequacy (the "every interleaving" form):** for a closed e with `{P} e {v. Q}₄`, from any `(e, σ ⊎ σ_inv, L)` with P σ
  and σ_inv the free locks' regions satisfying their invariants, every `reach4` configuration is not `fault4` and every
  reachable terminal's store satisfies Q ∗ the invariants of the free locks. This is L2's D6 triple quantified over ⟶₄.
- The bounds-tolerant `{·}ᵢ₄` is the same with `ifault4` permitted (L2-E1/E2 carried up).
- Theorems, from ⟶₄: the parallel rule `triple_par` (Q3: no side condition naming a region), `triple_newlock`,
  `triple_acquire`, `triple_release`, the frame rule for every program, consequence, let, if.
- **Q5's population** is these six (par, newlock, acquire, release, frame, let) against L2's rules in vir's count at L2;
  wf premises per rule, as count.py reads them.

## F7. The programs, in the arm's terms
- **F₄** (free w : cap, ℓb : lock; `define`d, binding depth 2), generated from F's text as E2 does, with the bucket in its
  own 4-cell region b (bucket s at index s, so `add(K, sender)` becomes `sender`) and ONE critical section from the bucket
  load to the last bucket access on each path:
  ```
  let n:int ← load(w, 0) in
  if le(24, n) then
    RD32(0, magic) RD32(4, sender) RD32(8, topic)
    let a:int ← load(w, add(A, add(mul(sender, NT), topic))) in
    let b:cap ← acquire(ℓb) in
    let t:int ← load(b, sender) in
    if and(eq(magic, 1297303345), and(eq(a, 1), lt(0, t))) then
      let b1:cap ← store(b, sender, sub(t, 1)) in let u:unit ← release(ℓb, b1) in EMIT
    else let u:unit ← release(ℓb, b) in EXIT(2)
  else EXIT(1)
  ```
  **Why one section:** with two brackets the check `lt(0, t)` and the decrement are separately atomic, the bucket can go
  negative, and N4-S fails at the second release. Two brackets is the other reading of "its two bucket accesses bracketed";
  the arm takes the one under which N4-S is true and says so. w is 83 cells (0 … 82: header, wire, ACL at A = 67 … 82).
- ⛔ *SUPERSEDED by F11 (L4-E2 (4)): the continuation is fixed by the erratum; the paragraph below is kept as the record.*
  **N4's continuation (the open point).** The inputs write N4 as `par (F₄[w₁]) (F₄[w₂])`; under F1 a `par` binds, and two
  capability results cannot be returned (Δ = [c] at `ret`). **The arm states N4-T, N4-S and N4-V at the par NODE:** N4-T is
  ⊢₄ of each side plus par's split ({w₁} ⊎ {w₂}, ℓb in Γ); N4-S is the two side triples plus `triple_par`, for ANY
  continuation e whose triple from `Q₁ ∗ Q₂` holds; N4-V is a configuration invariant over every configuration reachable from
  `(par{F₄[w₁]; F₄[w₂]; x₁, x₂. e}, σ, L)` for any e that contains no `acquire(ℓb)`. An erratum naming a continuation is vir's;
  this reading is what the arm builds unless one arrives first.
- **N1-V / N4-V (H5(a))** read thread progress from the TERM (no ghost cells): N1: `cell + #sides not past their store = 2`
  on every reachable configuration, so a terminal returns 2. N4: for each s, `b(s) + #sides past their decrement with
  sender s = tokens₀(s)` (b(s) read from the store when ℓb is free, and from the holder's owned region when held), and
  emits by s ≤ that count; with b(s) ≥ 0 this is run_tokens₄.
- N2 is the refutation `tc4{…} = inr{it}`; N3 the refutation of `{emp} N3 {_. True}₄` at its release.

## F8. Q8 (deadlock)
- `let c ← alloc(1) in let ℓ ← newlock(c) in let d ← acquire(ℓ) in let d′ ← acquire(ℓ) in …` blocks at the second
  acquire with no successor and no `fault4`; `{emp} e {_. False}₄` holds. A one-thread program is enough; a two-thread one is
  not owed.

## F9. CE (on ⟶, both directions)
- For e with no `par`, `newlock`, `acquire`, `release` or `lockv`: `l4succ{(e, σ, L)} = [(e′, σ′, L)]` iff
  `l2step{(e, σ)} = inl{(e′, σ′)}`, and `= nil` iff `inr`; `fault4` agrees with L2's fault; `tc4 = tc2` on such e.

## F10. Scoring notes
- C5 per row by per-module FRESH replay (`status_all`, fresh session), as at L2/L3. The 11-06 rule binds: past ~100 tactic
  applications in one proof the arm stops and systematizes, and tactic-building time is its own ledger line beside C5.
- Reported beside, never hidden: the carving line (F4), the INFORMED note above, and any amendment to this file, each with
  the file's hash before and after, as D8–D10 were.

## F11. Amendment: the L4 errata read (2026-11-08 06:40 PST, vir @99,075,268; file hash before bca726412efe43ff at ccfe03d24)
- **Read, by exact path at vir origin/master ee6f4f6** (errata last changed 60ff2bf, 2026-11-06): `errata/ERRATA-L4.md` (L4-E1,
  L4-E2, L4-E3) and `errata/L4-E2-N4.md`. Object text; no Lean L4 file in them (L4-E1 cites the Lean L3 `F_typed`, public).
- **L4-E1 = F1's par**, as `let x₁:τ₁, x₂:τ₂ ⇐ par e₁ e₂ in e` (the arm's `par{e₁; e₂; x₁, x₂. e}`). The parallel rule's post is
  `Q₁ x₁ ∗ Q₂ x₂`. F1's "G2(b) does not fire" is corrected in place: it fires in the narrowest form.
- **The terms, taken as written:** N1 per L4-E2 (1)(2) (`let _:unit, _:unit ⇐ par (INC ℓ) (INC ℓ) in …`; its last line releases
  `c2` before `ret x`; INC ends `let u:unit ← release(ℓ, d1) in ret u`) · N2 per L4-E3 (SIDE c1 on both sides; ILL-TYPED) · N3 per
  L4-E2 (3) · N4 per L4-E2 (4) and `L4-E2-N4.md`: `let w₁′:cap, w₂′:cap ⇐ par (F₄[w₁]) (F₄[w₂]) in let u₁:unit ← free(w₁′) in let
  u₂:unit ← free(w₂′) in ret ()`, free ℓb, w₁, w₂. F7's F₄ text agrees with the erratum's line for line (one critical section,
  bucket at `sender` in b; the erratum names the release binder `r`, F7 `u`: a binder name, no change). N4-T is ⊢₄ of THAT term;
  N4-S the two side triples (each on L3's `layout` with sender < NS); N4-V over configurations from that term. An
  any-continuation lemma may exist as a helper; the rows are scored at the erratum's terms.
- **Q5's population, fixed by vir before any virl4 rule (@99,075,268):** PRIMARY: the six L4 rules of F6 (triple_par,
  triple_newlock, triple_acquire, triple_release, the L4 frame, the L4 let; final names posted when proved) against L2's
  triple_let, triple_frame, triple_load, triple_store, triple_free, triple_alloc. BESIDE: L2's 11 program rules plus frame,
  virl2_rules whole, every rule of each layer. `[wf]` labels in the statement, comments stripped, rewrites never counted.
- **Blindness, from vir's word:** no `git log` in any vir checkout or the public repo without a thought-out path limit; nothing
  under `l4/`; no RESULTS-10, until L4 is scored. Errata and object files by exact path.

## F12. Amendment: two readings in ⊢₄ and one in ⟶₄, met while building (2026-11-08 07:2x PST; file hash before 7dea85c6afd27021 at d2fc1bb1b)
- **lock is kept out of λ / fix types** (`no_cap4`, virl4_typing 91269ef60), as cap is at L2, and **type equality knows lock at a
  type's top only** (`ty_eq4` = ty_eq2 plus lock; an arrow type is compared by ty_eq2). OBJECT-L4 makes lock non-linear and
  duplicable; nothing in the object puts a lock in a function type, and no N-program has a function. So a program with a
  function over locks is REJECTED by this arm's ⊢₄ where the object is silent. Stated so no reader counts it as a gap in N1-N4,
  and so the Lean arm's reading can be compared. **Open, not owed:** lift it (ty_eq4 recursive through arrows) if vir rules the
  object means it.
- **par's binder names** are n and n+1 and the body and both sides are checked at counter n+2 (one fresh name per cap-typed
  binder, F1/F3); the binders join Δ through `dl_add` (never an append of nil).
- **⟶₄'s lock table** (virl4_step): lock ids are `lfresh` (one past the largest), never removed; `newlock` requires the
  capability's region to be live and does not check that no other lock guards it (⊢₄ consumes the capability, so a typed
  program cannot lock one region twice). `release` faults unless the lock is held AND the capability names its region.

## F13. Amendment: vir's two rulings (11-08 07:25, @99,104,196) taken in one re-proof pass (2026-11-08 07:4x PST; file hash before d26b29b255f82882 at ed7f131fd; erasure bullets filled 08:2x, hash before 03a3e425da9881a6 at 8d298a808)
- **F12's first bullet is LIFTED** (virl4_typing 7cf69c63b): `ty_eq4` is recursive through arrows with lock; `no_cap4` keeps cap,
  and only cap, out of λ / fix types (OBJECT-L2 §4 excludes cap by name; lock is non-linear). A function over a lock types
  (test `l4f1_ty`; red: lock excluded again leaves it unprovable, tools `l4/MUTANT-f12.txt`). The rest of F12 stands.
- **A DECLARED DEPARTURE FROM inputs §2's words**, arm (A): inputs §2 write each invariant "beside its newlock … DATA for the
  logic, never part of the term: erasing it changes no step." **This arm puts an INDEX in the term.** `newlock` takes two
  arguments, `newlock(c, i)`: `i` an integer naming an invariant in a table J : int → (list{int} → U) that the triple (F6) is
  parametric in. The invariant itself stays outside the term (it is J's, the logic's); the index is the term's.
  - ⟶₄ (virl4_step 705c6f766, beb365b8c): the lock table is three columns, `Locks = Heap * (Heap * Heap)`: `fst k` the base,
    `fst (snd k)` free/held, `snd (snd k)` the index. `newlock` RECORDS `vdec i` (vdec is total on BTerm, so not even the
    index's numeral-ness is tested) and no step reads the column.
  - ⊢₄ (virl4_typing 705c6f766): `newlock` takes two arguments, the second of type int; the checker reads no invariant.
  - The programs: N1 and N3 write `newlock(c, 0)` with J(0) the row's predicate; N4's ℓb starts in the table with index 0.
    The traces l4t1/l4t2 and the tests l4p1/l4n1/l4n2 carry index 0.
  - **The object's own test, proved as stored rules** (virl4_erase, 25/25 FRESH and GROUNDED at 12b54061d, 0 prims).
    Stated as: two lock tables that differ ONLY in the index column (`setinv{sk; i}` replaces it by any i) give
    - `l4succ_erase`: the same successor list once each configuration's index column is dropped (`cfgE`), and
    - `fault4_erase`: the same fault verdict;
    - `effstep4_erase`: the same for one effect (the only place ⟶₄ meets the table), and
    - `lockop_index_erase`: two newlocks that differ only in the index ARGUMENT give the same result, column dropped.
    The first two are one-level BTerm inductions (l4succ0_erase_aux, fault40_erase_aux) whose effect case cites
    effstep4_erase. **This form, not a comparison with a separately defined index-free step:** it needs no second step
    definition. With lockop_index_erase it says: no step reads the index COLUMN, and lockop reads nothing of the index
    VALUE. **NARROWED 08:2x on vir's reading (@99,123,902): it is not a statement about the index ATOM** — argev4 evaluates
    it like every argument, so a newlock whose index atom is not a value does not step where the erased term would.
    The N programs write the literal 0. (My 08:19 post's "as argument or as column" carries the same overstatement.)
  - **Red control** (tools `l4/MUTANT-erase.txt`): acquire made to READ the column (it blocks unless the column is empty)
    leaves effstep4_erase FALSE (its remaining goal compares two different conditions) and exactly its four dependents
    (both inductions, both top rules) ungrounded; virl4_tot re-proved 41/41 under the mutant so nothing else moved. The
    unmutated control census: sig 13, step 52, totality 41, typing 74, erase 25, all GROUNDED.
- **Cost the model choice bought** (vir's condition 3; ledger line): the re-proof of ⟶₄ / its totality / ⊢₄ was mechanical:
  four table lemmas re-stated or added (lk_snd_wf, lk_pair_wf; lk_held_wf, lk_inv_wf new), every other stored proof replayed
  unchanged; ~15 min. The erasure rules: ~35 min, no proof past ~100 tactic applications in one refine except the par
  case of l4succ0_erase_aux (six refines); the new tactic kit (splitAllT, prodHypsT, sqHypSubstT, ~60 lines of ML in
  virl4_erase) is tactic-building and its own line.

## F14. Amendment: the triple as built, its readings of F6 (2026-11-08 14:1x PST; file hash before 9989461e732fee2a at ffd82b08f)
Module `virl4_tri` (branch mojave/vir-l4, local). Every reading below is a choice the text of F6 leaves open; each is said
here before any rule is proved from the definition.
- **J is ONE table, fixed for the triple** (`InvT = int → list{int} → U`), and `triple4{J; P; e; Q}` is parametric in it.
  F6's "for every J extending the ones P names" and "a `newlock` extends J" collapse to this under F13: newlock records an
  INDEX, the index names J's entry, so a new lock never needs a new table.
- **The invariant pool** `invs{J; k; si}`: si is EXACTLY the regions of k's FREE locks (every free lock's base is a region
  of si, with length a nat; every region and every cell of si belongs to one), each region's contents (cells p … p+n−1, in
  order) accepted by J at that lock's index. **Added, not in F6's words:** two free locks never share a base (one region is
  one resource; without it an acquire of each would own the same region twice).
- **safe4{n+1; e; s; J; Q}** = (e terminal ⇒ Q at its value holds of s) ∧ for EVERY frame sf, lock table k and pool si with
  `invs{J; k; si}`, s0 = s ⊎ si ⊎ sf and `store_ok{s0}`: (e, (s0, k)) is not `fault4`, and every successor splits as
  s1 ⊎ si1 ⊎ sf (the SAME frame) with `invs` of the successor's table and safe4{n} at s1. The environment (other threads,
  other locks) is the re-quantification over sf and k at every step. `store_ok` of the whole store is a premise at every
  step, as in L2's triple (D6). A configuration with no successor that is not a fault (a blocked acquire) is safe:
  deadlock is F8's question, not the triple's. The terminal clause quantifies over the terminal fact (retv4 is defined
  only on a terminal); Q reads the returned value, a lock value included.
- **Adequacy** `adeq4` is F6's "every interleaving" form with the pool and frame explicit: from (e, (s0, k)) with
  s0 = s ⊎ si ⊎ sf, P s, invs, store_ok, every reach4 configuration is not fault4 and every reachable terminal splits as
  s1 ⊎ si1 ⊎ sf with invs and Q at s1 (Q ∗ the free locks' invariants, with the frame untouched). Proved (`adeq4`, by the
  induction `adeq4_aux` on the step count, carrying "for every index m, some split with safe4{m}") FROM one lemma not yet
  proved: **`l4succ_store_ok`** (a step keeps store_ok; L2's `step_store_ok` carried up: lockops leave the store as it is,
  L2's operations keep it by `effop_store_ok`). Until it is proved, adequacy is GROUNDED on it as an OWED premise, and the
  census says so.

## F14 status (2026-11-08 14:3x PST, by `date`; file hash before 2f9c751c0a2f8d33)
**`l4succ_store_ok` is PROVED** (virl4_tri 48/48 FRESH at 2094a6936), so adequacy no longer rests on an owed premise. Its
proof is `l4succ_store_aux`, the induction on the term with the pair quantified inside the motive (as `l4succ0_aux`): the
variable case has no successor; let-at-ret and app/if/join successors carry the pair sk unchanged; a let or par step maps
a child's successor, whose store is the child's (the induction hypothesis at that child); an eff step's store is
effstep4's, which for a lock operation is the input store exactly (`lockop_store_e`: every inl branch of lockop returns
(v, (s, k'))) and for an O2 operation keeps store_ok by L2's `effop_store_ok`. No reading of F6 changes; the census at
this sha is the verdict.

## F15. Amendment: the rules module and the frame rule's reading (2026-11-08 14:5x PST, by `date`; file hash before a38d5556f5b3bfd2)
Module `virl4_rules` (after virl4_tri in MetaprlInfo): the six rules of F6 (Q5's population), each a theorem about
`triple4` as virl4_tri defines it. **Declared AFTER the frame rule was proved** (stated and proved 14:4x–14:5x, this
section written at 14:5x): the reading below is the statement as proved, not chosen ahead of it.
- **frame** `triple4_frame`: {P} e {Q}₄ ⇒ {P ∗ R} e {v. Q v ∗ R}₄ for ANY R ∈ Assn, with the SAME table J; no side
  condition on R. Why none is needed here: safe4 re-quantifies the environment frame sf at every step, so R's cells ride
  in that frame (moved in at each step, `st3_frame_in`, and back out at each successor, `st3_frame_out`), and they are
  never in the free locks' pool si. The proof is `safe4_frame_aux`, induction on the step index.
- The store algebra it consumes is new here and stated pointwise from L2's `st_union`: `st_union_comm` (with
  `ljoin_comm`, `union_eta`), and L2's `st_union_la` / `st_union_ra` used in elimination form.
- par, newlock, acquire, release: not yet stated; each will be declared here before its proof.

## F15 let (2026-11-08 15:09 PST, by `date`; file hash before ac6b11e94ff09458). DECLARED BEFORE ITS PROOF: nothing of it is stated in a module yet.
- **let** `triple4_let 'R`: {P} e1 {v. R v}₄ and, for EVERY closed v ∈ BTerm{0}, {R v} e2[v] {Q}₄ give
  {P} let x <- e1 in e2 {Q}₄, all with the SAME table J. The premises' shape is L2's `triple_let` (virl2_rules), carried up
  unchanged so vir's Q5 count compares like with like: wf of J, P, e1, Q, R (R ∈ BTerm{0} → Assn), of the let at every
  closed bound term, and of e2[v] at every closed v; the body premise is the open sequent `v: BTerm{0} >- triple4{…}`.
- **Readings this fixes, said now:** (i) the body premise ranges over every closed term, not only the values e1 can
  return (as L2; strictly stronger than needed, never weaker); (ii) the let's step at `ret a` changes neither the store
  nor the lock table, so it costs ONE step index and nothing else: safe4{n+1} of the let at a terminal e1 is read from
  safe4{n} of e2[v], v = aeval4 a, at the same s, pool and frame; (iii) a let is never terminal, so its terminal clause is
  vacuous; (iv) a let whose bound term is `ret a` with a not a value faults, and is excluded by e1's own terminal clause
  (retv4 must be inl for R to hold), never by a side condition.
- **Plan, said before the proof so the proof can be read against it:** `safe4_let_aux`, induction on n, motive
  ∀e1 s. safe4{n; e1; s; J; R} ⇒ (∀v m s'. holds{R v; s'} ⇒ safe4{m; e2[v]; s'; J; Q}) ⇒ safe4{n; let; s; J; Q}. Two
  congruence facts for a GENERAL e1 (the step4_let_* / fault4_let_* equations are per head form): (K1) e1 not terminal ⇒
  fault4 of the let = fault4 of e1; (K2) a member of the let's l4succ is, for e1 not terminal, (let c'.1 in e2, c'.2) for a
  member c' of e1's l4succ, and for e1 = ret a, (e2[v], sk) with aeval4 a = inl v. Each is proved, none assumed.

## F15 let status (2026-11-08 15:34 PST, by `date`; file hash before a0f0717983cb801b)
**`triple4_let` is PROVED** (virl4_rules 24/24 FRESH at 1032d5dab), against the declaration above (3fdea281e), unchanged: the
statement, its four readings and its plan are the ones proved. What the plan named and the proof needed besides:
- K1 as `let_nofault_t` / `let_nofault_nt`, from `fault4_let_gen` (fault4 one level at a GENERAL bound term: no condition);
  K2 as `let_succ_cases` (conclusion form) and `let_succ_e` (its elimination on the last hypothesis), from `l4succ_let_gen`
  (l4succ one level at a general bound term; the body appears as e2[v] by reduce_subst). Both K-lemmas carry the let's wf
  at every closed bound term (`z: BTerm{0} >- e_let{…} in BTerm{0}`), which the declaration lists among triple4_let's
  premises; they needed it too, so it is a premise of each.
- `safe4_let_aux` by induction on n exactly as planned; at n+1 the case split is `term_cases` (is e1 terminal); the
  terminal case reads e1's terminal clause by `sumc4` on retv4 e1 (inr gives void; inl gives R at the value), and the
  successor is e2[v] at the SAME s, pool and frame (reading (ii)); the non-terminal case takes e1's successor's split and
  the induction hypothesis at its term.
- Kit restated in this module for its ML: `sumc4` (virl2_rules' sum_cases), `lmap_cfg_e` (mem_lmap_elim at Cfg4 on the
  last hypothesis). No reading of F6 changes; the census at this sha is the verdict.

## F15 par (2026-11-08 15:36 PST, by `date`; file hash before 0c9ac1dc8ab7fd06). DECLARED BEFORE ITS PROOF: nothing of it is stated in a module yet.
- **par** `triple4_par 'Q1 'Q2`: {P1} e1 {Q1}₄, {P2} e2 {Q2}₄ and, for EVERY closed v1, v2, {Q1 v1 ∗ Q2 v2} e[v1; v2] {Q}₄
  give {P1 ∗ P2} par{t1; t2; e1; e2; x1, x2. e} {Q}₄, all with the SAME table J. Q3: NO side condition naming a region;
  disjointness is the ∗ in the pre-condition and nothing else. Premises: wf of J, P1, P2, e1, e2, Q, Q1, Q2 (each Qi ∈
  BTerm{0} → Assn), of the par at every closed pair of sides, and of e[v1; v2] at every closed pair; the body premise is the
  open sequent `v1: BTerm{0}; v2: BTerm{0} >- triple4{…}`.
- **Readings this fixes, said now:** (i) par BINDS (F1, L4-E1), so its post-condition is the body's: the join consumes
  Q1 v1 ∗ Q2 v2 at the same s, pool and frame, and costs one step index (as let's step at ret, F15 let (ii)); (ii) a side's
  step is a step of the par: the stepping side's successor is read at the index the par's successor is read at, and the
  IDLE side at one index lower, which needs safe4's downward closure `safe4_mono` (safe4{n+1} ⇒ safe4{n}); it is proved,
  never assumed; (iii) while one side steps, the other side's cells ride in the environment frame, exactly as R's cells
  do in the frame rule (st3_frame_in / st3_frame_out with sR the idle side's store), and the two sides share the one pool
  si of free locks' regions; (iv) a par of two terminals is not terminal: it joins, and if its join is stuck it faults,
  which the two terminal clauses exclude (retv4 must be inl at each side for Qi to hold).
- **Plan:** `safe4_mono` by induction on n; `safe4_par_aux`, induction on n, motive ∀e1 e2 s1 s2 s.
  st_union{s; s1; s2} ⇒ safe4{n; e1; s1; J; Q1} ⇒ safe4{n; e2; s2; J; Q2} ⇒ safe4{n; par; s; J; Q}, the body premise
  quantified over every v1 v2 m s'; step4_par and fault4_par (virl4_step) are already one-level equations at GENERAL
  sides, so the case split is the append of three lists (join · left · right) and fault4's band/bor.
- **Amendment to the premises above, still BEFORE any proof (2026-11-08 15:40 PST; file hash before d0f9da2e6c9e543e):** the body's wf is
  ALSO carried as `bind{x1. bind{x2. e[x1; x2]}} ∈ BTerm` with `bdepth{…} = 2 ∈ nat`, the form virl1_ktyok's par rule
  already uses, because the join (`join4`, `join4_0_wf`) reads the body as that bind; deriving it from the par's own wf
  would cost a shape inversion of the par node that adds nothing to the rule. Two wf premises more than F15 par listed,
  said here so vir's count reads them.

## F15 par status (2026-11-08 16:17 PST, by `date`; file hash before 1ac157549dad8554)
**`triple4_par` is PROVED** (virl4_rules 34/34 FRESH at 4e14af95f), against the declaration above (9ddae8cd6) and its one
amendment (edb4a3917, the body's bind wf), both written before any of it was proved; the statement and the four readings
are the ones proved.
- (ii) holds as declared: `safe4_mono_aux` (safe4{n+1} ⇒ safe4{n}, induction on n) is proved and used for the idle side.
- (iii) holds as declared: for a left step the right side's store rides in the environment frame (`frame_in_e` with sR the
  right store, back out by `frame_out_e`); the right step is the same after `comm_e`; both sides see the one pool si.
- (i)/(iv): the join is the body at e[v1; v2] at the same s, pool and frame, its pre-condition built by `star4_intro` from
  the two terminal clauses; `par_nofault` reads both terminal clauses (retv4 inl at each terminal side), so a stuck join
  is excluded by them and by no side condition.
- Kit: `par_succ_cases` / `par_succ_e` (join · left · right, from step4_par, already general), `par_nofault` (from
  fault4_par), `tr_true` / `ntr_false` / `nottrue_false` (booleans read off propositions), `star4_intro` (L2's
  star_intro restated for this module's ML). No reading of F6 changes; the census at this sha is the verdict.

## F16. CE (F9), the module and its reading (2026-11-08 16:20 PST, by `date`; file hash before 495f39a76650d517). DECLARED BEFORE ANY OF IT IS BUILT.
Module `virl4_cons` (after virl4_rules in MetaprlInfo).
- **"No par, newlock, acquire, release or lockv" is a DEEP predicate** `l4free{e}`: a term recursion, true at a variable,
  false at a node whose operator is par_op, lockv_op, newlock_op, acquire_op or release_op, else the conjunction over every
  subterm (binders included). Deep, not head-only, because a lockv inside a λ-body or a let body becomes a redex after one
  step; F9's own statement is one step, so the shallow form would also serve it, and the deep one is chosen to be the form
  a multi-step corollary can reuse.
- **The step half, as one equation:** for e ∈ BTerm{0} with l4free{e}, for every s and k,
  `l4succ{(e, (s, k))} = opt2l{decide{l2step{(e, s)}; c. inl{(fst c, (snd c, k))}; x. inr it}} ∈ list{Cfg4}`.
  This is F9's "[(e′, σ′, L)] iff inl{(e′, σ′)}, and nil iff inr" in one statement, with L carried unchanged.
- **The fault half:** for the same e, `fault4{(e, (s, k))} = is_fault{(e, s)} ∈ bool`.
- **The typing half** (tc4 = tc2 on such e) is the third statement, taken after the other two.
- **Plan:** `aeval4` agrees with `aeval2` on any term whose HEAD is not lockv (aeval4 differs from aeval2 at the head
  only), so `argev4 = argev` on an argument list none of whose heads is lockv. `effstep4` at a non-lock operation is
  `effop` with k carried (its own definition). Then one bterm induction per half, with a case per head form, as
  l4succ_store_aux is built.
- **Amendment to F16, BEFORE any CE statement is proved (2026-11-08 16:24 PST; file hash before 96d5aedddd6a2d6b):** the predicate is
  **membership in L2Run** (virl2_sig: `Lang{SubOp{sig_ops{sig2} @ [unit_val; capv]}}`, L2's own configuration
  language), NOT a new recursion. CE's premises read `e ∈ BTerm{0}` and `e ∈ L2Run`. Why, found while building: the
  deep recursion `l4free` cannot be shown boolean on arbitrary terms without an induction whose own statement does not
  type-check (its wf needs its result), whereas L2Run is the object's language for exactly F9's terms: no par, no lock
  operation, no lockv, anywhere, binders included. It brings `lang_induction` (virl1_hoas_lang) as the induction
  principle. The statements and the plan above are otherwise unchanged. `l4free` is withdrawn: it is defined in
  virl4_cons at no use and is deleted before the module is censused.
- **F16 status, the step and fault halves (2026-11-08 17:19 PST, by `date`; file hash before 56530a79fb1e5ca6):** both are PROVED
  as declared above, with the amendment's premise (`e ∈ BTerm{0}`, `e ∈ L2Run`). `ce_step` and `ce_fault` are in virl4_cons.
  Each is proved from an `_aux` motive by induction on L2Run (`lang_elim`), with the store and table quantified inside. The
  step half's FRESH replay read 12/12 with census GROUNDED 12 and 0 prims (vir dc58794fb). The fault half's replay was in
  progress when this line was written; its result goes on a separate line. **No red control was run for either half**, a
  declared hole: a mutant of l4succ or fault4 would rebuild every virl4 module.
- **F16 note, the typing half's motive, BEFORE any typing-half proof (2026-11-08 17:19 PST):** the statement stays as declared:
  tc4 = tc2 on e ∈ BTerm{0} with e ∈ L2Run. **Its induction cannot run over L2Run.** tc4m and tc2m recurse on bodies with
  `a_tvar{ty}` or `a_cvar{n}` substituted, and tvar_op and cvar_op are NOT in l2run_ops (measured: l2run_ops =
  sig_ops{sig2} @ [unit_val; capv]). The auxiliary motive is therefore over **L2T := Lang{SubOp{l2run_ops @ [tvar_op; cvar_op]}}**,
  which is L2Run plus the checker's own two atoms, with m, n and dl quantified inside. It is specialized to L2Run by Lang
  monotonicity. Beside it, three things are owed: ty_eq4 = ty_eq2 and no_cap4 = L2's cap test on L2T terms (no lock_op
  occurs), and the fact that substituting an a_tvar or a_cvar atom into an L2T body stays in L2T. This changes no reading. It
  is method, written down first because it widens the language an induction is run over.
- **F16 status, the fault half's replay (2026-11-08 17:30 PST; file hash before 0d2ec258ba8e505d):** the 15-lemma FRESH replay
  (step and fault halves together) read 15/15, with census virl4_cons GROUNDED 15 and 0 prims, and every other virl4 module
  unchanged. The typing half is not started.
- **Amendment to the F16 typing-half note, BEFORE any typing-half proof (2026-11-08 17:38 PST, by `date`; file hash before
  1cd29bb9e9c98b96):** the statement is unchanged (tc4 = tc2 on e ∈ BTerm{0} with e ∈ L2Run). The METHOD changes, found by
  measuring the L2 arm's own proof of the same shape (virl2_sems: tc2m ~ tc2r): **L2T is withdrawn.** The induction is
  `lang_elim` on **L2Run itself**, with the outer binders instantiated by TOKENS (a_tvar{ty} or a_cvar{k}) through `substl`, as
  virl2_sems and virl2_cons1 do. The recursive calls on `subst{body; a_tvar{t}}` are then instances of the child's motive at a
  longer token list, so no language needs to contain the tokens. The conclusion is a SQUIGGLE, tc4m ~ tc2m, for every mode,
  counter and name list (a squiggle is never an antecedent). Two things are owed first, each its own lemma group:
  (1) **tc2m is total on closed token instances** (tc2m ∈ BTerm{0} + unit), a port of virl2_semt's tc2r_tait to tc2m. The case
  splits on a child's result need a TYPED result; tc2r is total but differs from tc2m on capv, and L2Run contains capv.
  (2) **lock-freeness**: a boolean `lf` (no lock_op anywhere in a term), true on L2Run, under which ty_eq4 = ty_eq2,
  no_cap4 = no_cap and tc_arrow4 = tc_arrow2. The motive carries that every inl result of tc2m is lf, and the tvar tokens are
  lf. This changes no reading.
- **F16 status, the typing half's two owed lemma groups (2026-11-08 18:36 PST, by `date`; file hash before 9d6f71d68db016af):** both PROVED.
  (1) `virl4_tc2t`: tc2m ∈ BTerm{0} + unit on every closed token instance (tct_tait, tct0_wf), a port of virl2_semt; 32/32
  FRESH, census GROUNDED 32, 0 prims (vir d80864262). (2) `virl4_cet`: lockfree, lockfree_l2run, ty_eq4_lf, no_cap4_lf,
  tc_arrow4_lf; 17/17 FRESH, census GROUNDED 17, 0 prims (vir 3508d0d7c). Every other virl4 module unchanged. The main
  statement (tc4 = tc2) is not started.
- **Amendment to the typing half's method, BEFORE the main statement's proof (2026-11-08 18:37 PST, by `date`; file hash before 1b9190faee14b0ba):**
  the main induction takes virl2_sems's exact shape, so its 1.3 MB script can be ported: RAW `bterm_induction` with
  source tokens (tokS: a_tvar / a_cvar), and a BOOLEAN condition on the INSTANCE in place of sems's capv-free `cvf`:
  **`l2ok{t}`** is false at a node whose operator is L4-only (is_l4op: par, lockv, the lock operations) or lock_op, else
  the band over the subterms (cvf's own recursion, with that test). The conclusion: tc4m ~ tc2m, and every inl result of
  tc2m is l2ok, for every mode, counter and name list. The stated premise e ∈ L2Run enters by `l2ok_l2run` (lang_elim,
  as lockfree_l2run). The lang_elim-on-L2Run reading of the 17:38 amendment is superseded by this one; the statement is
  unchanged and this changes no reading.
- **Amendment to the typing half's method, the RESULT fact, BEFORE the main statement's proof (2026-11-08 19:03 PST, by `date`; file hash before 5377129ad55f6e87):**
  the main motive `ceP` is virl2_sems's `srcP` with tc4m on the left and tc2m on the right, and NOTHING ELSE: the fact
  "every inl result of tc2m on an l2ok instance is l2ok" is NOT a conjunct of ceP. It is its own lemma group (`virl4_cer`,
  a raw bterm induction of virl4_tc2t's shape over the same tokS instances), used by ceP's node case wherever ty_eq4,
  no_cap4 or tc_arrow4 meets a child's result (through l2ok ⇒ lockfree and ty_eq4_lf / no_cap4_lf / tc_arrow4_lf). Why:
  it keeps ceP's node case a mechanical port of sems's generated srcP_mk script, and every FIRST argument of ty_eq4 /
  tc_arrow4 in tc4m is a child's result or the instance's own annotation, so ty_eq4_lf (first argument) suffices and no
  second-argument lemma is owed. The declared conclusion (tc4m ~ tc2m, and every inl result of tc2m is l2ok) is unchanged,
  stated as two lemmas; this changes no reading.
- **F16 status, the RESULT fact (2026-11-08 20:32 PST, by `date`; file hash before aa28b352f881519a):** PROVED. `virl4_cer`:
  46/46 FRESH, census GROUNDED 46, 0 prims (vir 3a4bbdde5); every other virl4 module unchanged. Its closed form `cer0_wf`:
  on e ∈ BTerm{0} with l2ok{e}, tc2m{m; n; dl; e} ∈ {rr: BTerm{0} | l2ok rr} + unit. **A CORRECTION to the 19:03 amendment's
  description, not to any statement:** it said the group is an induction "over the same tokS instances". The built induction
  is virl4_tc2t's, over tc2t's tok2 instances (list{BTerm{0} + (int + int)}). ceP's node case uses only `cer0_wf`, which is
  stated on closed terms with no token list, so the token kind of the induction does not enter it. This changes no reading.
  The main statement (tc4 = tc2) is not proved; ceP_mk is next.
- **F16 status, the TYPING half (2026-11-08 21:55 PST, by `date`; file hash before a57a36962014849e):** PROVED as declared.
  `virl4_ceq`: `ce_typing` — on e ∈ BTerm{0} with e ∈ L2Run, tc4m{m; n; dl; e} ~ tc2m{m; n; dl; e} for every mode m, counter n
  and name list dl — and its top-level form `ce_tc` (tc4{n; dl; e} ~ tc2{n; dl; e}). 25/25 FRESH, census GROUNDED 25, 0 prims;
  every other virl4 module unchanged. The route is the one the 17:38 amendment named: `ce_tait`, a raw bterm induction over
  the four motives ceP / ceArg / ceRest / ceEffa (virl2_sems's src_tait shape), gives `tc4m_tc2m` on closed l2ok terms; then
  `l2ok_l2run` (every L2Run term is l2ok, by lang_elim, the twin of virl4_cet's lockfree_l2run) discharges the l2ok premise.
  The node case's three effect-argument reads use new lemmas `ce_argl_at` and `ce_argl_b1/b2/b3a/b3b` (a position of a closed
  l2ok term's argument list is a closed l2ok term, from virl2_sem's argl_cl and virl4_cem's l2ok_argl_aux). This changes no
  reading. With the step and fault halves (17:19), all three CE statements of F16 are proved.
  **LIMITS:** no red control (a mutant of the statement) was run on this module; the census says every rule is grounded in
  the kernel, not that the statement is the one a reader wants — that is the reading above, unchanged since 16:20.
- **F16 typing-half note, the red control (2026-11-08 22:11 PST, by `date`; file hash before 036992167cf972c0):** the LIMITS line of the entry directly
  above ("no red control was run on this module") is now SUPERSEDED: a premise mutant was run — ce_typing with `'e in L2Run`
  deleted reads 24/25, ce_typing incomplete (its open goal is l2ok{e} = btrue); restored, 25/25 again (tools l4/MUTANT-ce.txt).
  It remains a premise mutant, not a semantic one (no mutant of tc4m's or l2ok's clauses was run).

## F17. Amendment: the lock rules' reading, LOCK KNOWLEDGE in safe4 (2026-11-08 22:13 PST, by `date`; file hash before e9fabf7e9119dcb1). DECLARED BEFORE ANY OF IT IS BUILT.
vir's ruling 11-08 16:22 (@99,260,235): (A), a release premise ∀i. J i c, is a declared departure only; a lock-knowledge reading
is IN under five conditions, the mechanism the arm's. (vir's text says "F16"; F16 was taken by CE at 16:20, so this is F17.)
**4e14af95f stands on the record** (frame, let, par on F14's safe4, virl4_rules 34/34); everything below is a NEW module pair and
its re-proof is a separate ledger line. Nothing of virl4_tri or virl4_rules is edited.
- **The knowledge** `Know = list{int × (int × (int × int))}`: entries (ℓ, p, n, i) = a lock's IDENTITY — its id, its region's
  base and length, its invariant index. **Never a contribution, a count or a value** (condition 1); N1-V and N4-V stay
  configuration invariants on ⟶₄ (H5(a)).
- **The tie to ⟶₄'s real table** `ktie{g; k; si}` (condition 4): for every entry (ℓ, p, n, i) of g, the table's base column
  maps ℓ to p and its index column maps ℓ to i, and if ℓ is FREE in k the pool's region table maps p to n. (Length is tied
  only through the free pool, where invs already puts the region; a held lock's region is its holder's, so an L2 `free`
  needs no side condition about locks.)
- **Assertions** `AssnK = Know → Assn` (Assn is L2's, unedited). Satisfaction is **up-closed by construction**:
  `holdsK{P; g; s} := ∃g0. g0 ⊆ g ∧ holds{P g0; s}` (⊆ = every entry of g0 is an entry of g). So every assertion is persistent
  in the knowledge, and none needs a side condition for it. Star is pointwise and on the STORE part: (P ∗ R) g = P g ∗ R g
  (condition 2).
- **The embedding** (condition 3) `lift{P} = λg. P` for P ∈ Assn, so holdsK{lift P; g; s} ⇔ holds{P; s}; L1–L3 and L2's
  assertions are unedited and the lifted L2 operation rules read L2's statements through it.
- **islock** `islock{ℓ; p; n; i} = λg. λs. (ℓ, (p, (n, i))) ∈ g ∧ s is the empty store`: persistent (up-closed), duplicable
  (islock ⊢ islock ∗ islock) and separating nothing (it owns no cell) — F5's words. It only GROWS: see the step clause.
- **safe4K{n; e; s; g; J; Q}**, Q : BTerm{0} → AssnK, = F14's safe4 with g carried: at n+1, (e terminal ⇒ holdsK{Q w; g; s}) ∧
  for every sf, si, s0, k with invs{J; k; si}, **ktie{g; k; si}**, s0 = s ⊎ si ⊎ sf and store_ok{s0}: (e, (s0, k)) is not fault4,
  and every successor c splits as s1 ⊎ si1 ⊎ sf with invs and **∃g1. g ⊆ g1 ∧ ktie{g1; c's table; si1}** and safe4K{n; e'; s1; g1}.
  g grows only where the thread's own step makes a lock (newlock); the environment's newlocks are not in g (a thread knows
  only what it was told), which costs nothing because the re-quantification over k at every step already admits them.
- **triple4K{J; P; e; Q}** := ∀n s g. holdsK{P; g; s} ⇒ safe4K{n; e; s; g; J; Q}.
- **Adequacy's closed instance starts from NO knowledge** (condition 4): `adeq4K` is F14's adeq4 for triple4K at g = nil
  (holdsK{P; nil; s}), the form N1-S and N4-S use.
- **The three rules, each at its lock's own index, in F6's form:**
  - `triple4K_newlock`: {RegionAt(p, n, c) ∗ ⌜J i c⌝} newlock(capv p, i) {v. ∃ℓ. ⌜v = lockv ℓ⌝ ∗ islock(ℓ, p, n, i)} — the
    region goes to the pool (newlock's lock is free), and the new entry is the step's g1.
  - `triple4K_acquire`: {islock(ℓ, p, n, i)} acquire(lockv ℓ) {v. ⌜v = capv p⌝ ∗ islock(ℓ, p, n, i) ∗ ∃c. RegionAt(p, n, c) ∗ ⌜J i c⌝}.
  - `triple4K_release`: {islock(ℓ, p, n, i) ∗ ∃c. RegionAt(p, n, c) ∗ ⌜J i c⌝} release(lockv ℓ, capv p) {_. islock(ℓ, p, n, i)}
    — the region leaves and its contents must satisfy J i (so N3 still has no triple).
  RegionAt is L2's/L3's, lifted. Exact term forms are stated in the module and quoted in its status entry.
- **The re-proof**: frame (no side condition on R, for every program), let, par (Q3's no-region side condition, unchanged) on
  safe4K, a separate ledger line beside 4e14af95f. Q5's six are then these six on triple4K.
- **Red controls** (condition 4): for each lock rule a premise mutant, and **one mutant that BREAKS THE TIE**: ktie with its
  base clause dropped, under which acquire's postcondition (v = capv p) must become unprovable.
- **What would show this reading wrong:** a lock rule provable with ktie removed entirely (the knowledge would then be decoration);
  or frame needing a side condition on R.
- **Amendment to F17, BEFORE the frame rule's re-proof (2026-11-08 22:16 PST, by `date`; file hash before 76070edcf1cda631):** the STAR changes, found while
  porting the frame rule. F17 said star is pointwise, (P ∗ R) g = P g ∗ R g. That fails the frame rule's terminal clause: Q's and R's
  witnesses are two different sub-knowledges g1, g2 ⊆ g, and a raw Know → Assn need not be monotone, so no single g0 carries both.
  **Star is now** `starK{P; R} = λg. λs. ∃s1 s2. s = s1 ⊎ s2 ∧ holdsK{P; g; s1} ∧ holdsK{R; g; s2}` (each side up-closed, then
  joined at the same g). It is still on the STORE part, still separates no knowledge, and lift commutes with it
  (holdsK{starK{lift P; lift R}; g; s} ⇔ holds{star{P; R}; s}). No other clause of F17 changes; nothing of F17 is proved yet
  beyond its definitions' well-formedness (virl4_trik, 17 lemmas, uncommitted).
- **Second amendment to F17, BEFORE par and the lock rules (2026-11-08 23:04 PST, by `date`; file hash before 7b7dd8396cb78cc8):** safe4K becomes **Kripke in
  the knowledge**, and ktie gains a functionality clause. Found while stating par, before any of it is built.
  - **The defect:** par's induction needs the right side, safe at g, to be safe at the left side's grown knowledge g1 ⊇ g. With F17's
    safe4K that is not provable: a thread that does not know lock ℓ can free and re-allocate ℓ's base after its holder freed it, then
    release ℓ with a region of ANOTHER length, so the length tie of a knowledge containing ℓ breaks on a step that is safe at g.
  - **The change:** at n+1, safe4K{n+1; e; s; g} quantifies, for every sf, si, s0, k, **over every g' with ksub{g; g'} and
    ktie{g'; k; si}** (instead of ktie{g; k; si} alone), and each successor's knowledge g1 extends **g'** (ksub{g'; g1}). The terminal
    clause stays holdsK{Q w; g; s}. **So safe4K is monotone in g by construction** (a larger g quantifies over fewer g'), which is what
    par needs, and an ignorant thread's length-breaking release is unsafe, because it is checked in the worlds where ℓ is known.
  - **ktie's new clause:** two entries with the same lock id carry the same length (base and index already agree through the table
    columns). Without it a world holding two lengths for one held lock is tied, and no release could keep it tied.
  - **Unchanged:** Know, holdsK, starK, liftK, islock, triple4K, the three rule forms, adeq4K from nil, the red controls, and vir's five
    conditions as mapped at e72d35952. **Superseded on the record, not deleted:** virl4_trik's frame (bd41ef229) and let (this shift)
    were proved on the first-amendment safe4K; both are re-proved on this one, and the earlier commits stand as history.
- **F17 text fix, vir's reading 23:08 (@99,328,903) (2026-11-08 23:09 PST, by `date`; file hash before e20ea606fe5f7adf):** the step-clause sentence *"g grows only
  where the thread's own step makes a lock (newlock); the environment's newlocks are not in g (a thread knows only what it was told)"*,
  and the same claim in my condition-2 mapping at e72d35952, are **STRUCK**: they were never true of the definition (∃g1 was never
  restricted to newlock) and are false under the second amendment (g1 extends a universal world g'). **The true statement:** the
  knowledge never shrinks along a step (ksub), and every entry names a lock in ⟶₄'s real table (ktie, in every world the step is
  taken in). Condition 2 is read as that. The module header's "grown only by the thread's own steps" is corrected the same way.
- **F17 status, frame · let · par on the second amendment (2026-11-09 03:50 PST, by `date`; file hash before 2bd9af471ba0bee9):** `triple4K_frame`,
  `triple4K_let` and **`triple4K_par` are PROVED** on the Kripke safe4K; virl4_trik 38/38 FRESH, census GROUNDED 38, 0 prims, every other virl4 module unchanged, at a3ba77414.
  - frame and let: the statements are unchanged from the first-amendment proofs (bd41ef229, 5a5f78123); both aux lemmas are
    re-proved, the step clause now taken in every tied world gw ⊇ g and each successor's g1 ⊇ gw.
  - **par, as the second amendment says it needs:** both sides at the SAME knowledge g. A left step of e1 at the world gw yields
    g1 ⊇ gw; the right side, safe at n+1 and g, is brought to n by `safe4K_mono_aux` and to g1 by `safe4K_kmono` (g ⊆ gw ⊆ g1 by
    `ksub_trans`), then the IH at n and g1. The right step is the mirror (after `comm_e`). The join is the body at e[v1; v2] at the
    same s and pool, at the world gw (ksub_refl), its pre-condition built by `starK_intro` from the two terminal clauses, each
    lifted from g to gw by `holdsK_mono`. `par_nofault` and `par_succ_e` are virl4_rules' and are reused unchanged.
  - `triple4K_par`'s pre-condition is starK{P1; P2}: unfolded at g to a sub-knowledge g0 ⊆ g and two stores; each side's
    holdsK at g0 is lifted to g by `holdsK_mono`, and the two triples give the sides at g.
  - **Kit added (all proved here):** `safe4K_kmono_aux` / `safe4K_kmono` (monotone in g, one level, no induction; the second
    amendment's "monotone by construction", now a theorem), `safe4K_mono_aux` (down-closed in n), `starK_intro`, and
    `postK1/2/3_wf` (the successor post as a type at each binder: closes the witness wf goals that cost ~48 s each under the
    generic closer).
  - **Red control (MUTANT-kmono, tools 56b48da):** each successor extending g instead of the world gw (`ksub{gw; g1}` -> `ksub{g; g1}`,
    same binders, the tactic unchanged): `safe4K_kmono_aux` opens exactly at its step goal, successors at g1 needing ksub(g1; g2) where
    the hypothesis gives only ksub(g; g2). Restored byte-equal, proved again. LIMIT: one clause mutated; par not replayed under it.
- **Third amendment to F17, BEFORE the lock rules (2026-11-09 04:28 PST, by `date`; file hash before 30225279bf3fe364):** ktie gains a
  **held-column clause**. Found while stating `triple4K_acquire`, before any of it is built.
  - **The defect:** ktie ties an entry's base column (fst k) and index column (snd (snd k)), and the pool's length when the lock is
    free, but says nothing of the held column (fst (snd k)). safe4K quantifies over every table k tied to the world, so it admits a k
    whose held cell for ℓ is missing (inr) or holds a number other than 0 and 1. ⟶₄'s acquire on such a k has no step (lockop is
    inr) and is not blocks4 (that needs held = 1), so it is fault4: acquire would be unprovable from islock alone. release meets the
    same table (it needs held = 1, and only acquire blocks).
  - **The change:** ktie's first clause adds, for every entry (ℓ, p, n, i) of g, `lget{fst{snd{k}}; ℓ} = inl{0} or lget{fst{snd{k}}; ℓ}
    = inl{1}`. Every ⟶₄ step keeps it (newlock writes 0, acquire 1, release 0, an L2 op keeps the table), so it is a real property of
    every reachable table, and adeq4K's g = nil makes it vacuous at the start.
  - **What release then gets:** the thread holds RegionAt(p, n, c), so the pool cannot also hold p (s0's region table is a disjoint
    union), so ℓ is not free (ktie's length clause would put p in the pool), so held ≠ 0, so held = 1 by the new clause.
  - **Unchanged:** every other clause of F17 and its two amendments, the three rule forms, adeq4K from nil, the red controls. The frame,
    let and par proofs pass ktie through unchanged and are re-run on this definition; `ktie_univ` is re-proved.
- **F17 status, ACQUIRE on the third amendment (2026-11-09 06:40 PST, by `date`; file hash before 70f5f2f40fd4803b):** `triple4K_acquire` is
  **PROVED**: virl4_trik 107/107 FRESH, census GROUNDED 107, 0 prims, every other virl4 module unchanged, at 54766f1d3.
  - **The rule, as stated in the module:** for J ∈ InvT, l, p, i ∈ int, n ∈ nat, and `e_eff{ty; acquire_op; args_cons{lockv{l}; args_nil};
    x. e_ret{x}}` ∈ BTerm{0}: `triple4K{J; islock{l; p; n; i}; that term; acqpost{J; l; p; n; i}}`, where
    `acqpost = λv. starK{liftK{pure{v = capv{p} in BTerm{0}}}; starK{islock{l; p; n; i}; liftK{aex{list{int}; c. star{lrat{p; n; c}; pure{J i c}}}}}}`.
  - **The assertion forms (exact):** `islock{l; p; n; i} = λg. λs. mem{(l, (p, (n, i))); g; KEnt} ∧ emp s`. `lrat{p; n; c}` (RegionAt
    with contents) `= λs. rcont{st_h s; p; n} = inl c ∧ (∀q. lget{st_r s; q} = if q = p then inl n else inr) ∧ (∀a. lget{st_h s; a} = inr
    ∨ p ≤ a < p + n)`: the region table maps p to n and nothing else, and the heap holds exactly the cells of [p, p+n), with contents c.
    The value equation is an equality in BTerm{0}, not ~ (a ~ type is well-formed here only when it holds, so it cannot be a pure
    assertion over every v). n is a nat premise because rcont is typed at nat.
  - **How it goes:** at n+1 the term is not terminal; in each world gw ⊇ g tied to (k, si), islock's entry is in gw, so ktie gives the
    base p, the index i and (third amendment) the held cell 0 or 1. Held 0: lockop steps to `e_ret{capv p}` with table kacq{k; l}
    (held 1 at l); the successor's thread store is `skeep{si; p; n}` (the region's part), the pool is `sdrop{si; p; n}` (the rest),
    the knowledge is gw. invs (I1, `invs_acq`: the other free locks keep their regions, disjoint from [p, p+n) by store_ok's
    non-overlap on s0 and by invs' distinct bases), ktie (K1, `ktie_acq`), the union (S6, `st_union3_acq`), and the post at
    `e_ret{capv p}` (T1 `safe4K_ret`, P1 `post_acq`, with c and J i c from invs at l). Held 1: blocks4 holds, so no fault and no successor.
  - **Kit added (all proved here):** filters hkeep/rkeep/rdrop and skeep/sdrop with their lookups (S1, S3, S4; S2 is virl2_stok's
    lget_hfree), st_union_split (S5), st_union3_acq (S6), rcont_cong_aux / rcont_hkeep / rcont_hfree, safe4K_ret, base_ne,
    region_disj, pool_in_s0, lock_ne, region_base_ne, lkfree_kacq(_intro), invs_acq, held_kacq01, ktie_acq, lrat_skeep, post_acq,
    islock_e, ksub_mem, ktie_e, inv_at, lget_det, inl_inj.
  - **LIMIT:** no red control has been run on acquire yet; the held-clause mutant and ktie's base-clause mutant come next.
- **F17 red controls for acquire (2026-11-09 06:41 PST, by `date`; file hash before 4c8a17c118eb8e5f; tools d53c117):** two mutants of ktie, each applied to
  the theory at 54766f1d3, rebuilt, and `ktie_e` (acquire's only source of the table facts it uses) driven with a tactic that closes
  every other conjunct. **MUTANT-held** (the third amendment's clause dropped): exactly one goal opens,
  `lget{fst{snd{k}}; l} = inl{0} or ... = inl{1}`, and no hypothesis mentions the held column. **MUTANT-base** (the base clause
  dropped): exactly one goal opens, `lget{fst{k}; l} = inl{p}`, the fact acquire's `v = capv p` rests on. Both restored byte-equal
  (cmp) and green again (ktie_e and triple4K_acquire close). LIMIT: the mutants are driven at ktie_e, not by a full replay of
  triple4K_acquire under each; acquire's statement is false without either clause (a held cell outside {0, 1} faults; another base
  returns another capv), so no other proof route exists to find.
- **F17 text note, vir's reading 06:42 (@99,411,706) (2026-11-09 06:43 PST, by `date`; file hash before 7b3991cce6a9e706):** F17's *"RegionAt is
  L2's/L3's, lifted"* does not describe the module. **lrat{p; n; c} is a NEW L4 assertion** defined in virl4_trik (any length n ∈ nat,
  exact footprint, contents a list), neither L2's region{p; n} (cells ∗ rpiece, contents existential) nor virl3_tri's l3_rat (length
  87, contents by a function), and it is not lifted. liftK's embedding of L2 assertions is unchanged. **OWED before N1-V / N4-V are
  proved:** a declaration of which way they go — a bridge from lrat to L2's region/pto, or load/store rules of their own over lrat.
- **F17 RELEASE, declared before it is built (2026-11-09 06:48 PST, by `date`; file hash before 4e75d147b43472ad):** the rule as it will be stated in virl4_trik:
  for J ∈ InvT, l, p, i ∈ int, n ∈ nat, and `e_eff{ty; release_op; args_cons{lockv{l}; args_cons{capv{p}; args_nil}}; x. e_ret{x}}` ∈ BTerm{0}:
  `triple4K{J; relpre{J; l; p; n; i}; that term; λv. islock{l; p; n; i}}`, where (a definition, quoted exactly)
  `relpre{J; l; p; n; i} = starK{islock{l; p; n; i}; liftK{aex{list{int}; c. star{lrat{p; n; c}; pure{J i c}}}}}` — F17's
  {islock(ℓ,p,n,i) ∗ ∃c. RegionAt(p,n,c) ∗ ⌜J i c⌝} release(lockv ℓ, capv p) {_. islock(ℓ,p,n,i)}, with RegionAt = lrat (the 06:43 entry).
  - **How it will go:** the pre gives, at s itself, the entry in g and lrat{p; n; c} with J i c (the two emp sides are dropped pointwise).
    In each world gw ⊇ g tied to (k, si) with s0 = s ⊕ si ⊕ sf: ktie gives base p, index i, held 0 or 1; **held 0 is impossible** — ℓ
    would be free, so ktie puts p in si's region table while lrat puts it in s's, and the union's region table is disjoint. So held = 1,
    p = p, and lockop steps to `e_ret{a_unit}` with table krel{k; ℓ} (held column 0 at ℓ, nothing else changed). The successor's thread
    store is st0, its pool is s1 = s ⊕ si (st_union3's own witness), its knowledge gw. invs{J; krel; s1}: ℓ newly free with region p,
    length n, contents c (rcont read through the union), J i c from the pre; every other free lock as in si; distinct bases (a second
    free lock at p would put p in si too); s1's regions are p (owner ℓ) and si's; s1's cells lie in [p, p+n) or in si's regions.
    ktie{gw; krel; s1}: columns kept; held stays in {0, 1}; a free entry at ℓ has base p and (ktie's length clause) length n, read
    from s; any other free entry reads from si. The post islock at st0 holds by the entry in gw.
  - **Red control (to run):** ktie's held clause dropped ⇒ the held-0 contradiction is unreachable for a held cell of 2, and the step
    faults; the release must open exactly there.
- **N1-V / N4-V's route, declared before either is built (vir's ask 06:42, @99,411,706) (2026-11-09 07:12 PST, by `date`; file hash before f43ade2d40edd33c):**
  **neither arm of the ask — no bridge from lrat and no load/store rules over lrat.** N1-V and N4-V stay what H5(a) and F17's
  first clause say they are: CONFIGURATION INVARIANTS ON ⟶₄, proved by induction over the reachable configurations (reach4) from
  the program's start, reading the TERM (thread progress), the concrete store s0 and the lock table k directly. Neither uses
  triple4K, lrat, islock or the knowledge g, so neither depends on how lrat relates to L2's region/pto. N4's `b(s)` is read from s0
  at ℓb's base whether ℓb is free or held (the region is in s0 in both cases; only who owns it changes), which is the store reading
  H5(a) names. **If a proof of either turns out to need the triple logic, that is a change of route and is declared before it is
  taken.** lrat remains a new L4 assertion used by the lock rules only (the 06:43 entry).
- **F17 NEWLOCK, declared before it is built (2026-11-09 07:13 PST, by `date`; file hash before ddc8fbbcf0406e75):** the rule as it will be stated in virl4_trik:
  for J ∈ InvT, p, i ∈ int, n ∈ nat, an index atom j ∈ BTerm{0} with `aeval4{j} ~ inl{j}` (a value) and `vdec{j} = i`, and
  `e_eff{ty; newlock_op; args_cons{capv{p}; args_cons{j; args_nil}}; x. e_ret{x}}` ∈ BTerm{0}:
  `triple4K{J; liftK{aex{list{int}; c. star{lrat{p; n; c}; pure{J i c}}}}; that term; nlpost{p; n; i}}` with
  `nlpost{p; n; i} = λv. aexK{int; l. starK{liftK{pure{v = lockv{l} in BTerm{0}}}; islock{l; p; n; i}}}` (an ∃ over the new id
  inside the knowledge-indexed assertion; its exact form is quoted at the status entry) — F17's
  {RegionAt(p,n,c) ∗ ⌜J i c⌝} newlock(capv p, i) {v. ∃ℓ. ⌜v = lockv ℓ⌝ ∗ islock(ℓ,p,n,i)}, RegionAt = lrat.
  The index ARGUMENT is the atom j and the table records vdec j (F13); the rule is at i = vdec j.
  - **How it will go:** the pre gives lrat{p; n; c} of s with J i c. In each tied world gw, s0 holds p (through the unions), so
    lockop steps to `e_ret{lockv ℓ}` with ℓ = lfresh{fst k}, table ((ℓ,p) :: base, (ℓ,0) :: held, (ℓ, vdec j) :: index).
    ℓ is fresh (a new lemma: lfresh{b} is not a key of b), so every old entry of gw keeps its columns. Successor: thread st0, pool
    s ⊕ si (as release), knowledge **g1 = (ℓ, p, n, i) :: gw** (ksub gw g1). invs: ℓ free with region p, length n, contents c, J i c;
    other free locks as in si; distinct bases (a free lock of k at p would put p in si too — release's free_not_p); clauses 3–4 as
    release. ktie{g1; k′; s ⊕ si}: the new entry by construction (held 0, free, p ↦ n read from s); old entries as before, ℓ ≠ their
    ids; the length clause between the new entry and an old one with id ℓ cannot arise (old ids are table keys, ℓ is not).
  - **Red control (to run):** the freshness premise's mutant — with lfresh replaced by a key of the table the old entries' columns
    are overwritten and ktie must open.
- **F17 status, RELEASE on the third amendment (2026-11-09 07:58 PST, by `date`; file hash before 44b3fd2092f820e6):** `triple4K_release` is **PROVED** as
  declared at fae411137: virl4_trik 138/138 FRESH, census GROUNDED 138, 0 prims, every other virl4 module unchanged, at 790851a5a.
  - **The rule, as stated:** `triple4K{J; relpre{J; l; p; n; i}; e_eff{ty; release_op; args_cons{lockv{l}; args_cons{capv{p}; args_nil}};
    x. e_ret{x}}; lambda{v. islock{l; p; n; i}}}`, relpre as quoted at fae411137; the released table `krel{k; l} = (fst k,
    (lset{fst (snd k); l; 0}, snd (snd k)))`.
  - **How it went, as declared:** relpre_e (the pre at s: the entry, lrat of s, J i c); held_one (held 0 contradicts the region
    table's disjointness, p in s and in si); the step to e_ret{a_unit}; successor thread st0, pool s1 = the st_union3 witness s ⊕ si,
    knowledge gw; invs_rel (I2), ktie_rel, st_union3_rel, and the post islock_st0 at st0.
  - **LIMIT:** no red control run yet on release (the held-clause and no-lrat mutants come next).
- **F17 red controls for release (2026-11-09 07:59 PST, by `date`; file hash before 02a9283cb69750ff; tools ced9c36):** two mutants, each applied to the theory at
  790851a5a, rebuilt, and driven. **MUTANT-rel-held** (ktie's held clause dropped, and ktie_e's conclusion with it): `held_one` —
  release's only source of held = 1 — opens exactly one goal, `lget{fst{snd{k}}; l} = inl{1}`, with no hypothesis on the held column
  (a held cell of 2 is then consistent, and lockop faults). **MUTANT-rel-nolrat** (relpre with `star{lrat; pure{J i c}}` replaced by
  `pure{J i c}`): `relpre_e` opens exactly one goal, `holds{lrat{p; n; c}; s}`, with s the union of two empty stores. Both restored
  byte-equal (cmp) and green (held_one, relpre_e, triple4K_release close). LIMIT: driven at the two lemmas, not by a full replay of
  triple4K_release under each.
- **F17 status, NEWLOCK (2026-11-09 08:54 PST, by `date`; file hash before 6d711b7d20888a15):** `triple4K_newlock` is **PROVED** as declared at 54bdb0c38:
  virl4_trik 166/166 FRESH, census GROUNDED 166, 0 prims, every other virl4 module unchanged, at 1ee761631.
  - **The rule, as stated:** premises J ∈ InvT, p, i ∈ int, n ∈ nat, j ∈ BTerm{0}, `aeval4{j} ~ inl{j}`, `vdec{j} = i`;
    `triple4K{J; nlpre{J; p; n; i}; e_eff{ty; newlock_op; args_cons{capv{p}; args_cons{j; args_nil}}; x. e_ret{x}}; nlpost{p; n; i}}`.
  - **The forms (exact):** `nlpre{J; p; n; i} = liftK{aex{list{int}; c. star{lrat{p; n; c}; pure{J i c}}}}`;
    `nlpost{p; n; i} = λv. λg. λs. ∃l: int. (v = lockv{l} in BTerm{0}) ∧ mem{(l, (p, (n, i))); g; KEnt} ∧ emp s` (islock's body,
    written out under the ∃); the new table `knew{k; p; j} = ((lfresh{fst k}, p) :: fst k, ((lfresh{fst k}, 0) :: fst (snd k),
    (lfresh{fst k}, vdec{j}) :: snd (snd k)))` = lockop_newlock's.
  - **As declared:** freshness (lfresh_gt_aux, lfresh_fresh: lfresh{b} is not a key of b), the step (s0 has p: s0_has), successor
    thread st0, pool the st_union3 witness s ⊕ si, **knowledge (lfresh{fst k}, (p, (n, i))) :: gw** (ksub_cons); invs_new (I3),
    ktie_new (K2), st_union3_rel, post_new.
  - **LIMIT:** no red control run yet on newlock.
- **F17 red control for newlock (2026-11-09 08:56 PST, by `date`; file hash before a46863e00a7347c8; tools 4eff186):** **MUTANT-new-fresh** — the new table's id
  `lfresh{fst k}` replaced by the fixed key 0 (in knew, its three projections and ktie_new's new entry), rebuilt, and ktie_new's
  old-entry case driven: it opens exactly one obligation, `beq_int{0; l} = bfalse` (the new id is not an old entry's id), with only
  `lget{fst k; l} = inl p1` in context, which a table holding key 0 falsifies. Restored byte-equal (cmp); ktie_new, invs_new and
  triple4K_newlock close again. LIMIT: driven at ktie_new's first clause; the declared form ("the freshness premise's mutant") is met
  as a mutant of the id, since lfresh is a definition, not a premise; the length clause's two freshness uses were not driven.
- **F17 status, adeq4K FROM NO KNOWLEDGE (2026-11-09 10:01 PST, by `date`; file hash before 5d479d6937a6d505):** `adeq4K` is **PROVED** as F17 condition 4
  declares it (F14's adeq4 for triple4K at g = nil): virl4_trik 172/172 FRESH, census GROUNDED 172, 0 prims, at f54e75efc.
  - **The statement:** from `triple4K{J; P; e; Q}`, `holdsK{P; nil; s}`, `invs{J; k; si}`, `st_union3{s0; s; si; sf}` and
    `store_ok{s0}`: every c with `reach4{(e, (s0, k)); c}` is not a fault4, and if terminal there are s1, si1, g1 with invs at c's
    table, `st_union3{c's store; s1; si1; sf}` and `holdsK{Q w; g1; s1}` at its value w. No ktie premise: ktie{nil; k; si} is
    proved (ktie_nil).
  - **How:** adeq4K_aux, by induction on the step count, carries for every index m some split (s1, si1, g1) with invs, ktie and
    safe4K{m}; a step takes safe4K{m+1} in the world gw := g1 (ksub_refl) and keeps the successor's split, dropping ksub. It is
    virl4_tri's adeq4_aux with the knowledge added.
  - **LIMIT:** no red control on adeq4K (its premises are the rule's; a mutant would be of safe4K itself).
- **Q8 (F8) on triple4K, its route DECLARED BEFORE ANY OF IT IS BUILT (2026-11-09 10:02 PST, by `date`; file hash before 6c150afa586c09a8):**
  - **The statement:** `triple4K{J; liftK{emp}; l4t1; λv. liftK{False}}` **for every J with J 0 [0]** (l4t1's `newlock(c, 0)` puts the
    one-cell region [0] into the pool, and invs then needs J 0 [0]; for a J without it the program is still deadlocked but the triple
    is not the one Q8 asks for). The closed instance by adeq4K: no reachable configuration of l4t1 faults or terminates.
  - **The route (three new rules, each general):** (i) **triple4K_effbind** — from {P} e_eff{ty; o; args; x. e_ret{x}} {R}K and, for
    every closed v, {R v} e[v] {Q}K, conclude {P} e_eff{ty; o; args; x. e[x]} {Q}K (the lock rules are stated at `x. e_ret{x}`;
    every program, l4t1 and N1/N4 included, continues after its op, so this rule is owed anyway); (ii) **triple4K_alloc** — alloc
    on triple4K, semantic, from L2's step_alloc, fresh_h/fresh_r and the union algebra (ljoin_app, ljoin_cons2), the region going to
    the thread's store; (iii) **triple4K_acquire_own** — {islock(ℓ,p,n,i) ∗ lrat-region at p} acquire(lockv ℓ) {_. False}K: the
    thread owns ℓ's region, so held = 1 by held_one, so the step BLOCKS (no successor, not a fault, not terminal) at every index.
    Then Q8 = alloc ; newlock (pre: lrat{p; 1; [0]} ∗ J 0 [0]) ; acquire ; acquire_own, joined by effbind (and frame for islock).
  - **Withdrawn, in the same breath as my 10:01:14 post:** that post recommended an "L2-op lift rule" (an L2 triple ⇒ triple4K). It does
    not work as stated: a semantic L2 triple fixes the thread split only at terminals, while safe4K needs a split at every step.
  - **Red controls (to run):** acquire_own with the lrat conjunct dropped must open at held = inl 1; Q8 with J 0 [0] dropped must open
    at newlock's J premise.
- **Q8 route, AMENDED before Q8 is built (2026-11-09 10:46 PST, by `date`; file hash before 3195ec2ade960cbe):** what building the three rules showed.
  - **effbind carries a VALUE side premise, per op.** The ret's terminal clause reads its post at `w` where `aeval4 r = inl w`, so the
    rule needs `aeval4 r = inl r` for the op's result r. Stated over the op's own arguments: for every vs with `argev4 al = inl vs` and
    every rs with `effstep4 o vs sk = inl rs`, `aeval4 (fst rs) = inl (fst rs)`. Discharged for Q8's lock ops by `effval_newlock`
    (lockv) and `effval_acquire` (capv); alloc's (capv) is owed with alloc.
  - **acquire_own is stated twice:** at release's pre (`relpre`), and at acquire's post (`acqpost J l p n i w`, by `acqpost_e`:
    the value equation's piece is empty, so the region is the store's). Q8 uses the second; both are for EVERY post Q.
  - **Two structural rules, owed by every program whose ops return values into later args (Q8, N1, N4):** `triple4K_pre`
    (precondition strengthening) and `triple4K_vsub` (from `P ⇒ ∃l. v = t[l] ∗ P2 l` and every `{P2 l} e[t l] {Q}`, conclude
    `{P} e[v] {Q}`): newlock's post names its value as `∃l. v = lockv l`, and acquire's rule is stated at `lockv{l}`.
  - **alloc, still semantic, in BIND form at an empty frame:** `{emp} alloc(a); x. e[x] {Q}` from every q's `{lrat q n c} e[capv q] {Q}`
    (a a numeral with vdec a = n > 0, and c the content rcont reads from zeros{q; n}). Q8's alloc is first, so its frame is emp; a
    general frame is not owed by Q8 and is not built here.
  - Proved so far (probe, in one session, then status_all 184/184 before the last nine): effbind and its lemmas, acquire_own (both),
    acqpost_e, pre, vsub, effval_newlock, effval_acquire. A fresh t13 replay (t12 + these 21) is running.
- **Q8 status (2026-11-09 13:40 PST, by `date`; file hash before 5d50d03c26bd25d2): PROVED on triple4K, on the declared route as amended at 10:46.**
  - **The theorem:** `q8_deadlock` — for every J ∈ InvT with `J 0 [0]`, `triple4K{J; liftK{emp}; l4t1; λv. liftK{λs. False}}`, l4t1 as
    `virl4_step` defines it (alloc(1); newlock(c, 0); acquire(l); acquire(l); ret 0). By adeq4K at g = nil this is F8's
    `{emp} e {_. False}₄`. Its pieces: q8_s3 (the second acquire from acquire's post, acquire_own_ap), q8_s2 (effbind over the first
    acquire), q8_s1 (vsub out of newlock's ∃l. v = lockv l), q8_s0 (effbind over newlock under triple4K_pre, its pre from
    `q8_pre0`: lrat{p; 1; [0]} with J 0 [0] gives nlpre, the pure part on st0), then alloc (its content premise by `q8w_rc1`:
    rcont{zeros{q; 1}; q; 1} = inl [0]). alloc's value premise needed no rule: alloc is the first op and its form takes the bind.
  - **Closed-term membership** of the programs is 21 lemmas `q8w_*`, each by unfolding to mk_term, `normalizeBTermC` and autoT; the
    vector binds the normalizer leaves over closed subterms close by three helpers on `reduce_bindn_up` and the library's grounded
    `bind_trivial_wf`. No statement in q8-stmts-owed.ml changed.
  - **The count:** vir a0468dc9f, virl4_trik 229/229 FRESH (t15 = t14 + 28, 583/583 steps), census GROUNDED 229, 0 prims; the other 14
    virl4 modules read as at t14.
  - **Red controls, both FIRE:** (M2) Q8 without `J 0 [0]` opens at exactly `J 0 [0]`. (M1) acquire_own with relpre_e's lrat conjunct
    replaced by a vacuous holds opens at exactly `holds{lrat{p; n; c}; s}`, the premise of lrat_base that supplies held_one's
    `lget{st_r s; p} = inl n`, so ONE STEP BEFORE held = inl 1, not at it as the declaration said. **A mutant of relpre's DEFINITION
    stays green and is not a control:** acquire_own cites relpre_e by its statement, and a session re-proves nothing it cites.
- **N1-S / N4-S route, DECLARED BEFORE ANY OF IT IS BUILT (2026-11-09 13:42 PST, by `date`; file hash before 997be21b76b606e3).** Rows from `inputs/L4-programs.md`
  §3 at the erratum's terms (F11): N1-S `{emp} N1 {v. v ∈ ℤ}`; N4-S each side's triple keeps ℓb's invariant and its own region's L3
  postcondition. Both are scored through `adeq4K` at g = nil.
  - **A CHANGE TO THE 06:43 AND 07:12 ENTRIES, declared here: lrat gets a BRIDGE.** Those entries keep lrat to the lock rules, and N1-V /
    N4-V still use no triple logic (unchanged). The S rows cannot do without one: acquire hands the thread `lrat{p; n; c}` and release
    takes it back, while load and store are L2's, over `pto ∗ rpiece`. Two arms. **(A)** load/store rules on triple4K over lrat, AND
    the same over lifted L2 assertions for N4's own regions w₁, w₂ (two families). **(B, taken)** ONE assertion lemma, `lrat_bridge`:
    `holds{lrat{p; n; c}; s}` ⇔ `length c = n` and `holds{star{ptos{p; c}; rpiece{p; n}}; s}` (ptos = the cells p+k holding c_k,
    by induction on c), an L2-level fact with no K in it. Then ONE family of triple4K op rules, in L2's BIND form over lifted L2
    assertions (liftK of L2's pre, frame R carried as L2's rules carry it), serves N1's cell, N4's bucket and N4's w regions alike.
    (B) is the smaller build and keeps every load/store premise in L2's words.
  - **The new rules (B), each general, each proved semantically on safe4K as triple4K_alloc was:** `triple4K_load`, `triple4K_store`,
    `triple4K_free` (N4's continuation) in L2's form; `triple4K_if` (both branches, the condition a value); `triple4K_ret`
    ({Q v} ret v {Q}, v a value); `effval_release` (release returns unit_val, for effbind); `islock_dup` (islock ⊢ islock ∗ islock,
    F5's duplicability, for par's split); alloc gains its frame only if N4 needs one (N1's alloc is first).
  - **N1-S, how it will go:** J i c := ∃v:int. c = [v] (inv(v) := v ∈ ℤ, F13's index 0). alloc → lrat{q; 1; [0]} → bridge → store(c, 0, 0)
    → bridge back → newlock (pre with J 0 [0], as q8_pre0) → vsub l → par with Q1 = Q2 = λ_. islock(l, q, 1, 0) from islock_dup, each
    side `{islock} INC l {_. islock}` (acquire → acqpost → bridge → load → store y+1 → bridge → release, its pre J 0 [y+1]) → acquire →
    load x → release c2 (the erratum's order) → ret x, post `λv. liftK{pure{∃n:int. v = venc n}}` (the arm's reading of v ∈ ℤ, stated in
    the status entry). The post is pure on the empty store; islock is dropped by triple4K_pre's dual (a post weakening, `triple4K_post`,
    owed and named here).
  - **N4-S, how it will go:** per side, `{lift(L3 layout pre on w) ∗ islock(ℓb, pb, 4, 0)} F₄[w] {v. lift(L3 post on w) ∗ islock}`, J 0 c :=
    every c_k ≥ 0. The bucket section runs under acquire → bridge → load/store at `sender` → bridge → release with J re-shown (the
    single critical section of F7 is what makes `lt(0, t)` give t−1 ≥ 0). The w-region steps re-prove L3's F proof on triple4K with
    the new rules; L3's own proof object is NOT reused (it is on L2's triple), and that cost is the row's.
  - **Red controls (declared now):** N1-S with inv(v) := v ≥ 1 opens at newlock's J 0 [0]; N4-S with F7's TWO brackets opens at the
    second release's J (the bucket can be −1). lrat_bridge's own control: drop `length c = n` and the ⇐ direction opens.
  - **Order:** lrat_bridge, then the op rules, then N1-S, then N4-S. Anything this route did not foresee is declared before it is taken.
- **N1-S / N4-S route, CORRECTED before anything is built (2026-11-09 13:43 PST, by `date`; file hash before e345f8ba5b904ac6).** The entry above chose arm (B)
  on a premise that reading L3 refutes. L3's F proof does NOT state its region as `pto ∗ rpiece`: it uses `l3_rat{p; f}` (virl3_tri),
  an EXACT-FOOTPRINT RegionAt(p, 87, f) with a contents function, the same shape as lrat{p; n; c} with contents as a list. So a bridge
  to cells ∗ rpiece reaches the shape neither N1 nor L3 uses, and "L2's words" buys nothing: the op rules are new semantic proofs on
  safe4K in either arm. **Taken instead, (B′):** ONE family of triple4K op rules over lrat directly (load reads c_i, store sets c_i,
  0 ≤ i < n, in bind form with a frame R), which serves N1's cell, N4's bucket and N4's own regions. For N4's regions, add one pure
  assertion lemma `lrat_l3rat`: `holds{lrat{p; 87; c}; s}` ⇔ `holds{l3_rat{p; f}; s}` with c the list of f 0 … f 86, so that L3's pre and
  post are stated in L3's words at the row. lrat_bridge to cells ∗ rpiece is WITHDRAWN, not built. The rest of the entry above
  (the other rules, N1-S's steps with "bridge" read as "nothing: the rules are over lrat", N4-S's steps, the red controls, the
  order) stands, with lrat_bridge's control replaced by lrat_l3rat's: drop its length conjunct and ⇐ opens. ⚠️ The inputs and F7 say
  w is 83 cells, while l3_rat is at 87; lrat_l3rat is stated at l3_rat's 87, and the 83 is re-read at N4-S's status.
- **N4's own region, settled before the first op rule (2026-11-09 13:45 PST, by `date`; file hash before b65d388326bebb84; vir's reading 13:44, @99,600,887).** The 83 /
  87 I flagged is not an inconsistency: L3's world is 87 cells (K = 83, NS = 4), and N4 moves the bucket cells K … K+NS−1 into b, so
  each w is 83 cells (0 … 82). **`lrat_l3rat` is WITHDRAWN** (at 87 it is L3's whole world, buckets included, a shape no w has). N4-S's
  own-region assertion is `lrat{w; 83; c}` itself, and L3's predicates are read on f = (i ↦ c_i): `l3_layf` reads indices 0, 3 … 66 and
  the rd32s at 4 and 8 (bytes 7 … 14), all below 83, so it is a predicate on w's cells as written. L3's post `l3_fpost` also writes the
  bucket cell K + sender, which in N4 is b's cell `sender`. So N4-S's post is stated in TWO PARTS: w's cells 0 … 82 as l3_fpost leaves
  them, and b's contents inside ℓb's invariant (every c_k ≥ 0), which is what the row asks ("keeps ℓb's invariant"). The exact term,
  and a check that l3_fpost restricted to 0 … 82 is a function of w's cells alone, are owed at N4-S's status entry. No op rule is affected.
- **STORE over lrat, and an AMENDMENT taken before it was declared (2026-11-09 16:15 PST, by `date`; file hash before c67bb5041b293ab7).** `triple4K_store`
  is the store half of (B′): {lrat{p; n; c}} store(capv p, a, b); x. e[x] {Q} from {lrat{p; n; lupd{c; i; v}}} e[capv p] {Q}, with a, b
  atoms (aeval4 ~ inl, value numerals of value i and v), i < n; the cap is returned (L2's effop). Its pieces: `step4_store`,
  `fault4_store` (the step at the whole store s0), `st_union3_store` (s0′ = s′ ⊎ si ⊎ sf, from L2's `ljoin_lset`), `lget_lset_ne`,
  `rcont_upd_aux` (a store into cell q+j reads as the update of the region's list), `lrat_upd`.
  ⚠️ **AMENDMENT, taken in probe BEFORE this entry (a departure from the order above, recorded as such):** the contents after a store are
  **`lupd{c; i; v}`, a TOTAL list update defined in virl4_trik** (`lupd{nil; j; v} = nil`, `lupd{u :: t; j; v} = (if j = 0 then v else u) ::
  lupd{t; j − 1; v}`; identity outside [0, length c)), **not Itt_list2's `replace_nth`**. Why: `replace_nth{c; j; v} ∈ list` needs
  j ∈ Index{c}, and the induction for `rcont_upd_aux` substitutes a generic list for c, where that obligation cannot be met; the
  workaround tried first (an existential with `replace_nth{c; j; v} ~ c2`) is ill-formed here, because a squiggle is a Type only when it
  holds (Itt_squiggle's `squiggleType`), so an ∃-witness's Type goal is unprovable. lupd needs no index obligation, and on the
  rows' closed contents it computes (`lupd{0 :: nil; 0; 0}` reduces to `0 :: nil`). Its lemmas: `lupd_nil`, `lupd_cons` (rewrites),
  `lupd_wf` (with `lupd_wf_aux`), `lupd_neg`, `lupd_app_lt`, `lupd_snoc_len`. The stated rule reads the same as the route asked
  ("store sets c_i"); only the name of the list function differs. Nothing built earlier is affected.
  - **Red controls (declared now, run after the fresh replay):** M1, the post at the OLD contents (`lrat{p; n; c}` in the continuation)
    opens where the post is re-packed (lrat_upd's conclusion cannot be c); M2, `i < n` replaced by the vacuous `i < i + 1` (numbering kept)
    opens where the bound is used (fault4_store / step4_store / lrat_upd / nthc_wf).
- **LOAD / STORE ATOMS GENERALIZED to evaluated values (2026-11-09 18:55 PST, by `date`; file hash before c8bd389b72ab8976; posted to vir before the change).** As
  built, `triple4K_load` / `triple4K_store` (and `step4_*`, `fault4_*`) took the index and value as atoms evaluating to themselves
  (`aeval4 a ~ inl a`). N1's INC stores `y + 1`, an `a_prim{add_op; …}` whose value is a different term, so the rule could not apply.
  The premises now read `aeval4 a ~ inl av`, `is_num av ~ btrue`, `vdec av ~ i` (and `bv`, `v` for the stored value), with av, bv rule
  arguments. The old forms are the case av = a. Proof scripts unchanged except the call sites' new arguments; nothing else uses them.
- **N1-S, the pieces the 13:42 route did not name, DECLARED BEFORE ANY IS BUILT (2026-11-09 19:53 PST, by `date`; file hash before 422186534dface39).**
  Reading N1 against the rules as built (head 130) finds four gaps; each is closed by a new general lemma, none by a change to a built one.
  - **(1) A FRAME ACROSS LOAD AND STORE.** Inside INC the thread holds `islock` while it loads and stores, and release needs it back, but
    `triple4K_load` / `triple4K_store` take the pre `liftK{lrat}` exactly, and `triple4K_frame` frames a WHOLE term (the release inside
    would lose islock). Taken: two DERIVED rules, no new semantic proof: `triple4K_load_fr` / `triple4K_store_fr`, the same statements with
    pre and continuation pre `starK{liftK{lrat{p; n; c}}; R}` (R any AssnK), plus a premise `length{c} = n` (the loaded value must be an int
    outside any store, for ret's value premise). Proof of each: `triple4K_effbind` at R′ = λv. starK{(λw. liftK{lratv{w; t; p; n; c′}}) v; R}
    (t the op's result, c′ the contents after it), its op premise by `triple4K_frame` over the existing rule at continuation `x. e_ret{x}`
    (closed by `triple4K_pre` + `triple4K_ret`), its continuation by `triple4K_vsub` (v = t). New: `lratv{v; t; p; n; c}` := λs. (v = t in
    BTerm{0}) ∧ lrat{p; n; c} s, and the effbind value premises `effval_load` (load returns venc of an int) and `effval_store` (capv).
  - **(2) aeval4 OF AN ENCODED INT.** L4 has `aeval4` rewrites for atoms but none for `venc{y}` with y symbolic (L2's `aeval2_venc` is one
    level down). New: `aeval4_vencn` (n ∈ nat) and `aeval4_venc` (i ∈ int), proved as L2's twins with lockv_op unfolded.
  - **(3) INC's y + 1.** New: `aeval4_add1`: y ∈ int ⊢ aeval4{a_prim{add_op; [venc y; num_b1 num_z]}} ~ inl{venc{y +@ 1}}, so store_fr takes
    bv = venc{y + 1}, v = y + 1 (is_num / vdec of venc are L1's reduce rules).
  - **(4) N1's own invariant and post, stated now:** `n1J` := λi. λc. ∃v:int. c = v :: nil in list{int} (F13's index 0; the row's inv(v) := v ∈ ℤ
    read as "the one cell holds an int"), `n1J_wf` (∈ InvT); `n1Q` := λv. liftK{pure{∃n:int. v = venc{n} in BTerm{0}}} (v ∈ ℤ, as 13:42 said).
    Assertion lemmas, each a store-algebra fact with no step in it: `n1_acq` (acqpost{n1J; l; q; 1; 0} w ⊢ ∃y:int. w = capv q ∧
    starK{liftK{lrat{q; 1; y :: nil}}; islock}), `n1_rel` (that starK with any c and n1J 0 c ⊢ relpre), `n1_undup` (islock ∗ islock ⊢ islock,
    for the par continuation), `n1_post` (islock ⊢ n1Q (venc y)), and closed-term wf lemmas for N1's subterms as Q8's q8w_*.
  - **The proof, outermost first:** `n1_s` = triple4K{n1J; liftK{emp}; l4_N1; n1Q} from alloc (c = [0]) → store (the first store holds NO
    lock yet, so it is plain `triple4K_store` (lupd{[0]; 0; 0} = [0]) → newlock (pre by q8_pre0's shape at n1J 0 [0]) → vsub (lockv l) → pre
    (islock_dup) → `triple4K_par` with `n1_inc` on both sides (Q1 = Q2 = λ_. islock) → pre (`n1_undup`) → acquire (effbind) → vsub (`n1_acq`) →
    load_fr (R = islock) → release (effbind; pre `n1_rel`) → pre (`n1_post`) → `triple4K_ret`. `n1_inc` = {islock} INC {λ_. islock} by acquire →
    `n1_acq` → load_fr → store_fr → release with `n1_rel`. triple4K_post is not needed after all (the ret's pre is weakened instead).
  - **Red control (as 13:42):** `n1_s` with n1J replaced by c = [v] ∧ v ≥ 1 opens at newlock's J 0 [0]. load_fr's own: drop `length{c} = n` and
    the ret value premise opens.
- **N1-S, two more before n1_s is stated (2026-11-09 20:06 PST, by `date`; file hash before 6833a00a9176112d).** (a) `l4_N1` and virl4_prog's
  closed-term wf rules (`l4_acons0_wf`, …) live in virl4_prog, which is NOT in virl4_trik's extends chain (trik → rules → tri → tot → step).
  Extending it would change autoT / reduceC for all 261 proved rules (trap 264), so it is not done. Instead virl4_trik defines
  `n1prog` whose unfold is l4_N1's right-hand side COPIED BYTE FOR BYTE, and a script check (tools l4/trik/n1prog-check.py) compares the two
  definitions' right-hand sides as text and fails on any difference; its output is quoted in the status entry. `acons4_wf` / `anil4_wf`
  (built at 19:5x) are virl4_prog's two arg-list wf rules restated here for the same reason. (b) `nlpre_intro`: q8_pre0 generalized to any
  contents c and length n (holdsK{liftK{lrat{p; n; c}}} and J i c ⊢ holdsK{nlpre{J; p; n; i}}), for n1_rel; and `st_union_emp2` (a union of two
  empty stores is empty), for n1_undup. `acqpost_v` (acqpost w ⊢ w = capv p), for n1_acq: acqpost_e gives the region but not the value.
  (c, 20:1x, before any proof of it) `ty_lock` is virl4_typing's, also outside the chain; n1prog writes a local `ty_lock4` whose definition is the
  same text, `mk_term{lock_op; nil}`. n1prog-check.py checks both definitions read that text and that n1prog is l4_N1 with `ty_lock;` read as
  `ty_lock4;` (the one occurrence), and nothing else differs.
- **N1-S STATUS — PROVED (2026-11-09 21:2x PST, by `date`; file hash before dc27315a18b69561).** The row: `n1_s` :=
  `triple4K{n1J; liftK{emp}; n1prog; n1Q}`, at vir 9950b82c9 (local, push disabled). Reading of the row's words: inv(v) := v ∈ ℤ is
  `n1J 0 c` := ∃v:int. c = [v] (F13's index 0); the post v ∈ ℤ is `n1Q v` := liftK{pure{∃n:int. v = venc n}} (pure, on the empty store:
  every lock region is back in the pool at the end). `n1prog` is l4_N1: n1prog-check.py prints "N1PROG-CHECK EQUAL" (l4_N1 with its one `ty_lock`
  read as `ty_lock4`, both defined as mk_term{lock_op; nil}). To be scored through adeq4K at g = nil as declared, with adeq4K's P = liftK{emp}; NO closed adequacy instance of n1_s is proved here (as for Q8).
  - **Count:** virl4_trik **299/299 FRESH** (t22 = t21 + 38, 793/793 steps), **census GROUNDED 299, 0 prims**; the other 14 virl4 modules
    read as at t21. The 38: aeval4_vencn · aeval4_venc · aeval4_add1 · acons4_wf · anil4_wf · n1w_btn_aux · n1w_btn · n1w_btnb · n1w_dn ·
    effval_load · effval_store · lratv_wf · lratv_intro · lratv_star_e · triple4K_load_fr · triple4K_store_fr · n1J_wf · n1Q_wf · n1J_at ·
    st_union_emp2 · acqpost_v · nlpre_intro · n1_acq · n1_rel · n1_undup · n1_post · n1_i3 · n1_i2 · n1_i1 · n1_inc · n1_m3 · n1_m2 ·
    n1_m1 · n1_mt · n1_par · n1_nl · n1_st · n1_s. Of these, n1w_* (bind{n; l. t} ∈ BTerm{n} by induction on n, for the program
    memberships at binder depth ≥ 2) were not named in the 19:53 entry; they are wf helpers of the kind it named ("closed-term wf lemmas").
  - **Departures from the declared route, each stated:** triple4K_post is not used (19:53 said so). The N1 red control was run
    LOCALIZED (below), not on n1_s as worded at 13:42: n1_s cites n1_nl, n1_par, … at n1J, so a mutant n1_s would fail at its first
    citation, not at J 0 [0]; the localized form isolates the one step the control is about and carries a green twin.
  - **Red controls (tools l4/trik/MUTANT-n1.txt), both FIRE:** N1: n1_nl over n1Jm := c = [v] ∧ 1 ≤ v, its continuation taken as a premise —
    green twin at n1J CLOSES, mutant OPENS at exactly `n1Jm 0 [0]`, newlock's J 0 [0]. load_fr: its `length{c} = n` replaced by `n = n`
    (numbering kept) — 14 goals open, each a fact about nth{c; i}, one of them `|c| = n`, the source of ret's value premise.
- **N4-S's exact term and the owed check, DECLARED BEFORE ANY OF IT IS BUILT (2026-11-09 21:23 PST, by `date`; file hash before f9a7e12f275dab02).**
  Discharges the 13:45 entry's two owed items.
  - **The check FAILS, and the post is stated so that it need not hold.** `l3_fpost{f}` restricted to 0 … 82 is NOT a function of
    w's cells alone. It reads f at 0, at 3 … 14 (the rd32s at 0, 4, 8), at the ACL cell 67 + 4·sender + topic (≤ 82 under layout),
    AND at the bucket cell 83 + sender, in its `lt_bool{0; f(83 + sender)}` branch. That branch decides EMIT (cells 1, 2 := 0, 24) against
    EXIT(2) (cell 1 := 2). In N4 that cell is b's cell `sender`, read under ℓb, and its value at the acquire depends on the other
    thread. Its own write (83 + sender := t − 1) is outside 0 … 82. So w's final cells are a function of w's cells AND the bucket value t
    the acquire hands over, and they depend on t only through `0 < t`.
  - **N4-S, per side (`n4_side`), for every p, pb, l : int and f : int → int:**
    `triple4K{n4J; starK{liftK{star{lrat{p; 83; ltab{f; 83}}; pure{l3_layf{f}}}}; islock{l; pb; 4; 0}}; n4F[capv p, lockv l];`
    `  λv. starK{liftK{pure{v = capv p}}; starK{islock{l; pb; 4; 0}; liftK{∃t:int. ⌜0 ≤ t⌝ ∗ lrat{p; 83; ltab{l3_fpost{l3_fset{f; 83 + rd32(f, 4); t}}; 83}}}}}}`
    with `ltab{f; n}` := [f 0; …; f (n−1)] (new), `n4J` := λi. λc. |c| = 4 ∧ ∀k. 0 ≤ k < 4 ⇒ 0 ≤ nth{c; k}, i.e. inv(v₀ … v₃) at index 0 as
    F₄'s text has it. `n4F` is l4_F4 (bind{w. bind{lb. …}}) restated in virl4_trik and checked EQUAL by script, as for n1prog. L3's own
    predicates are used unchanged (`l3_layf`, `l3_fpost`, `l3_fset`, `l3_rd32`); f's values at 83 and above are irrelevant to the
    precondition, and in the post they enter only as t.
  - **The reading, stated:** "gives its own world L3's postcondition" is read as THIS w is L3's post for SOME bucket value t ≥ 0, the one
    the lock handed this thread. A post naming t as b's value at the start would be false (the other thread can decrement first);
    one dropping t would be strictly weaker and lose EMIT vs EXIT(2). "Keeps ℓb's invariant" is islock in pre and post plus n4J
    re-shown at both releases (t − 1 ≥ 0 from `lt(0, t)`, the single critical section of F7).
  - **Not built, as BANK-130 said:** `triple4K_free` (the frees are N4's body after the par, outside the two side triples, L4-E2 (4));
    N4-S's par assembly is not owed by this row's wording and is not claimed.
  - **New pieces, priced before building (~45–60 rules, likely two to three heads):** ltab, ltab_wf, ltab_len, ltab_nth (nth{ltab{f; n}; i}
    = f i), ltab_lupd (lupd{ltab{f; n}; i; v} = ltab{l3_fset{f; i; v}; n}); aeval4 on venc args for add · mul · sub · le · lt · eq · and
    (aeval4_add1 is the pattern); n4J_wf and n4J at the two releases; n4F + its check script; one triple per program point, outside-in, as
    for N1 (about 30 steps: 16 loads on w, 3 lets, 2 ifs on w, acquire, the bucket load, the inner if, store, two releases, the
    out-cell stores, rets); and the post equalities on the four leaves (EXIT(1), EXIT(2) by magic, by ACL, by t = 0, EMIT), each by
    unfolding l3_fpost under the layout facts (sender < 4 so 83 + sender ∉ {1, 2}; ACL index ≤ 82).
  - **Red controls (declared now):** (1) F7's two-bracket F₄ (release after the load, re-acquire before the store) opens at the
    second release's n4J (the bucket can be −1), as 13:42 said; (2) the post with t replaced by `nth{c_b; sender}` at the start, i.e. no
    ∃t, does not close (the triple has no access to b's initial contents). (3) ltab_nth with its bound 0 ≤ i < n dropped opens (nth out of range is not f i). *(Corrected 21:2x before posting: this read "ltab_lupd with its index bound dropped opens at i ≥ n", which is false: lupd and l3_fset both leave the table unchanged outside 0 … n−1, so ltab_lupd holds for every i and that control could not fire.)*
- **N4-S's home, an AMENDMENT declared before building (2026-11-09 21:26 PST, by `date`; file hash before 0cd816e836ab3f7f).** The 21:23 term
  uses `l3_fpost`, `l3_fset` (virl3_tri) and `l3_layf`, `l3_rd32` (virl3_eq), and NEITHER is in virl4_trik's extends chain
  (virl4_trik → virl4_rules → virl4_tri → virl4_tot → virl4_step → virl4_sig → virl2_sig …; trap 485's class). So N4-S goes in a NEW
  module `virl4_n4s` (extends Virl4_trik, extends Virl3_tri), registered after virl4_trik in MetaprlInfo. virl4_trik is NOT edited, so
  its 299/299 FRESH stands as counted. `ltab{f; n}` is built as `ltabk{f; n; 0}`, with ltabk{f; n; k} := [f k; …; f (k+n−1)] by
  ind on n, so that the lupd and nth lemmas go by induction with k shifting. `n4F` is l4_F4 copied byte for byte (l4_F4 has no ty_lock),
  checked by `l4/trik/n4prog-check.py`.
- **The 21:26 home WITHDRAWN at its first build, before any rule was stated in it (2026-11-09 21:27 PST, by `date`; file hash before 448e27480bfd0a21).**
  `virl4_n4s` failed to compile: `undeclared name: lupd{…}`. virl4_trik.mli is ONE line (`extends Virl4_rules`), so nothing defined
  in virl4_trik (lupd, lrat, islock, triple4K, starK, liftK, every lemma) is visible from another module, and exporting them is a
  larger edit than the problem. **Taken instead:** virl4_trik.mli gains `extends Virl3_tri` (its only change), and N4-S is appended to
  virl4_trik.ml after n1_s, as N1-S was. The count is then t23 = t22 + the new rules, with the 299 re-replayed FRESH (the extends
  change touches every rule's context, so it is re-counted, not assumed). The rest of 21:26 (ltabk, n4F byte for byte, the check
  script) stands. The two files were deleted and MetaprlInfo restored; nothing else was touched.
- **n4J restated, an AMENDMENT declared before any rule uses it (2026-11-09 21:28 PST, by `date`; file hash before 0678b3e1a3af4704).** The 21:23 form
  `λi c. |c| = 4 ∧ ∀k. 0 ≤ k < 4 ⇒ 0 ≤ nth{c; k}` is not a type: its `∧` is non-dependent, so `nth{c; k}` must be typed for every c
  (n4J_wf stayed OPEN at `… ∈ int → int List → U₁`). Taken: `n4J` := λi. λc. ∃v₀ v₁ v₂ v₃:int. c = [v₀; v₁; v₂; v₃] ∧ 0 ≤ v₀ ∧ 0 ≤ v₁ ∧
  0 ≤ v₂ ∧ 0 ≤ v₃, which is F₄'s text `inv(v₀ v₁ v₂ v₃) := every vᵢ ≥ 0` verbatim and n1J's shape. Same meaning; nothing else changes.
- **n4J, one more restatement, same meaning (2026-11-09 21:29 PST; file hash before d5723a517f59692a).** `0 ≤ vᵢ ∈ U₁` does not close by autoT (four wf goals open);
  taken: `n4J` := λi. λc. ∃v₀ v₁ v₂ v₃:ℕ. c = [v₀; v₁; v₂; v₃] ∈ int List (ℕ ⊆ ℤ, so "every vᵢ ≥ 0" is the quantifier's type).
- **`extends Virl3_tri` WITHDRAWN on a measurement, before any count was published (2026-11-09 22:20 PST, by `date`; file hash before 274fd9ed8527f2a6).** The t23
  fresh replay (t22 + the 8 ltab/n4J rules) ran `safe4K_frame_aux` (step 56) in **1,751.75 s against 133.90 s at t22, 13×**, the only
  change being the extends (virl3's reduce and auto resources enter every rule of virl4_trik). t22's two slowest steps (448.76 s,
  792.03 s) would scale to hours, under the fleet build lock. The run was killed by its owner at step 57 (rc 143; exec-registry row
  retired); no count from it is claimed. **Taken instead:** no new extends. virl4_trik gets COPIES of the four L3 definitions the
  row uses, renamed `n4_rd32`, `n4_layf`, `n4_fset`, `n4_fpost`, and `l4/trik/n4l3-check.py` checks each RHS equals L3's
  (virl3_eq's l3_rd32, virl3_tri's l3_layf, l3_fset, l3_fpost) byte for byte after the renaming l3_X → n4_X, with a one-byte
  mutant control. N4-S's term is the 21:23 term with those names; its meaning is unchanged. The ltab lemmas re-state ltab_lupd over
  n4_fset.
- **N4-S proof ROUTE (A), declared before any of its rules is stated (2026-11-10 00:31 PST, by `date`; file hash before 32ffe06f9a8b6885).**
  No statement of N4-S, n4_core or n4Post changes. The walk's per-step program-membership premises (load_fr, store_fr, letret, if,
  acquire) are discharged by carrying ONE membership hypothesis down the program instead of re-proving the remaining body at each step
  (measured: `_PW4` > 10 min on step 1, killed). New rules in virl4_trik after triple4K_letret, each a derived (interactive) rule:
  (1) `n4F_wf`: n4F ∈ BTerm and `n4F_dp`: bdepth{n4F} = 2, by the template proof of virl4_prog's f4_tmpl_wf/f4_tmpl_dp (n4F is l4_F4
  byte for byte); (2) `n4P_wf`: p, l ∈ int ⇒ subst{subst{n4F; capv{p}}; lockv{l}} ∈ BTerm{0}, by subst_wf_eq twice; (3) inversion rules,
  hypothesis-indexed ('H), each from `u: X ∈ BTerm{0}`: `eff_k0` (X = e_eff{ty; o; al; x. e[x]}, t ∈ BTerm{0} ⇒ e[t] ∈ BTerm{0}),
  `eff_r0` (⇒ e_eff{ty; o; al; x. e_ret{x}} ∈ BTerm{0}), `let_k0` (X = e_let{ty; e1; x. e2[x]} ⇒ e2[t] ∈ BTerm{0}), `let_z0`
  (⇒ e_let{ty; z; x. e2[x]} ∈ BTerm{0} for z ∈ BTerm{0}), `if_10` / `if_20` (X = e_if{a; e1; e2} ⇒ e1, e2 ∈ BTerm{0}), each by
  unfold to mk_term + mk_bterm_wf_forward2 + compatible_shapes, then subst_wf_eq on the bind child (substl/subst reduce to e[t]).
  PRICE: 9 rules, one head to state, probe and replay (t25 = t24 + 9); the template proof is one whole-term normalization (paid once,
  not per step). WRONG IF: a rule needs an `extends` (trap 497) or a lemma outside trik's chain (trap 485) — then copy it, checked, and
  say so here; or a walk step's wf premise still costs more than O(1) in the body once the hypothesis is carried (then route (A) has not
  removed the wall and this entry says so).
- **Route (A) AMENDED, 9 rules → 18, declared before the replay that counts them (2026-11-10 00:51 PST, by `date`; file hash before 2cb58d187b9424fe).** Still no statement
  change to N4-S, n4_core or n4Post. Added, each for a measured reason: (a) `n4_hd_nth`, `n4_nth_tl`, `n4_bind_nth`: virl4_prog's
  l4_hd_nth / l4_nth_tl / l4_bind_nth restated in trik (the template proof needs them; virl4_prog is outside trik's chain, trap 485),
  proved by the same tactics; the template proof also drops unfold_ty_lock (undefined in trik; n4F has no ty_lock). (b) FORWARD forms
  `eff_kf`, `let_kf` ('H 't) and `if_1f`, `if_2f` ('H): the next program's membership enters the context as a hypothesis, because
  the goal forms cannot state "e[t] ∈ BTerm{0}" for a t chosen at the step. (c) `ltab_nth_wf` (i < n ⇒ nth{ltab{f; n}; i} ∈ int) and
  `n4Post_wf` (n4Post{f; p; l; pb} ∈ BTerm{0} → AssnK): wf goals that recur at every step; n4Post's `define` moves from
  l4/trik/n4core-stmt.ml into virl4_trik with them (the definition unchanged byte for byte). **The wall's measurement after route (A):**
  n4_core's first load step (triple4K_load_fr, 13 wf premises) closes every premise but the continuation triple in ~1 s on the probe,
  against > 10 min for one step by `_PW4` (head 131). Count to come: t25 = t24 + 18 = 332, fresh replay.
- **n4_core's walk: helper rules for the if step and the leaves, declared before any replay counts them (2026-11-10 02:13 PST, by `date`; file hash before 000e853ab02e569a).**
  No statement change to N4-S, n4_core or n4Post. In virl4_trik before n4_core: `aeval4_le24` (le(24, venc y) evaluates to
  vbool{lt_bool{24; y + 1}}, interp's le), `if_a0` (the test atom's membership from the carried e_if hypothesis), `n4_istrue_vb`
  (virl3_eq's l3_istrue_vb restated, same proof), `vb_disj` (triple4K_if's case premise for a vbool), and the leaves (OWED 6):
  `n4_rd4_nn` (layout ⇒ 0 ≤ rd32(f, 4), so the bucket cell K = 83 + rd32(f, 4) is outside 0..82), `n4_leafF` (the n < 24 leaf:
  lupd{ltab{f; 83}; 1; 1} = ltab{n4_fpost{n4_fset{f; K; t}}; 83} for every t), `n4post_intro` 't (lrat{p; 83; c} ∗ islock ⊢ n4Post
  capv{p} when c is that table for some t ≥ 0) and `n4_ret` 't (the leaves' common ret). All CLOSED on the probe; n4_core's false
  branch (n < 24: one store, ret) closes end to end with them. Count at the next replay.
- **n4_core's proof split into STAGE lemmas, declared before any is stated (2026-11-10 02:44 PST, by `date`; file hash before 32cd60cfd5330d0f).** No statement change to
  N4-S, n4_core or n4Post. MEASURED: the walk's proof text grows with the program (each step re-states its closers), and the shell's cost
  is superlinear in it: one block (4 loads + letret) ≈ 0.55 MB ran in 7 s; three blocks ≈ 1.6 MB in 300 s (the shell has no `let`, so the
  closers cannot be named once). Taken: derived rules `n4_sA`, `n4_sB`, `n4_sC` …, each the triple of the REMAINING program at a block
  boundary, with the bound values as FIRST-ORDER parameters (venc{'x} for magic, sender, topic) and premises the carried membership of that
  remaining program and the facts the rest needs ('x = rd32(f, o) in int, the layout, the branch fact). n4_core closes by its first block
  and the first stage; each stage by one block and the next. The remaining-program texts are generated from n4F by
  `l4/trik/gen_n4stages.py` and checked by re-substitution against n4F (mutant control). Also added since 02:12, each closed on the probe:
  the 11 atom wf intros restated from virl4_prog (n4_*op0_wf, n4_prim0_wf, n4_num*0_wf), `aeval4_w32` / `w32_ev` (the 32-bit word's
  evaluation), `w32_wf`, `w32v_wf`.
- **n4_sC's first pieces, declared before any replay counts them (2026-11-10 04:10 PST, by `date`; file hash before ba3420500f467a55).** No statement change.
  `n4_rd8_nn` (layout ⇒ 0 ≤ rd32(f, 8)), `acl_ev` / `acl_wf` (the ACL index atom 67 + 4·xs + xt: its evaluation and membership),
  `acl_rng` (layout ⇒ 0 ≤ 67 + 4·rd32(f, 4) + rd32(f, 8) < 83, so the ACL cell is a w cell). All CLOSED on the probe. Next: a framed
  acquire rule (statement to be declared here before it is stated).
- **The framed acquire, declared before it is stated (2026-11-10 04:10 PST, by `date`; file hash before 59022c5feeaa8f67).** A derived rule (no new primitive), by
  triple4K_effbind + triple4K_frame + triple4K_acquire + effval_acquire + acqpost_v, with a commutation entailment `starK_comm_h`
  (holdsK{starK{P; R}; g; s} ⇒ holdsK{starK{R; P}; g; s}):
  `triple4K_acq_fr`: from [wf] J, p, n, c, l, pb, n2, i, ty, the continuation e[x], the e_eff and e_ret forms, Q, and the premise
  `<H>; cb: list{int}; u: 'J 'i 'cb >- triple4K{J; starK{liftK{lrat{p; n; c}}; starK{islock{l; pb; n2; i}; liftK{lrat{pb; n2; cb}}}}; e[capv{pb}]; Q}`,
  conclude `triple4K{J; starK{liftK{lrat{p; n; c}}; islock{l; pb; n2; i}}; e_eff{ty; acquire_op; args_cons{lockv{l}; args_nil}; x. e[x]}; Q}`.
  It states acquire's rule (triple4K_acquire) under a region frame, with acqpost's existential and its v = capv{pb} opened into the
  context; nothing about N4 is assumed. WRONG IF its proof needs a new primitive or changes triple4K_acquire.
- **The framed release, and two entailments, declared before the release is stated (2026-11-10 04:14 PST, by `date`; file hash before 9dde227a74bb3154).** Derived
  rules, no new primitive. `starK_comm_h` and `starK_rot_h` (holdsK{A ∗ (B ∗ C)} ⇒ holdsK{C ∗ (A ∗ B)}) are CLOSED on the probe, as is
  `triple4K_acq_fr` (declared 04:1x). `triple4K_rel_fr`: from [wf] J, p, n, c, l, pb, n2, i, cb, ty, the continuation e[x], the e_eff
  (release_op, args lockv{l}, capv{pb}) and e_ret forms, Q, the premise `'J 'i 'cb` and `<H>; v: BTerm{0} >- triple4K{J; starK{liftK{lrat{p;
  n; c}}; islock{l; pb; n2; i}}; e[v]; Q}`, conclude `triple4K{J; starK{liftK{lrat{pb; n2; cb}}; starK{liftK{lrat{p; n; c}}; islock{l; pb;
  n2; i}}}; e_eff{ty; release_op; …; x. e[x]}; Q}` — triple4K_release under a region frame, the pool's invariant read at cb. WRONG IF its
  proof needs a new primitive or changes triple4K_release.
- **n4_sC's remaining helpers, declared before any replay counts them (2026-11-10 04:32 PST, by `date`; file hash before 5fb394c5354ca548).** No statement change.
  `n4_isbool_vb`, `bool2_vb`, `tst_ev` / `tst_wf` (the inner test's value and membership), `n4g_lt` / `n4g_rd` (the post's g agrees with f
  below the bucket cell), `n4_leafT1` / `n4_leafT2` (the two guarded leaves' contents), `vb_false` / `vb_true`, `band_tl` / `band_tr`,
  `lt_bt`, `sub1_ev`. All CLOSED on the probe. n4_sC's assembly measured at 1.5 MB of proof text (200 s timeout): its two arms become
  stages n4_sD / n4_sE under the stage-split entry above.
- **Stages n4_sD / n4_sE stated, declared before any replay counts them (2026-11-10 04:43 PST, by `date`; file hash before b79d535e827f56be).** Under the stage-split
  entry. n4_sD (then arm): premises [wf] f, p, l, pb, xs, xb, cb; layf; xs = rd32(f, 4); lt_bool{24; f 0 + 1} = btrue; n4J 0 cb; the three
  guards in n4_leafT1's form (beq_int{rd32(f,0); M}, beq_int{f(ACL); 1}, lt_bool{0; xb} = btrue); the carried membership; pre
  starK{lrat pb 4 cb; starK{lrat p 83 (ltab f 83); islock l pb 4 0}}, post n4Post. n4_sE 'xb (else arm; xb is an argument, the arm does not
  read t): [wf] f, p, l, pb, xb, cb; layf; lt24; n4J 0 cb; the band = bfalse of n4_leafT2; 0 <= xb; the membership. n4_sC's statement
  is unchanged; its if's arms become one call each (xb := nth{cb; xs}). All three CLOSED on the probe. WRONG IF a stage's premise is not
  derivable at n4_sC's call site, or a stage needs a new primitive.
- **n4_side's pieces, declared before any is built (2026-11-10 04:46 PST, by `date`; file hash before 3b5e50c34dddcc08).** Derived rules, no new primitive, in
  virl4_trik after the stages. `lget_union_emp`: st_union{s; s1; s2} and emp s2 give lget{st_h{s}; a} = lget{st_h{s1}; a} and the same for
  st_r, for every a. `rcont_ext`: (all a. lget{h; a} = lget{h1; a}) gives rcont{h; p; n} = rcont{h1; p; n} for n in nat (ind on n).
  `lrat_union_emp`: st_union{s; s1; s2}, emp s2, lrat{p; n; c} s1 give lrat{p; n; c} s. `triple4K_lrat_pure`: from
  `<H>; x: phi >- triple4K{J; starK{liftK{lrat{p; n; c}}; B}; e; Q}` conclude `triple4K{J; starK{liftK{star{lrat{p; n; c}; pure{phi}}}; B}; e; Q}`
  (unfold triple4K and holdsK, take phi from the pure part, the store part by lrat_union_emp). Then `n4_side` exactly as the 21:23 entry
  states it, with the n4_X copies (22:2x): the pre starK{liftK{star{lrat{p; 83; ltab{f; 83}}; pure{n4_layf{f}}}}; islock{l; pb; 4; 0}},
  the program subst{subst{n4F; capv{p}}; lockv{l}}, the post n4Post{f; p; l; pb} — by triple4K_lrat_pure and n4_core. WRONG IF any of
  them needs a new primitive, or n4_side's statement differs from the 21:23 term beyond the declared n4_X renaming.
- **Amendment to the n4_side entry, before any of it is built (2026-11-10 04:47 PST, by `date`; file hash before 9e9960056c86082c).** `lget_union_emp`,
  `rcont_ext` and `lrat_union_emp` are WITHDRAWN as unneeded: trik already has `lrat_union_r` (st_union{s; s1; s2}, holds{emp; s2},
  holds{lrat; s1} ⇒ holds{lrat; s}). n4_side's pieces are `triple4K_lrat_pure` (as stated) and `n4_side`.
- **N4-S red control (2), LOCALIZED as N1's was (13:4x), declared before it is run (2026-11-10 06:00 PST, by `date`; file hash before 38d09d62236c93cf).** The 21:23 form
  ("the post with t replaced by b's start value, no ∃t, does not close") cannot be stated against the whole triple: b's start contents are not
  in the pre, which is the point. Localized at the one step that chooses t, `n4post_intro`: mutant post `n4Post_m` = n4Post with the
  body under the ∃ reading T0 := f (83 + rd32(f, 4)) instead of t (the binder kept and unused, so the stored script's shape survives;
  fset{f; K; f K} = f, so this is L3's own post read straight); `n4post_intro_m` 't = n4post_intro with n4Post_m. GREEN TWIN: n4post_intro,
  same script (its one `unfold_n4Post` renamed), same session. FIRES IF the twin CLOSES and the mutant leaves open a goal equating the leaf's
  table at t with the table at T0 (or `0 <= T0`). Run on a mutated tree, reverted after; nothing exported.
- **N4-S red control (1), LOCALIZED, declared before it is run (2026-11-10 06:01 PST, by `date`; file hash before 3541c23d871f9348).** F7's two-bracket F₄ re-reads the
  bucket in its second bracket (t′ ← load(b′, sender); store(b′, sender, t′ − 1); release), so that release must re-show n4J 0 at
  lupd{c′; s; nth{c′; s} − 1} knowing only n4J 0 c′ (the first bracket's lt(0, t) is about a different read). Localized at that release's
  J: MUTANT `n4_two_m`: [wf] c′ ∈ list{int}, s ∈ nat; s < 4; n4J 0 c′ ⊢ n4J 0 lupd{c′; s; nth{c′; s} -@ 1}. GREEN TWIN `n4_two_g`: the same with
  the one-bracket guard lt_bool{0; nth{c′; s}} = btrue added as the last premise. One script for both (n4J_upd with the value's nat-ness from
  lt_bt). FIRES IF the twin CLOSES and the mutant leaves `nth{c′; s} − 1 ∈ nat` (or its 0 ≤ form) open. Mutated tree, reverted; nothing exported.
- **Amendment to red control (2), before its decisive run (2026-11-10 07:29 PST, by `date`; file hash before cdc46093a271b394).** First run: green twin CLOSED; the mutant
  stopped at an incidental wf goal (the stored script's type closer does not type `pure{f K ≥ 0}`), so it did not reach the table and
  is NOT counted as firing. Narrowed: n4Post_m keeps `pure{0 <= t}` under the ∃ and reads T0 = f (83 + rd32(f, 4)) in the TABLE only,
  ltab{n4_fpost{n4_fset{f; K; T0}}; 83}. FIRES IF the twin CLOSES and the mutant leaves open the equation of the leaf's table at t with
  the table at T0. Red control (1) ran as declared: twin n4_two_g CLOSED, mutant n4_two_m OPEN 1 at `nth{c; s} − 1 ≥ 0` — FIRES (the two
  rules differ in premise count, so the assumption prefix is 5 vs 4 assumT; the body after it is one text).
- **N1-V's exact term, declared before any of it is built (2026-11-10 07:32 PST, by `date`; file hash before 99afdee418b39836).** On the 11-09 07:12 route
  (configuration invariant on ⟶₄, no triple logic), at the GENERAL start (fork posted to vir with the rec; a word for the empty start
  st0/lk0 before the first shape lemma lands changes only this statement): `n1_v`: for s ∈ Store with store_ok{s} and any k ∈ Locks,
  `all c: Cfg4. (reach4{(n1prog, (s, k)); c} => "assert"{is_terminal{fst{c}}} => retv4{fst{c}} = inl{venc{2}} in BTerm{0} + unit)`.
  No table hypothesis: newlock conses its fresh entry at the front of all three columns, so every later lookup of that id reads it.
  **How:** Inv(c) := c is one of N1's shapes (the four before the par; par{INC; INC; cont} at each pair of side progress points with the
  lock held by at most one side in its critical section, the cell = the sides past their store, a side between load and store
  carrying the value it read; the join; the continuation's acquire · load · release · ret), with the start's fresh address and id
  symbolic. Inv(start); Inv(c) ⇒ Inv on every element of l4succ{c}; Inv ∧ terminal ⇒ ret 2; reach4 by induction on n. Generated by
  script; plan tools l4/n1v/N1V-PLAN.md. WRONG IF it needs the triple logic or a hypothesis on k (each declared before taken).
- **N1-V's route REFINED, declared before any of it lands (2026-11-10 07:55 PST, by `date`; file hash before eac43e573afac186).** The
  statement `n1_v` above is UNCHANGED. The hand-written Inv is replaced by the reach sets themselves: at the symbolic start (n1prog,
  (s, k)), `l4reach{n}` is COMPUTED by one conversion (l4succ one constructor at a time via l4succ_eff_gen / par_gen / ret_gen, the
  store and lock functions unfolded, keys compared by `beq_int_refl`: every key N1 compares is syntactically the same term, rend{st_r{s}}
  or lfresh{fst{k}}). MEASURED on the probe before this entry: l4reach{16} = nil (1.9 s); l4reach{15} = two copies of (ret venc{2},
  cell 2, lock free), the two orders of the critical sections. Lemmas: `n1prog_wf` (n1prog ∈ BTerm{0}); `n1v_r16` (l4reach{16} = nil);
  `n1v_past` (n ≥ 16 ⇒ l4reach{n} = nil, by induction through l4reach_succ); `n1v_at<i>` for i = 0..15 (each element of the computed
  l4reach{i} that is terminal returns venc{2}); `n1_v` by cases on n. Module: virl4_trik (it holds the checked n1prog copy), not the
  `virl4_inv` named in the module list above. store_ok{s} stays a hypothesis of the declared term and is not used. WRONG IF it needs the
  triple logic or a hypothesis on k, or if a computed list is checked by anything but the kernel's rewrites. Red control declared before
  its run: N1 with ONE side's acquire removed (its INC unlocked) must leave a terminal configuration returning 1, so n1_v's proof fails.
- **N4-V's exact term, declared before any of it is built (2026-11-10 09:36 PST, by `date`; file hash before 6101349930c1cd4c).** H5(a), on ⟶₄, no
  triple logic; at the GENERAL start, as N1-V. `n4prog` := virl4_prog's l4_N4 copied into virl4_trik byte for byte (checked by script, as
  n1prog), closed by `subst{subst{subst{n4prog; lockv{l}}; capv{p1}}; capv{p2}}` =: N4[l, p1, p2]. Hypotheses: f1, f2, tk ∈ int → int;
  n4_layf{f1}, n4_layf{f2}; 0 ≤ tk i for 0 ≤ i < 4; p1, p2, pb, l ∈ int; s ∈ Store with store_ok{s} whose three regions READ BACK
  (lget{st_r{s}; p1} = inl 83 and st_load{p1; i; s} = inl (f1 i, s) for 0 ≤ i < 83; the same for p2/f2 at 83 and pb/tk at 4);
  k ∈ Locks with lget{fst{k}; l} = inl pb and lget{fst{snd{k}}; l} = inl 0 (ℓb free, protecting pb). Claim `n4_v`:
  `all c: Cfg4. (reach4{(N4[l, p1, p2], (s, k)); c} => "assert"{is_terminal{fst{c}}} => all sd: int. (0 <= sd => sd < 4 =>
  n4em{c; p1; f1; sd} +@ n4em{c; p2; f2; sd} <= tk sd))`, where `n4em{c; p; f; sd}` := 1 if n4_rd32{f; 4} = sd and the final store
  holds 0 at cell 1 of p (CODE: 0 is written on EMIT only, 1 or 2 at the other exits), else 0. LIMITS, riding with the term: counted at
  TERMINAL configurations (N4 has no loop; a run that faults or blocks has no terminal configuration and is not counted); f1, f2 are
  each side's own frame, so each side emits at most once. **Route (priced at the next bank, not built):** the computed-reach route of
  N1-V does NOT carry over (F₄'s ifs read the symbolic f, and l4reach counts PATHS: two ~30-step sides interleave binomially). Inv on
  configurations: a side-local shape per F₄ program point (the term at that point with its loaded values as venc of f's cells) × the
  par × the store/lock facts, with H5(a)'s count `b(sd) + #{sides past their decrement with sender sd} = tk sd` (b read at pb when ℓb
  is free, from the holder's last store when held); preservation by l4succ_par_gen + one side-step lemma per program point and an
  interference lemma (a side's step touches only its own region and, under ℓb, pb). WRONG IF it needs the triple logic or a
  hypothesis on k beyond ℓb's entry.
- **N4-V's term AMENDED before any of it is built (2026-11-10 09:37 PST, by `date`; file hash before 21e7403669bfc3cf): the entry above counted at
  TERMINAL configurations, and that is VACUOUS.** l4_N4's continuation is `free(w1p); free(w2p); ret ()`, so at a terminal configuration
  both regions are gone, st_load of CODE reads inr, n4em reads 0 and the claim holds for every program. Found by reading l4_N4's tail
  before writing n4prog. **The count moves to the JOIN:** `n4_v` := `all c: Cfg4. (reach4{(N4[l, p1, p2], (s, k)); c} =>
  "assert"{n4joined{fst{c}}} => all sd: int. (0 <= sd => sd < 4 => n4em{c; p1; f1; sd} +@ n4em{c; p2; f2; sd} <= tk sd))`, where
  `n4joined{e}` := e is a par whose two sides are terminal (read by dest_bterm on par_op's 3rd and 4th subterms; bfalse otherwise).
  Every terminating run passes through such a configuration (the join is the par's only exit); n4em is unchanged (CODE is written by
  every exit of F₄ and nothing after it until the frees). A red control will be declared that would catch the vacuous form: the same
  claim with a side's bucket guard removed must fail at a join.
- **N4-V's term AMENDED a second time, on vir's 09:38 reading (@99,919,011), before any of it is built (2026-11-10 09:39 PST, by `date`;
  file hash before 13caa6cc8c2fcc41): the count is taken at EVERY reachable configuration that is still the par, emits so far read from the term.**
  vir: the row reads "on every run", and the join form misses a run that blocks or faults before its join. The par form covers those
  (a blocked or faulting run stays inside the par). `n4_v` := `all c: Cfg4. (reach4{(N4[l, p1, p2], (s, k)); c} => "assert"{n4inpar{fst{c}}}
  => all sd: int. (0 <= sd => sd < 4 => n4em{c; 1; p1; f1; sd} +@ n4em{c; 2; p2; f2; sd} <= tk sd))`, where n4inpar{e} := e is a par;
  `n4em{c; j; p; f; sd}` := 1 if n4_rd32{f; 4} = sd and side j of fst{c} has EMITTED, else 0; side j has emitted iff its term is the
  pending PAY store (an eff of store_op whose 2nd argument evaluates to 2: the only store to cell 2 in F₄, made only inside EMIT, right
  after CODE := 0) or it is terminal and cell 1 of p reads 0 in the store (CODE: 0 written by EMIT only, 1 or 2 by the other exits).
  n4joined is dropped. LIMIT, beside the row: a configuration past the join has no sides (the continuation frees w1, w2 and emits
  nothing), so it is not counted; its emits are the join's.
- **N4-V's term AMENDED a third time, before any of its invariant is built (2026-11-10 10:06 PST, by `date`; file hash before 3c12c05a2cbff930):
  ONE HYPOTHESIS ADDED, `"not"{p1 = p2 in int}`, because without it the claim is FALSE.** Found while writing the invariant's store
  half. The start's hypotheses read back w1 at p1 (83) and w2 at p2 (83) but never say p1 ≠ p2, and store_ok's disjointness speaks
  only of DISTINCT keys. Counterexample at p1 = p2 (so f1 = f2 on 0..82, one sender sd) with tk sd = 1: side 1 acquires, reads t = 1,
  decrements to 0, releases; side 2 acquires, reads 0, takes the else exit, releases, writes CODE := 2, returns; side 1 then writes
  CODE := 0 and PAY := 24 and returns. Both sides are terminal inside the par and the shared CODE cell reads 0, so n4em reads 1 for
  each: 2 > tk sd = 1. pb needs no new hypothesis: lget{st_r{s}; pb} = inl 4 and lget{st_r{s}; p1} = inl 83 already force pb ≠ p1, p2.
  Faithful to N4: l4_N4 allocates w1 and w2 by two allocs, so they are distinct keys at every run of the program itself; the general
  start drops the allocs and must keep that one fact. Nothing else in the term changes.
- **N4-V's emitted-test CORRECTED before any count lemma is built (2026-11-10 10:46 PST, by `date`; file hash before 3b90a18f607f7591):
  n4pay now also requires that the store's FIRST argument is the side's own frame (`capbase` of it = p).** Found while proving
  "which points have emitted" per F₄ point: the 09:39 entry describes n4pay as "an eff of store_op whose 2nd argument evaluates to 2:
  the only store to cell 2 in F₄" — false: the BUCKET store at F₄'s decrement (`store(b, sender, t − 1)`) has the bucket INDEX as its
  2nd argument, which is 2 when the sender is 2, so n4em counted that side as having emitted one step before its decrement (measured:
  n4emd at that point normalises to `beq_int{sender; 2} ∨ false`). The old term was still true (that side holds beta = bucket(sd) > 0,
  one unit of slack) and implied the row, but n4em did not mean "has emitted". Amended: `n4pay{e; p}`, `n4emd` passes p; the claim's
  statement is otherwise unchanged. Every emitted-at-point lemma is re-run on the corrected definition.
- **N3's refutation, its exact term and route, DECLARED BEFORE ANY OF IT IS BUILT (2026-11-10 16:04 PST, by `date`; file hash before ac072fa7bf1fb44f).**
  F7: "N3 the refutation of `{emp} N3 {_. True}₄` at its release". Not built until now (N3-T only, n3_ty). The row, in virl4_trik:
  `n3_nt` := `"not"{triple4K{n3J; liftK{emp}; n3prog; n3Q}}`, where
  `n3J` := `lambda{i. lambda{c. exst v: int. ('c = 'v :: nil in list{int} & 0 <= 'v)}}` (inv(v) := v ≥ 0 at F13's index 0, read as n1J is: every
  index, one-cell contents) · `n3Q` := `lambda{v. lambda{g. lambda{s. "true"}}}` ({_. True}: holds on EVERY store at every knowledge, so the
  refutation cannot come from the post) · `n3prog` := virl4_prog's l4_N3 byte for byte with its one `ty_lock` read as `ty_lock4` (n1prog's reason,
  2026-11-09 20:06 (a)/(c); a script check, as n1prog-check.py, compares the two right-hand sides and its output is quoted in the status).
  **Route:** assume the triple; `adeq4K` at the EMPTY start (P = liftK{emp}; s = si = sf = s0 = st0; k = lk0; holdsK at g = nil by emp_st0;
  invs{n3J; lk0; st0} vacuous; st_union3 of four st0; store_ok st0). N3 is one thread with no par: l4reach{6} of the start is computed by
  conversion (N1-V's `_N1R` route) to the one terminal configuration (ret it, σ_T, k_T), where lock 0 is FREE on region p holding [−1].
  adequacy gives s1, si1 with invs{n3J; k_T; si1} and st_union3{σ_T; s1; si1; st0}; invs at the free lock gives (p′, n, i, c) with
  rcont{st_h si1; p′; n} = c and n3J i c; si1 ⊆ σ_T (ljoin_r then ljoin_l, both heaps) with lget_det fixes p′ = p and n = 1, rcont_sub moves the
  contents to σ_T, so c = [−1] and n3J i [−1] reads 0 ≤ −1. The refutation is AT THE RELEASE: the release returns the region to the pool
  with contents −1, and the free lock's invariant is what adequacy carries to the terminal.
  WRONG IF: it needs a hypothesis beyond the empty start, or a step other than the release (alloc, store 0, newlock, acquire, store −1) is
  where it fails. **Red control, declared now, before its run:** the same proof at n3Jm := c = [v] (no `0 <= v`) must stay OPEN at exactly
  the arithmetic goal (no contradiction at [−1]); its green twin at n3J CLOSES with the same tactic. LIMITS beside the row: one start (the
  empty one) suffices for a refutation — one counterexample run — so no general start is claimed; and the refutation is of the TRIPLE through
  adequacy, not a statement that safe4K fails at a named step index.
- **Q6 and semantic typing: the scope taken, and Q6a's exact term, DECLARED BEFORE ANY OF IT IS BUILT (2026-11-10 16:28 PST, by `date`; file hash before a9fe6549ca3b1630).**
  Posted to vir and the helm 16:2x with the L2-measured price (both rows rest on a ⊢₄ PRESERVATION; L2's alone was parts 4–148): **(A)** Q6
  attempted ALONE under a CAP of **2026-11-12 EOD PST**; **semantic typing (OBJECT-L4 §2, Y5 carried to ⟶₄) is reported UNREACHED at L4 CLOSED**,
  stated here as the row: `{n; dl} ⊢₄ e : T ⇒ {owned(dl)} e {_. ⊤}ᵢ₄` at every closed typed e (F4's carvings), never attempted, because it needs
  progress and the reach induction — the steps L2 stopped at by his 11-08 word — with no virl2_sem* line usable.
  **Q6 in two halves.** Q6's words (PREDICTIONS amend-21): "a typed configuration never has two threads with a load/store on one cell outside a
  held lock … no assumption beyond ⊢₄". **Q6a** is that sentence at ONE configuration; **Q6b** is "every configuration reachable from a typed
  program is typed" (⊢₄ preservation along ⟶₄), attempted after Q6a inside the cap and reported UNREACHED at it if not closed.
  **A TRAP, MEASURED BEFORE ANY TERM WAS WRITTEN:** tc4's names come from `cvar_name`, which reads ONLY `cvar` nodes; a running configuration
  holds `capv{p}` literals (alloc's result), and tc4's load/store clauses read `cvar_name` of the address atom, so NO configuration past its
  first alloc can be tc4-typed at an access. Q6a stated over raw tc4 would be VACUOUS (no typed configuration performs an access). So the
  configuration typing is tc4 of `unval4{e}`: every `capv{x}` node read as the `cvar` node with the same child (`a_cvar{p}` and `capv{p}` are
  both `mk_term{_; venc{p} :: nil}`), the reading L2's runtime checker tc2r took (a name token is a cvar or a capv). On a term with no capv,
  unval4 is the identity, so a typed PROGRAM's start is typed in this sense.
  - `unval4{t}` := `fix{f. lambda{t. dest_bterm{'t; l, r. 't; d, op, st. ifthenelse{is_same_op{'op; capv_op}; mk_term{cvar_op; 'st};
    mk_bterm{'d; 'op; map{x. 'f 'x; 'st}}}}}} 't`.
  - `nacc4{e; s}`: the addresses of e's NEXT load/store actions that are IN BOUNDS of their region — for an `eff` of `load_op`/`store_op` whose
    argument list evaluates (argev4) to `vs` with `capbase{hd vs} = inl p`, `hd{tl vs}` a numeral i, `lget{st_r s; p} = inl n`, `0 ≤ i < n`:
    `[p + i]`, else `nil`; through `let`'s bound term and BOTH sides of `par` (append); `nil` at every other node. An out-of-bounds access is an
    index fault (L2-E1/E2, "up to index faults"), not an access to a cell.
  - `race4{c}` (F2's race4, made exact): a term recursion through `let`'s bound term and both sides of `par`; at a `par`, true iff some address is
    in both sides' `nacc4` (`lcommon`), or either side has a race4. Two loads count, as F2 says. No lock exemption is written in: "outside a held
    lock" is the CLAIM's qualifier, and a held lock's region is owned by its holder, so the claim is that no two sides ever touch one cell at once.
  - **Q6a** `q6a` := `∀e: BTerm{0}. ∀s k n dl T. tc4{n; dl; unval4{e}} = inl{T} ⇒ store_ok{s} ⇒ race4{(e, (s, k))} = bfalse`.
  **Route (Q6a):** a typed term's bound term and par sides are typed (tc4m's let clause checks the bound term at `lfilt{e₁; dl}`, its par clause each
  side at `lfilt{eᵢ; dl}` and requires `lfilt{e₂; lfilt{e₁; dl}} = nil`); a typed load/store's address atom names k ∈ its dl (`lmem{k; dl}`), and
  that dl is a sublist of the side's `lfilt{eᵢ; dl}`, so k ∈ dl and k occurs in that side; the atom evaluates to `capv{k}` (unval4 maps that capv
  to `a_cvar{k}`). Two sides touching one address a: same name k ⇒ k in `lfilt{e₂; lfilt{e₁; dl}}`, refuted; different names p₁ ≠ p₂, both
  regions live with a in each ⇒ store_ok's disjointness refutes it. WRONG IF: it needs dl distinct, a liveness hypothesis tying dl to the store, or
  any hypothesis beyond tc4 + store_ok. **Red control, declared now:** a par whose two sides load the same capv cell (N2's shape at run time)
  must be (i) refused by tc4 after unval4 and (ii) have race4 = btrue at a store holding the cell — so the theorem's hypothesis is what excludes it.
  **LIMIT beside Q6a:** it is a statement about a configuration; that a RUN's configurations are typed is Q6b. INFORMED, declared: a vir STATUS row
  (164) describing the Lean arm's Q6 route ("Q6 PRESERVED … pres₄") passed through a grep of mine at 16:0x; I have read no Lean file.
- **N3 STATUS — REFUTED as declared (2026-11-10 17:30 PST, by `date`; file hash before f848eb86f44b89ca).** `n3_nt` := `"not"{triple4K{n3J; liftK{emp}; n3prog; n3Q}}`,
  on the 16:04 route unchanged: adeq4K at the empty start; the one configuration l4reach{6} reaches (computed by conversion, `n3_r6`) is
  `(ret a_unit, ([(0,−1)], [(0,1)]), lock 0 free on base 0)` — n3T writes the lock id as 0, the value of lfresh{nil} (unfold_lfresh in the
  conversion); `n3fr` (generic: a free lock's invariant holds of the contents the WHOLE store has in its region, via `n3su`, si ⊆ s0 on both
  heaps) gives n3J i [−1], and omegaT refutes 0 ≤ −1. n3prog-check.py prints "N3PROG-CHECK EQUAL".
  - **Count:** virl4_trik **781/781** (t31 = t30's 767 + 14, replay 2,209/2,209 steps ok, exported), **census GROUNDED 781, INCOMPLETE 0, PRIM 0**
    (CHECK_TO 7200, one session, 1,936 s), every theory rule present in the census output by name (missing: none). n3_nt: complete grounded proof,
    569 primitive steps, 349 dependencies. The 14: n3prog_wf · n3J_wf · n3Q_wf · n3T_wf · n3_r6 · n3su · n3fr · n3ok · n3inv0 · n3h0 · n3u0 ·
    n3memwf · n3_reach · n3_nt. Other virl4 modules untouched.
  - **Red control FIRES (tools l4/n3/red_m.ml, declared 16:04 before its run):** the same tactic with n3J read as n3Jm. ⚠️ Form taken: n3Jm is
    `c = [v] & True` rather than `c = [v]` — the SAME predicate, written so the proof keeps its shape (with the conjunct dropped, the tactic broke
    structurally one step early, which isolates nothing). Twin at n3J CLOSES; mutant OPEN 1 at exactly `⊢ False` with hyps `−1 = v` and `True`.
- **Q6a amendment: `nacc_at` made TOTAL, as the 16:28 text already reads it (2026-11-10 19:3x PST, by `date`; file hash before 85ac5d330e1da463).
  DECLARED BEFORE ANY RULE USES IT.** Found by mojave (head 139) while stating the `nacc_at` elimination lemma, before any Q6a-main proof.
  The module's `nacc_at` (f698b0ef6) reads `hd{vs}` and `hd{tl vs}` UNGUARDED; MetaPRL's `hd{nil}` is `undefined` (itt_list2), so a load/store
  whose arguments evaluate to fewer than two values (an `inl{nil}` or `inl{[capv{p}]}` from `argev4`, both reachable on a closed BTerm{0})
  makes `nacc4`, hence `race4`, STUCK. Then `race4{..} = bfalse in bool` is not a type at every e, and Q6a's statement could not be proved
  well-formed. The SAME defect class as L1's `hd{nil}` in `aeval` (fixed 2026-11-02 19:4x, its comment in virl1_eval).
  **The 16:28 text is total** ("… `hd{tl vs}` a numeral i … `[p + i]`, else `nil`"): with fewer than two values `hd{tl vs}` is no numeral, so
  the declared value is `nil`. **The fix makes the module say that and nothing else:** `nacc_at{vs; s}` := `list_ind{vs; nil; c, r, _.
  list_ind{r; nil; j, r2, _. decide{capbase{c}; p. ifthenelse{band{is_num{j}; inb{s; p; vdec{j}}}; (p +@ vdec{j}) :: nil; nil}; x. nil}}}`.
  **Pinned against the old reading where the old one was defined:** `q6_nacc_agree` (an interactive_rw, by reduction) — at every `c :: j :: r`
  the new body IS the old body with `hd vs = c`, `hd{tl vs} = j`. No other definition changes; the red control and the route are unchanged.
  **Owed, and NOT in the 16:28 route (it listed none):** `nacc4_wf` (∈ list{int}) and `race4_wf` (∈ bool) on BTerm{0}, by bterm induction, so
  that q6aP and q6nP are types. Counted beside Q6a; a statement whose wf is unproved is not a theorem here.
- **Q6a STATUS — PROVED AND COUNTED, red control HALF RUN (2026-11-10 21:21 PST, by `date`; file hash before a9e77e3f1cadefb2).** `q6a` as declared (16:28, with
  the 19:3x `nacc_at` amendment): **∀e: BTerm{0}. ∀s k n dl T. tc4m{btrue; n; dl; unval4{e}} = inl{T} ⇒ store_ok{s} ⇒ race4{(e, (s, k))} = bfalse**,
  no hypothesis beyond tc4 + store_ok.
  - **Count:** module virl4_sem **51/51** (fresh replay, 105 steps ok, 0 err, exported), **census GROUNDED 51, INCOMPLETE 0, PRIM 0** (CHECK_TO 7200,
    one session), vir 227736318. Tools e8b0334 (l4/sem/sem.ml + sem.mp + run-sem.sh).
  - **Route as built (the declared route, plus what it was missing):** LEMMA A `q6n_aux` (bterm induction): let and par through the inversion rules
    `q6_tc_let` / `q6_tc_par` (tc4m's clause at an unval4'd node), eff through `q6_eff_case` = `q6n_eff` with F := tc4m's eff chain. F is
    typed by virl4_tc4t's `t4_eff_body`, and F's load/store property is proved; `q6_args_name` ties tc4's name to the evaluator's address.
    Par core `q6_par_nc`: lemma A on both sides; `q6_disj` forces the names equal; `q6_lfilt_occ_aux`/`q6_lfilt_in_aux` then put the name in
    the double filter, which `is_nil` refutes. **Not in the 16:28 route, built because the statement needed them:** `nacc4` ∈ list{int}
    and `race4` ∈ bool (owed by the amendment), argl of a closed term lists closed terms, `unval4` keeps depth (compat of the mapped kids),
    and index-4 kid facts for the par body.
  - **WRONG IF, checked:** it needed no distinctness of dl and no liveness hypothesis; the only hypotheses are tc4 + store_ok.
  - **Red control:** **(ii) CLOSED** — `q6r_race`: race4 = btrue on N2's shape at run time (a par of two load-then-store sides on `capv{0}`,
    store with region 0 of length 1; tools 1fc102d, probe, not yet in the counted module). **(i) NOT RUN** — "refused by tc4 after unval4"
    is owed; blanket unfolding of tc4m explodes, so the next head computes it stepwise. **LIMITS beside the row:** Q6a is a statement about
    ONE configuration; that a run's configurations stay typed is Q6b, UNREACHED (cap 11-12 EOD); semantic typing UNREACHED as declared.
- **Q6a RED CONTROL — BOTH HALVES CLOSED AND COUNTED (2026-11-10 22:07 PST, by `date`; file hash before d8d121bbf891e1e2).** The control declared
  16:28 (968ccd307), on N2's shape at run time `q6r_cfg` (a par of two load-then-store sides on `capv{0}`, then frees):
  - **(i) `q6r_tc`:** `tc4m{btrue; 1; 0 :: nil; unval4{q6r_cfg}} ~ inr{it}` — tc4 REFUSES it after unval4 (both sides name the cell 0, so
    `lfilt{e₂; lfilt{e₁; [0]}} = [0]` is not nil). Computed step by step: unval4 is unfolded only under tc4m or occ (`q6r_uv_occ`, and
    constructor rewrites `q6r_uv_*` that fire only under unval4), lfilt only at an explicit cons/nil (`q6r_lfilt_cons`/`_nil`); each
    dest_bterm wf side goal closed by `q6uv_wf`/`q6uv_compat`/`q6r_bd_uv` and the concrete-term recipe (unfold, normalizeBTermC, autoT).
    The binder-wf helpers `q6r_btn*`/`q6r_bt1*`/`q6r_d1`/`q6r_dn` are copies of virl4_trik's `n1w_*`/`q8w_*` (same arm, same author;
    virl4_sem does not extend virl4_trik). **(ii) `q6r_race`:** race4 = btrue at a store holding the cell (closed 21:1x, now counted).
  - **Count:** module virl4_sem **77/77** (fresh replay 157 steps ok, 0 err, exported), **census GROUNDED 77, INCOMPLETE 0, PRIM 0**
    (CHECK_TO 7200, one session); the 26 new: q6r_race · 24 helpers · q6r_tc, every one named in the census output.
  - **What the control shows:** the theorem's hypothesis (tc4 after unval4) is what excludes N2; without it race4 is btrue on that configuration.
    **LIMITS unchanged:** Q6a is about ONE configuration; Q6b (a run's configurations stay typed) UNREACHED as of this row, cap 11-12 EOD.
