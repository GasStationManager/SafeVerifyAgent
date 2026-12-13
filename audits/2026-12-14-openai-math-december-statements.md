# openai/math — December 11–12 results (families 382–384): statement rung

Status: **statement rung and source scan only. Nothing was built, no `#print axioms` ran, no
kernel or external checker saw any proof, the comparator was not run, and `lake`/`lean` were
not invoked at all** (the machine's memory was reserved for another job; the repository's
`lakefile.lean` was never executed). What this pass did: read each headline's comparator
challenge file and json, wrote the statement out as mathematics, compared it with the README
headline and the standard conjecture, computed the import closure of each solution module
from source (`dec-intake/tools/closure2.py`, the 9/4 audit's script) and grepped each closure
for trust-surface tokens. Of the challenge files, ERH, Schanuel, SchanuelDiscrepancies,
p-adic Schanuel, HoffmanBasis, PadicLogarithms, ClassicalABC, EffectiveABC and TruncatedVojta
were read line by line; EffectiveZilberPink (1,022 lines) was read at the theorems and the
definitions they unfold through (lines 620–660, 737–1022) plus an outline of the rest;
EffectiveVojta (1,056 lines) and UnboundedVojta (301) only at their theorem statements;
HeckeArtin, RiemannZetaValues, SharpHigherABC, MinimalFourTermException not read. Auditor:
one Claude-family agent; no independence between models.

Artifact: `github.com/openai/math` at `0a7d702`, local read-only clone `/home/user/openai/math`;
Lean `v4.34.1`, Mathlib `d13f23b` (manifest line 8), the same pins as the 9/4 audit. All paths
below are relative to `lean/` unless stated. Mathlib sources were read from the 9/4 audit's
slice checkout at the same commit. Intake: `dec-intake/`.

Classification: PAIRED in form, BARE in substance (as for 9/4): every challenge is by the same
author as the proof. Several challenge files carry the Formal Conjectures Apache header and
"This file was modified" (ERH, Schanuel, ClassicalABC); the original files were not fetched,
so what was modified is known only where the file says (ERH, below).

## 1. Headline table

| headline | challenge (theorem lines) | solution module : line | statement verdict | holes | closure (project modules / lines) | deps beyond Mathlib |
|---|---|---|---|---|---|---|
| RH | `ExtendedRiemannHypothesis.lean:58` | `ExtendedRiemannHypothesis/Main.lean:24` (re-exported by `.FormalConjectures`) | **EXACT** (Mathlib's `RiemannHypothesis`) | none | 1,081 / 199,784 | none |
| ERH, Dedekind ζ | `ExtendedRiemannHypothesis.lean:98–112` | `ExtendedRiemannHypothesis/FormalConjectures.lean:245` | **EXACT** | none | same closure | none |
| GRH, primitive Dirichlet | `ExtendedRiemannHypothesis.lean:73–85` | `FormalConjectures.lean:179` | **EXACT** | none | same closure | none |
| abc (classical, 3 forms) | `ClassicalABC.lean:35–67` | `ABC/Main.lean:46,63,93` | **EXACT** | none | 507 / 104,499 | none |
| abc explicit bound | `EffectiveABC.lean:11–104` | `ABC/Effective/Main.lean:24,56,62,68,75,86` | **EXACT** to the scope note; "explicit" = a 5-fold tower (§2.4) | none | 569 / 117,320 | none |
| Schanuel | `Schanuel.lean:40–42` | `Transcendence/Schanuel.lean:12` | **EXACT** | none | 5,984 / 1,409,397 | none |
| p-adic Schanuel | `PadicSchanuel.lean:9–37` | `Transcendence/PadicSchanuel/Theorem.lean:246,252` | **EXACT** | none | 6,305 / 1,471,362 | none |
| odd zeta values | `HoffmanBasis.lean:56–60` | `Transcendence/MixedTate/HoffmanBasis.lean:13` | **EXACT** (over Q̄, at least as strong as over ℚ) | none | 705 / 205,704 | none |
| Leopoldt | `PadicLogarithms.lean:79–85` | `Transcendence/PadicLogarithms/AlgebraicIndependence.lean:48` | **EXACT** | none | 293 / 87,742 | none |
| Gross–Kuz'min | `PadicLogarithms.lean:93–105` | same file `:61` | **EXACT by reading** (an equivalent form; flagged for a specialist, §2.6) | none | same closure | none |
| Vojta (truncated, bounded degree) | `TruncatedVojta.lean:281–292` | `Vojta/Main.lean:45` | **UNDECIDED**: shape is Vojta's truncated conjecture with d(P) coefficient 1; meaning rests on ~280 lines of in-file scheme theory | none | 1,266 / 292,878 | none |
| strong Bombieri–Lang | `TruncatedVojta.lean:405–423` | `Vojta/Main.lean:97` | **UNDECIDED**: non-vacuity of `GeneralType`/`Pair` not shown | none | same closure | none |
| effective Zilber–Pink | `EffectiveZilberPink.lean:996–1020` | `ZilberPink/EffectiveTheorems.lean:939,961` | **UNDECIDED**: ~950 lines of in-file mixed-Shimura model; inhabitation of `Mixed` not shown | none | 13,808 / 2,607,453 | none |
| Mumford–Tate | — | — | **no Lean statement** (`docs/382.md:24` excludes it) | — | — | — |

Every comparator json (copied to `dec-intake/comparator/`) has `definition_names: []` and
`permitted_axioms` = {propext, Quot.sound, Classical.choice}; `enable_nanoda` is `false` or
absent (TruncatedVojta, EffectiveVojta, UnboundedVojta, EffectiveZilberPink, PadicSchanuel).
So no definition is a hole in the lesson-18 sense: every project definition inside a challenge
file is compared by value with the solution's. The statement-rung question is therefore
whether those in-file definitions mean the standard objects, which is what §2 reads.

The reading-group note (`downstream.md`) is confirmed on its two points: the December
READMEs carry no Lean paragraph, and the family docs claim comparator statements for all
headlines except Mumford–Tate and the general tensor/adelic/monodromy results
(`docs/382.md:24`). Two places where the family summary in `CONTENTS.md` says more than Lean:
`CONTENTS.md:9405` claims the number of rational points on a curve of genus ≥ 2 is bounded in
terms of the genus and the number field alone, while `docs/383.md:68` says the Lean finiteness
statement does not give such a bound; and `CONTENTS.md:9326` claims decidability of the real
exponential field, which `docs/382.md:24` says the comparator statements do not state.

## 2. The statements, unfolded

### 2.1 RH, GRH, ERH (`ComparatorChallenges/ExtendedRiemannHypothesis.lean`, 116 lines; json lines 1–15)

json: `solution_module` `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`;
`theorem_names` `…ExtendedRiemannHypothesis.riemannHypothesis`, `…GRH.generalized_riemann_hypothesis`,
`…ERH.extended_riemann_hypothesis`; `definition_names` []; axioms the standard three;
`enable_nanoda` false.

- RH (`:58`): `RiemannHypothesis`, Mathlib's (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185–186`):
  ∀ s, ζ(s) = 0 → s ∉ {−2(n+1)} → s ≠ 1 → Re s = 1/2, with Mathlib's `riemannZeta`, which is
  the analytic continuation (its value at 1 is a junk value, excluded by `s ≠ 1`). Exact.
- GRH (`:73–85`): for q ≥ 1, χ primitive mod q, χ.LFunction s = 0 and s not in the project set
  `trivialZeros χ` ⇒ Re s = 1/2. `trivialZeros`: q = 1: {−2(n+1)}; χ odd: {−2n−1}; otherwise
  {−2n, n ≥ 0} (including 0, correct for even primitive χ ≠ 1 where L(0, χ) = 0). These are
  exactly the trivial zeros; nothing else is excluded. Exact.
- ERH (`:91–112`): `IsDedekindZeta K Z` := Z is complex-differentiable on ℂ∖{1} and
  Z(s) = `NumberField.dedekindZeta K s` for Re s > 1; `ExtendedRiemannHypothesis K` := for every
  such Z and every s with 0 < Re s < 1, Z(s) = 0 ⇒ Re s = 1/2; theorem: for every number field
  K (any universe). Mathlib at `d13f23b` defines only the series:
  `dedekindZeta K s = LSeries (n ↦ #{I : absNorm I = n}) s` (`Mathlib/NumberTheory/NumberField/DedekindZeta.lean:49–50`),
  a `tsum` (`LSeries/Basic.lean:74–75,164–165`), so it is the junk value 0 wherever the series
  is not summable, i.e. throughout the critical strip. Mathlib has no continuation. The
  challenge's own docstring (`:95–97`) says this is why it quantifies over continuations; this
  is presumably (not verified) the "modification" of the Formal Conjectures file, and it is the
  correct repair: stated with Mathlib's function directly, every point of the strip would be a
  "zero" and the statement would be false. Two checks: (i) uniqueness — ℂ∖{1} is connected,
  so any two such Z agree there (the solution uses exactly this, `FormalConjectures.lean:254–260`);
  (ii) non-vacuity — a universal statement over continuations is empty if none exists; one
  exists by Hecke's theorem, and the solution environment itself constructs one:
  `dedekindZeta_criticalLine` (`ExtendedRiemannHypothesis/Main.lean:16–21`) supplies an entire g with
  g(s) = (s−1)ζ_K(s) on Re s > 1. The value at s = 1 is unconstrained but s = 1 is outside the
  open strip. The strip zeros on Re s = 0 or 1 are excluded by the open strip, which is the
  standard ERH (there are none). The case K = ℚ: `dedekindZeta ℚ` is ζ's series (one ideal of
  each norm), so ERH(ℚ) is RH in the strip; RH is in any case stated separately via Mathlib.
  **EXACT.**

### 2.2 Schanuel (`Schanuel.lean`, 44 lines; `SchanuelDiscrepancies.lean`, 29 lines)

`schanuel` (`:40–41`): ∀ n, z : Fin n → ℂ ℚ-linearly independent ⇒ n ≤ `Algebra.trdeg ℚ`
(ℚ(z₁…zₙ, e^{z₁}…e^{zₙ}) as an `IntermediateField` of ℂ). `Algebra.trdeg` is the supremum of
cardinalities of algebraically independent sets (`Mathlib/RingTheory/AlgebraicIndependent/Basic.lean:45–46`),
a `Cardinal`; the supremum is bounded by the field's cardinality, so no junk value. `cexp` is
`Complex.exp`. This is Schanuel's conjecture verbatim. **EXACT.** The two companion statements
(`SchanuelDiscrepancies.lean:57–71`) are about the ℚ-Kähler differentials of ℂ and are not
read as headlines.

### 2.3 p-adic Schanuel (`PadicSchanuel.lean`, 39 lines)

Project definitions: `PadicComplex.expRadius p = p^{−1/(p−1)}` (`:10–11`); `rationalRank z` =
dim_ℚ span_ℚ(range z) (`:18–19`); `discrepancy` (`:22–24`). `trdeg_ge_rationalRank` (`:29–32`):
for prime p and z : Fin n → ℂ_p with ‖zᵢ‖ < p^{−1/(p−1)} for all i, rationalRank(z) ≤
trdeg_ℚ ℚ(z, exp z). `exp` here is `NormedSpace.exp`, the `tsum` of the exponential series
with a chosen ℚ-algebra structure (`Mathlib/Analysis/Normed/Algebra/Exponential.lean:107–130`);
the ℚ-algebra structure on a characteristic-zero field is unique, and the series converges
exactly on the stated open disk, so the junk branch is not reached. ℂ_p's norm extends the
p-adic norm with ‖p‖ = 1/p (`Mathlib/NumberTheory/Padics/Complex.lean:101`). Rational rank in
place of "n linearly independent" is the general (equivalent) form. **EXACT.**

### 2.4 abc (`ClassicalABC.lean`, 69 lines; `EffectiveABC.lean`, 108 lines)

`radical n` := product of `n.primeFactors` (`ClassicalABC.lean:35`, `EffectiveABC.lean:12`);
rad 0 = 1 is never reached since a, b, c > 0. `({a,b,c} : Set ℕ).Pairwise Nat.Coprime` only
constrains distinct values; the only coprime triple with a = b is (1,1,2), so nothing is lost.
- `abc` (`:46–49`): for every real ε > 0 the set of coprime positive triples with a + b = c
  and rad(abc)^{1+ε} < c is finite; `lt_constant_mul` (`:55–58`): ∃ K ∀ triples
  c < K·rad^{1+ε}; `quality` (`:64–67`): finitely many with log c/log rad(abc) > 1 + ε
  (rad ≥ 2 since c ≥ 2, so the logarithm is positive). Standard; **EXACT.**
- Effective (`EffectiveABC.lean`): η(δ) = δ/(1+2δ); wittLength = 2^{⌈64000/η⌉};
  digitCount = 2^{wittLength^50}; heightThreshold = 2^{digitCount^3}; cutoff(δ) =
  3^{heightThreshold} (`:19–31`). `explicit_abc_bound` (`:67–70`): for every real δ > 0 and
  coprime a + b = c, c ≤ cutoff(δ)·rad(abc)^{1+δ}. `log_radical_bound` (`:59–64`),
  `strict_cutoff` (`:73–76`: every triple with c ≥ cutoff has c/rad^{1+δ} < 2^{−δ}, the ratio
  of (1,1,2)), `optimal_multiplier` (`:79–82`: the least valid K is the maximum of the ratio
  over the finite set below the cutoff), and two primitive-recursion statements (`:86–104`).
  This is what `docs/383.md:64` says: an explicit, computable K_ε, not a small one. It is not
  the "c < rad²" conjecture. Numerical check (`dec-intake/tools/abc_check.py`): the top known
  triples (2 + 3¹⁰·109 = 23⁵, quality 1.6299; 11² + 3²5⁶7³ = 2²¹·23, 1.6260; 19·1307 +
  7·29²·31⁸ = 2⁸3²²5⁴, 1.6235; and others) have c/rad^{1.01} between 1 and 9·10⁵, while
  log₂log₂log₂log₂ cutoff(δ) ≈ 50⌈64000/η⌉ — about 3.3·10⁸ at δ = 0.01 and 9.6·10⁶ at δ = 1.
  Every triple anyone can write down has c far below the cutoff, where `explicit_abc_bound`
  holds trivially (rad ≥ 1) and `log_radical_bound` and `strict_cutoff` say nothing. The Lean
  statement therefore cannot be refuted numerically, and it is not a numerically useful
  bound; its content is entirely above the cutoff. **EXACT to the claim as scoped.**

### 2.5 Odd zeta values (`HoffmanBasis.lean`, 68 lines)

`algebraicIndependent_pi_oddZeta` (`:56–59`): the family indexed by `Option ℕ`, none ↦ π,
some n ↦ `riemannZeta (2n+3)`, is algebraically independent over `algebraicClosure ℚ ℂ` (the
algebraic numbers in ℂ). Mathlib's `riemannZeta` at integers ≥ 2 is the series value. This is
"π, ζ(3), ζ(5), … algebraically independent", over Q̄, which implies the version over ℚ.
**EXACT.** The Hoffman-basis statements (`:10–50, 62–66`) were also read: MZVs are summed
over strictly increasing indices with the last exponent ≥ 2 (consistent with that ordering),
the empty word gives 1, and the dimension clause is Zagier's formula d_n = [tⁿ]1/(1−t²−t³);
consistent.

### 2.6 Leopoldt and Gross–Kuz'min (`PadicLogarithms.lean`, 107 lines)

The p-adic logarithm is a project definition (`:11–20`): `IsLog p f` := f(0) = 0,
f(xy) = f(x) + f(y) for x, y ≠ 0, f(p) = 0, and f(1+x) = Σ (−1)ⁿxⁿ⁺¹/(n+1) for ‖x‖ < 1;
`log := Classical.epsilon (IsLog p)`. An `epsilon` is a vacuity risk only if the predicate is
empty or not unique. Auditor's argument: such an f is a homomorphism ℂ_p^× → (ℂ_p, +), fixed on
1 + 𝔪 by the series, zero on roots of unity (torsion into a torsion-free group), zero on all
roots of p (because f(p) = 0 and char 0); every x ∈ ℂ_p^× has a power xᴺ = p^m·ζ·u with
u ∈ 1 + 𝔪, so f is unique, and Iwasawa's logarithm satisfies all four clauses. So `log` is
Iwasawa's log_p with log_p p = 0, as the README says.
- `leopoldt` (`:79–84`): for every number field F (in `Type`), every prime p and every system
  ε of fundamental units (images form a ℤ-basis of units mod torsion), the matrix
  (log_p σ(εᵢ))_{σ : F →ₐ ℂ_p, i} has rank `Units.rank F` = r₁ + r₂ − 1 over ℂ_p. That is the
  standard formulation (non-vanishing of the p-adic regulator). **EXACT.**
- `grossKuzmin_localNormLog` (`:93–104`): for x : (primes v | p) → ℚ_p, x lies in the ℚ_p-span
  of the vectors (log_p N_{F_v/ℚ_p}(u))_v, u ranging over the units of 𝒪_F[1/p], iff
  Σ_v x_v = 0. The local log-norm is written as Σ over embeddings σ : F → ℂ_p inducing v of
  log_p σ(u), pulled back to ℚ_p by an `epsilon` (it does lie in ℚ_p). The inclusion "⊆" is
  the product formula with log_p p = 0; the content is that the image spans the hyperplane,
  i.e. has rank s − 1, which is the Gross–Kuz'min conjecture in Jaulent's logarithmic form
  (equivalently, finiteness of the logarithmic class group). **EXACT by the auditor's reading;
  a specialist should confirm this is the intended equivalent.**

### 2.7 Vojta and strong Bombieri–Lang (`TruncatedVojta.lean`, 425 lines)

The file builds its own algebraic geometry on Mathlib schemes: `Projective`, `IsLine`,
`tensor`, `Ample`, `Big`, normal crossings (`Crossing`, `HasNormalCrossings`), `Canonical` via
a universal-property Kähler sheaf and exterior power, `logCanonicalBundle :=
Classical.epsilon IsLogCanonicalBundle` (`:139–148`), counting models, truncated counting
function `count` (each good prime of F whose reduction meets D counted once, divided by
[F:ℚ]; `:192–204`), metrised models and `Weil L h` := h is within O(1) of a model-plus-
Hermitian-metric height (`:206–275`). Theorem A (`:281–291`): for X smooth proper integral
over a number field K, D with normal crossings, A a big line bundle, r ≥ 1, ε > 0: there is a
proper closed Z ⊇ D such that for all Weil heights h_{K+D}, h_A there is C with
h_{K+D}(x) ≤ d(F) + N^{(1)}_D(x) + ε h_A(x) + C for x ∉ Z of degree ≤ r, d(F) = log|disc F|/[F:ℚ].
This is the shape of Vojta's truncated ("more general abc") conjecture with the discriminant
coefficient 1, matching `docs/383.md:66`. The difference from d_K(P) = d(F) − log|disc K|/[K:ℚ]
is a constant.

Vacuity: the conclusion is gated on `Weil (logCanonicalBundle π D) h`; if the `epsilon` or
`Weil` were uninhabited, Theorem A would be empty. The solution environment does prove
inhabitation, outside the comparator's theorem list: `geometric_and_arithmetic_setup : Setup`
(`Vojta/Main.lean:20–39`), whose `LogFacts.canonical` asserts that `logCanonicalBundle π D` is a
line bundle satisfying `IsLogCanonicalBundle` when D has normal crossings, and whose
`WeilFacts.height` asserts `∃ f, Weil L f` for every line bundle (`Vojta/Statements.lean:440–450,
486–498`). So that direction of vacuity is excluded by a statement in the same module (not
built, axioms not checked). Not excluded: that `Ample`, `Big`, `Canonical` and `GeneralType`
are the standard notions. Strong Bombieri–Lang (`:405–423`) hypothesises `Pair π D`
(geometric log general type via a resolution and a big log canonical bundle, `:310–327`) and
concludes finiteness of K'-points and of integral sections outside E, the image of D ∪ the
union of positive-dimensional subvarieties not of general type. If `GeneralType` could never
hold, the hypothesis would be unsatisfiable and the theorem vacuous; no lemma exhibiting a
variety of general type (e.g. a genus-2 curve) in this sense was looked for or found.
**UNDECIDED** at this pass: needs either a specialist reading of the ~280 lines of definitions
or a positive control (prove `GeneralType` for one curve against the challenge's definitions).

### 2.8 Effective Zilber–Pink (`EffectiveZilberPink.lean`, 1,022 lines)

`computable_degree_bound` (`:996–1004`): for S with special-subvariety predicate satisfying
`Mixed S special` (S embeds as an open-closed union of components of some `System`'s variety,
with `special` = images of connected components of sub-data under Hecke translates,
`:909–910, 928–931`), `special` satisfies `SpecialSpec` and for every projective immersion j
there is a computable F such that every irreducible locally closed Y of degree ≤ d has finitely
many optimal subvarieties (`Optimal`, Habegger–Pila's notion via defect, `:643–655`) whose
degrees sum to ≤ F(d). Finiteness of optimal subvarieties implies Zilber–Pink
(Habegger–Pila), so this is a strong claim, consistent with the README. `computable_optimal_listing`
(`:1008–1019`) is the algorithmic version over Q̄. The hypotheses rest on a from-scratch model:
Pink data (`Datum`, `:752–771`), adelic points, a `System` giving an algebraic `Space` for every
datum and level with holomorphic projections and Hecke maps (`:848–889`). If `Mixed S special`
is uninhabitable, both theorems are vacuous; if `System` admits degenerate inhabitants, `special`
could be a non-standard predicate. Neither was ruled out here. **UNDECIDED.**

### 2.9 Mumford–Tate

No comparator statement; `docs/382.md:24` excludes it. 1,484 `.lean` files exist under
`OAI/NumberTheory/Transcendence/MumfordTate/`; none was read. BARE: nothing in this pass
supports the README claim.

## 3. Closures and trust surface

`closure2.py` from the 9/4 audit, run per solution module (`dec-intake/closures/<key>.txt`).
Every closure imports only `Mathlib` and `Lean` core modules; none of the monorepo's ~30
third-party Lake packages is in any closure, so each could be sliced and built in isolation as
the 9/4 slice was. Overlap with the audited 9/4 closure (`mm-intake/CLOSURE-MODULES.txt`):
**zero modules** for every headline. ERH ∩ abc = 243 modules (shared `Transcendence` layer);
PadicLogarithms is inside the Schanuel closure (291 of 293); Schanuel is inside the Zilber–Pink
closure (all but 1). Core `Lean.*` imports (meta-level code) occur in every closure: 1–3
modules for abc, ERH, PadicLogarithms, Vojta; 12–14 for EffectiveVojta, the Schanuel family
and Zilber–Pink.

Scan (`dec-intake/tools/scan.py`, comment- and string-stripped, word-bounded; hits in
`dec-intake/scan/<key>.txt`): **zero `sorry`, `axiom`, `native_decide`, `unsafe`,
`implemented_by`, `extern`, `#eval` in every closure.** Other hits:

| closure | `opaque` | `syntax`/`elab`/`macro` sites | `initialize` | `run_cmd` | `decide +kernel` | `set_option` |
|---|---|---|---|---|---|---|
| ERH (1,081) | 1 | 9 | 0 | 0 | 0 | 38 |
| abc (507) | 2 | 2 | 0 | 0 | 0 | 28 |
| eff. abc (569) | 2 | 6 | 0 | 0 | 0 | 27 |
| PadicLog (293) | 1 | 6 | 0 | 0 | 0 | 34 |
| odd zeta (705) | 1 | 6 | 0 | 0 | 0 | 54 |
| Vojta (1,266) | 2 | 3 | 0 | 0 | 0 | 81 |
| Schanuel (5,984) | 8 | 99 | 6 | 0 | 27 | 512 |
| p-adic Schanuel (6,305) | 8 | 99 | 6 | 0 | 27 | 513 |
| EffectiveVojta (1,328) | 2 | 92 | 3 | 1 | 0 | 99 |
| Zilber–Pink (13,808) | 12 | 400 | 11 | 0 | 27 | 642 |

Sites read: the two `opaque`s are value-carrying (`ABC/Witt/Vec.lean:45`, a ring structure
with its proof; `Transcendence/Tensor/Diagonal/BoundCore.lean:37`, a monomial evaluator
hidden from defeq), not axioms. The tactic sites in the small closures are a `diag_bound`
elaborator that builds an inequality proof for the kernel (`Tensor/Diagonal/Bound.lean:394–420`),
`scl`/`genericPoint` tactics, `compare_logs` (`ExtendedRiemannHypothesis/Primes/Round/Numerics.lean:49`)
and `pulse_bound` (`Resonance/Geometry/Tactic.lean:23–34`), macros over standard tactics. The
one `run_cmd` is in the EffectiveVojta solution module itself:
`run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}`
(`EffectiveVojta/SolverTheorems.lean:48`), which clears the auxiliary-lemma cache (presumably so
generated names match the challenge); it adds no declaration, but it is environment
manipulation in a comparator solution module and should be noted when that closure is built.
ERH's `set_option`s: 16 `exponentiation.threshold`, 11 `maxHeartbeats`, 6
`backward.isDefEq.respectTransparency(.types)`, 4 `autoImplicit`, 1 `synthInstance.maxHeartbeats`.

## 4. Ranking and recommendation

- EXACT: RH, GRH, ERH (with the continuation correctly quantified and inhabited), classical
  abc (three forms), Schanuel, p-adic Schanuel, π and odd zeta values over Q̄, Leopoldt.
- EXACT by reading, flag for a specialist: Gross–Kuz'min (an equivalent form).
- EXACT to its scope but weaker than the English suggests: "explicit abc bound", whose
  constant is a tower 3^{2^{2^{3·2^{50⌈64000/η⌉}}}}; it says nothing about any triple below the
  cutoff.
- UNDECIDED: Vojta, strong Bombieri–Lang, effective Zilber–Pink (in-file foundations; vacuity
  of `GeneralType`/`Mixed` not excluded).
- NOT FORMALISED: Mumford–Tate; also the uniform genus-and-field bound for curves and
  Tarski's decidability claimed in `CONTENTS.md`.

**Recommendation: build the ERH closure first.** It carries the largest claim (RH, GRH and
ERH in one solution module), its statement is exact against Mathlib, and its closure is
1,081 modules / 199,784 lines over Mathlib only: fewer lines than the 9/4 slice (257,771) that
built here in about 50 minutes on 4 cores, so roughly 1.5–2 h is expected (lesson 14: ≈0.8 GB
of project `.olean` plus Mathlib's). PadicLogarithms (293 modules, Leopoldt and Gross–Kuz'min)
is the cheap second. Commands (not run):

```bash
S=/tmp/claude-0/-home-user-SafeVerifyAgent/6f6a4549-468b-59ec-896e-73bdf5d26a96/scratchpad/dec/erh-slice; mkdir -p $S && cd $S
python3 -I /home/user/SafeVerifyAgent/audits/dec-intake/tools/closure2.py /home/user/openai/math/lean \
  OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
# copy each path in closure_files.txt under $S keeping OAI/... layout, plus
# ComparatorChallenges/ExtendedRiemannHypothesis.lean; then
cp /home/user/SafeVerifyAgent/audits/mm-intake/tools/slice-lakefile.toml lakefile.toml
echo 'leanprover/lean4:v4.34.1' > lean-toolchain
lake update && lake exe cache get && LEAN_NUM_THREADS=1 lake build OAI ComparatorChallenges
cat > ax.lean <<'EOF'
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
EOF
lake env lean ax.lean
# then mm-intake/tools/dump.lean.tpl against the solution and the challenge module, normalise
# hygienic names, diff (statement equality, as in the 9/4 audit); then leanchecker with
# LEAN_NUM_THREADS=1 per batch, and an external kernel on a lean4export of the three theorems.
```

## 5. Plain-language summary

For the number-theoretic headlines the Lean statements say what the papers say. The Riemann
hypothesis is Mathlib's own definition. The extended Riemann hypothesis is stated carefully
around a gap in Mathlib: Mathlib's Dedekind zeta function is only the Dirichlet series and is
0 by convention inside the critical strip, so the challenge quantifies over all analytic
continuations instead, and the proof's own environment constructs one, so the statement is not
empty. Schanuel, p-adic Schanuel, odd zeta values, Leopoldt and abc are the standard
statements. The "explicit" abc constant is real but astronomically large (a tower of
exponentials), so it is a theorem about triples nobody will ever see, not a usable bound. For
Vojta, Bombieri–Lang and Zilber–Pink the challenge files build their own algebraic geometry
and Shimura-variety theory in hundreds of lines; whether those definitions mean the standard
objects, and whether their hypotheses can ever hold, was not settled here. Mumford–Tate has no
Lean statement. None of this says any proof is correct: nothing was compiled, no axioms were
printed and no kernel checked anything. The closures are free of `sorry`, `axiom` and
`native_decide` and need no third-party packages, so the next step, building the ERH closure
and printing its axioms, is practical.
