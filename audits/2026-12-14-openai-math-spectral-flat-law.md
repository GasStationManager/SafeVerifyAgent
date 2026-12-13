# openai/math — the flat diagonal law ("shared bit costs the mean width"), Euclidean geometry in the asymptotic spectrum of tensors

Status: **statement-first pass, no defect found; nothing was built.** What did not run is
stated first: no `lake`, no `lean`, no `#print axioms`, no checker of any kind (the machine's
memory was reserved for another job; this pass is reading and scripts only). The trust
surface below is a source scan, not a compile. The repository's `lean/lakefile.lean` (which
runs `git clone`/patch commands at configuration time) was not executed and no `git` command
was run. The proofs inside the 179-module closure were not read except where named; the
in-tree chains that construct spectral flats (7,242 and 18,768 modules) were read only at
their top statements. Auditor: one Claude-family agent; independence is between passes, not
between models.

Artifact: `github.com/openai/math` at commit `0a7d702` (local read-only clone), preprint
directory `preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`,
whose README (line 11) says: "On a convex Euclidean chart with jointly convex diagonal prices,
the formal development identifies the price of a shared bit with the normalized mean width",
linking `lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L104`. Lean `v4.34.1`;
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` (`lean/lake-manifest.json:4-13`), the same
pin as the 9/4 audit. Scope note: `lean/docs/379.md` ("Euclidean tensor geometry"). Intake:
`flatlaw-intake/`.

**BARE.** No comparator challenge states this result: no file in `ComparatorChallenges/`
(912 files) is named for it, the only challenges mentioning `SpectralBooks` are
`MatrixExponent` and `ArithmeticHierarchy` (namespace reuse), and the comparator table of
`docs/379.md` has no row for Euclidean tensor geometry. The statement rung is the whole first
job, and the reference statement is the paper's Theorem 5.3.

## 1. Verdict by rung

| rung | result |
|---|---|
| intake | import closure of `OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw`: **179 project modules, 27,037 lines**, external roots Mathlib (96 modules) and `Lean.Elab.Tactic.Omega` only (`flatlaw-intake/CLOSURE-MODULES.txt`, `CLOSURE-EXTERNAL.txt`). Top directories: 130 `LinearAlgebra.SpectralBooks`, 36 `Probability.Perceptron` (Gaussian facts used by `AngularWidth`), 10 `LinearAlgebra.MatrixMultiplication`, 2 `Geometry.HyperbolicGroups`, 1 `Analysis.AffineBernstein`. |
| trust surface | `scan_repo.py --sites` on a copy of the 179 files and an independent comment-stripping grep (`tools/grep_markers.py`) agree: **zero** `sorry`, `admit`, `axiom`, `native_decide`, `decide +kernel`, `unsafe`, `implemented_by`, `extern`, `opaque`, `run_cmd`/`run_elab`/`run_meta`, `#eval`, `initialize`, `elab`, `macro`, `syntax`, `simproc`. Listed sites: 2 `set_option linter.auxLemma false` (`MatrixMultiplication/Arithmetic/Programs.lean:122`, `SpectralBooks/FormalCircuit.lean:76`), 6 `local notation` (sphere and sphere-measure abbreviations in `AngularWidth`, `SphereProjections`, `TriangleMeasure`, `WidthSphere`), 6 `attribute [fun_prop]`, 2 `@[reducible] def` (Perceptron cascade shapes), 41 `instance` lines (`SCAN.md`, `MARKERS.tsv`). |
| statement | read in full, unfolded to Mathlib (§2). A conditional theorem: given a spectral placement price system `P` on a CAT(0) space `X` and a map that is isometric on a convex subset of a finite-dimensional Euclidean space, the binary-diagonal price of every nonempty finite configuration in the chart equals its Gaussian mean width. Matches the README sentence exactly and the paper's Theorem 5.3 in substance (§3). |
| hypotheses supplied? | yes, by proved in-tree theorems, outside this closure: CAT(0) of inner product spaces and the joint-convexity hypothesis for every `P` are theorems, so the only real input is a price system with a non-trivial chart. Such systems are claimed by in-tree theorems (`matrix_spectral_plane`, `prime_flats`) whose closures were not audited (§4, F1–F2). |
| junk values | none found in the statement: `meanWidth` = √(2π)·E max_{s∈S}⟨G,s⟩ requires `S.Nonempty`; no division, no `sInf`, no sphere measure in the statement. Checked by hand and by Monte Carlo against segment length and half-perimeter, with a negative control (§4, F4). |
| consistency | the conclusion's own set function (mean width) satisfies every law the Lean assumes for the price (`LAWS-CHECK.txt`, 3,000 exact planar trials and 60 Monte Carlo trials in ℝ³, 0 violations; negative control fires). The theorem concerns one price system with a chart, not all spectral points; cut metrics admit only one-point charts (§4, F3). |
| axioms, build, checkers | **not run** (§7 gives the exact slice build). |

## 2. The statement in full

The linked lines are `SpectralFlatLaw.lean:98-104`, `flatDiagonalLaw_chart`; the file also has
`flatDiagonalLaw_chart_of_submodular` (84-96, the same with submodularity and the triangle
value as extra hypotheses) and `flatDiagonalLaw_isometry` (115-119, the special case C = E).

**Theorem (Lean, `SpectralPlacementPrices.flatDiagonalLaw_chart`).** Let K be any field and
X : Type a metric space. Let P be a *spectral placement price system* over K on X
(`SpectralSpace.lean:48-63`): a real number P.price(T, x) for every finite site tensor T over
K with index set I : Type (`[Fintype I]`) and every placement x : I → X, such that

1. the zero tensor has price 0 (`zero_tensor`); a tensor with all indices at one site has price 0 (`collapsed`);
2. merging indices placed at the same site does not change the price (`group`: price(T, x∘σ) = price(T grouped along σ, x));
3. the binary wire (the two-index diagonal with two labels) on (x₀, x₁) costs dist(x₀, x₁) (`wire`);
4. moving index i by distance dᵢ changes the price by at most Σᵢ dᵢ·log₂(dim of leg i) (`transport`);
5. dist(xᵢ, xⱼ) ≤ price of the all-index binary diagonal at x (`dist_le_diagonal`);
6. for every injective placement x : I ↪ X with |I| ≥ 2 there is a normalised spectral point φ
   (a map from restriction classes of I-tensors to ℝ≥0 that is a semiring homomorphism and
   monotone under restriction, `Spectrum.lean:21-23`, order `SiteTensor/Quotient.lean:30-36`,
   restriction X = (⊗ᵢ Mᵢ)·Y, `Crossing.lean:119-122`) with
   price(T, x) = price(Δ_I(2), x)·log₂ φ(T) for every nonzero T (`normalized`).

Let X be CAT(0) in the CN sense with whole segments: between any x, y there is a constant-speed
segment γ with d(z, γ(t))² ≤ (1−t)d(z,x)² + t·d(z,y)² − t(1−t)d(x,y)²
(`Geometry/HyperbolicGroups/Basic.lean:85-98`). Write seg(x,y,t) for the chosen segment point
(`CATZero.lean:18`). Assume `JointlyConvexDiagonal` (`SpectralFlatLaw.lean:47-50`): for every
nonempty finite I, placements p, q : I → X and t ∈ [0,1],
price(Δ_I(2), i ↦ seg(pᵢ, qᵢ, t)) ≤ (1−t)·price(Δ_I(2), p) + t·price(Δ_I(2), q).

Let E : Type be a finite-dimensional real inner product space with its Borel σ-algebra, C ⊆ E
convex, e : E → X with d(e x, e y) = ‖x − y‖ for x, y ∈ C. Then for every nonempty finite
S ⊆ C,

  δ_P(e(S)) = W(S) := √(2π) · E_{G∼N(0, I_E)} max_{s∈S} ⟨G, s⟩,

where δ_P(A) for a finite set A ⊆ X is the price of the binary diagonal Δ_A(2) placed with one
index at each point of A, and 0 for A = ∅ (`SpectralDiagonal.lean:26-28`), and W is
`meanWidth` (`Width.lean:29-30, 71-72`; `stdGaussian E` is Mathlib's standard Gaussian, taken
at its name, not read here).

How the proof is assembled (read, `SpectralFlatLaw.lean:100-112`): it applies the general
convex-geometry theorem `flatDiagonalLaw` (`FlatLaw.lean:23-55`): *any* set function δ on
finite subsets of E that on a convex C is monotone, intersecting-submodular
(`Increment.lean:31-32`), jointly convex under synchronized convex combinations
(`PatchPrice.lean:26-30`), equal to the distance on pairs and at most half the perimeter on
triples (`EuclideanPrice.lean:24-30`) equals W on finite subsets of C. Four of the five laws
are theorems about every P: monotonicity (`DiagonalMonotonicity.lean:30`), intersecting
submodularity (`IntersectingSubmodularity.lean:30-32`), pairs (`SpectralDiagonal.lean:76`),
triangles (`TriangleSemiperimeter.lean:39-41`). The fifth comes from `JointlyConvexDiagonal`
through `jointlyConvexPriceOn_chart` (56-78), where CAT(0) is used only to identify the chosen
segment point with e of the Euclidean convex combination (`CATZero.eq_segment_of_dist`,
`CATZero.lean:46-55`).

## 3. Against the README, the scope note and the paper

| claim | where | relation to the Lean |
|---|---|---|
| README: "on a convex Euclidean chart with jointly convex diagonal prices … price of a shared bit = normalized mean width" | README.md:11 | **exact**: the hypotheses named are the hypotheses taken; "shared bit" = Δ_S(2). It understates: the joint-convexity hypothesis is itself a theorem in the tree (F1). |
| scope note: "On a finite-dimensional convex Euclidean chart in a CAT(0) space with jointly convex diagonal prices, Lean proves …; for three sites half the perimeter" | docs/379.md, "Euclidean tensor geometry" | exact. Its first sentence, "Lean constructs prices for tensors whose indices lie at sites in Euclidean space of any finite dimension", is not a statement about this closure; see F2. |
| Thm 5.3, Mean width of a shared label (paper.txt:1301; latex l.1620-1625): "Suppose ℝ^D embeds isometrically in a spectral space. For every nonempty finite V ⊆ ℝ^D, δ(V) = W(V)." | §5 | **matches in substance, Lean more general** (any convex chart, any finite-dimensional inner product space). The paper assumes no CAT(0); the Lean's `CATZero X` is removable for a whole flat by pulling P back to E (`SpectralSpace.lean:70-79`, `SpectralDiagonal.lean:95-96`), as `StudentTestFromBook.lean:26-34` does. The auditor's probe stating Thm 5.3 with no extra hypothesis is `flatlaw-intake/tools/Probe-Discharge.lean` (**not elaborated**). The Lean's "spectral space" has two fields the paper derives as lemmas (`transport`, `dist_le_diagonal`) and uses price 0 instead of −∞ for the zero tensor; both affect only which objects qualify, not the diagonal. |
| Thm 1.2, Existence of spectral flats (latex l.272-275; paper.txt:140): "over every field there is a spectral flat of every positive finite dimension" | §1, Parts II–III | **not in this closure.** Elsewhere in the tree: dimension 2 over every field claimed by `matrix_spectral_plane` (`EveryField.lean:66-70`); every dimension over every field of prime characteristic claimed by `prime_flats` (`Hierarchy/PrimeFlats.lean:10-16`) with base change (`Hierarchy/FlatFieldExtension.lean:87-95`). Characteristic 0 in dimension ≥ 3: no unconditional theorem located. None of these was audited. |
| Thm 1.1, Euclidean prices on any real Hilbert space (latex l.137-156) | §1, §6 | **not located.** The scope note says the infinite-dimensional extension is unformalised; the finite-dimensional system of item 1 for one flat is what Thm 5.3 plus a flat gives. Items 2–3 (compatibility across finite sets, isometry invariance, homogeneity) were not searched for. |

The reading-group note (`readinggroup/papers/openai-math-euclidean-tensor-geometry/notes.md`,
"What is formalised in Lean") needs two corrections: joint convexity is not ultimately an input
(F1), and Thm 1.2 is not "not formalised anywhere": the tree contains theorems that claim it in
prime characteristic and, for the plane, over every field (F2), unaudited.

## 4. Findings

**F1. The extra hypotheses are discharged by proved theorems.** Followed by consumers (grep
for `flatDiagonalLaw|JointlyConvexDiagonal|SpectralFlatLaw` over `lean/`,
`flatlaw-intake/CONSUMERS.txt`):
- CAT(0): `innerProductSpace_catZero` (`GridCubeExtension.lean:22-26`, proof read: `lineMap`
  segment, the CN inequality with equality via `euclidean_dist_lineMap_sq`).
- Joint convexity: `jointlyConvexDiagonal_of_raw` (`PlacedDiagonal.lean:78-85`) proves
  `P.JointlyConvexDiagonal hX` for every P and every CAT(0) X from
  `RawDiagonalJointConvexity K` (`PlacedDiagonal.lean:24-33`), which is the theorem
  `SiteTensor.rawDiagonalJointConvexity K` (`BinaryJointConvexity.lean:36-45`, "over every
  field"; proof body read at top level only).
- Composition with all three supplied: `Combinatorics/Sunflower/PlanarInput.lean:25-32`;
  pullback form for an arbitrary P: `StudentTestFromBook.lean:26-34`.
So the effective content is: *every* spectral placement price system that contains an
isometric copy of a finite-dimensional Euclidean space (or a convex piece of one, inside a
CAT(0) ambient) prices the shared bit by mean width. The hypothesis `hjoint` in the
headline is redundant in the tree, not a hidden `sorry`. The supplier slice (headline +
`BinaryJointConvexity` + `GridCubeExtension`) is 380 modules, 50,617 lines, Mathlib plus the
external `FixedPointTheorems.brouwer`; scanned: no `sorry`/`axiom`/trust-surface marker, 5
`set_option` (`SUPPLY.txt`). Not compiled.

**F2. Satisfiability rests on large unaudited chains.** The hypotheses are satisfied trivially
by X = a one-point space with all prices 0 (every field of `SpectralPlacementPrices` holds:
`normalized` is vacuous because no two-element type embeds in a point; auditor's check by
reading the fields, not compiled), but then every chart is a single point and the conclusion is
0 = 0. A non-trivial chart needs a non-trivial price system on a space containing a Euclidean
segment. In the tree these come only from:
- `matrix_spectral_plane F : ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)), ∀ T,
  ConvexOn ℝ univ (P.price T)` (`EveryField.lean:66-70`) ← `exists_jointly_convex_spectral_plane`
  (`FinitePlaneCriterion.lean:33-41`) ← `nonTreeWireMetric_every_field` /
  `allFieldBounds` (`EveryField.lean:46-64`). Closure of its consumer
  `Combinatorics.Sunflower.PlanarInput`: 7,242 modules, 881,636 lines, of which 5,284 are
  `Computability.BorderVNP`; external `Lemmata`, `FixedPointTheorems`. The same
  `allFieldBounds` also yields `3/√2 ≤ formalOmega F 1 1 1` (`EveryField.lean:83-85`), a
  superquadratic lower bound on ω.
- `prime_flats : UnboundedPrimeFieldFlats` (`Hierarchy/PrimeFlats.lean:10-16`), which
  discharges the `hosts` variable of `Hierarchy/PaperBoundsFromPurchasedHosts.lean:12-17`
  with `c.produces_original_hosts` (not read). Closure: 18,768 modules, 2,117,412 lines. The
  same file derives `1097/500 < formalOmega F 1 1 1` (lines 31-35).

Verdict on (b): **not vacuous by construction** — every hypothesis has an in-tree supplier,
and the in-tree consumers (Sunflower `exists_planar_point`, FiniteFourier
`batchedFourierComplexity` via `BatchedTheorem.lean:99-100` and
`RadialPlaneLaws.lean:47-51`, Hierarchy `diagonal_eq_meanWidth` via
`Hierarchy/BallWidth.lean:19-37` and `Hierarchy/Flat.lean:33-35`, `GridCubeExtension.lean:41-51`,
`SpectralBookOutward`, `Book/BookTangentMarginal`) apply it with supplied hypotheses. But
whether it is non-vacuous for any chart larger than a point is exactly whether those two
chains are sound, and each of them carries claims far beyond the literature. This audit
did not check them; until they are checked, the theorem's practical reach is "if a spectral
flat exists".

**F3. Consistency in principle.** The theorem is about one price system P (one compatible
family of spectral points on the finite subsets of X) with one chart, not about all spectral
points. A single gauge point (flattening rank across a cut) gives a two-point space; it is not
CAT(0) (no interior segment points) and admits no isometric convex chart beyond a point, so
it neither satisfies the hypotheses non-trivially nor contradicts the conclusion. Conversely,
the conclusion's own set function, mean width, satisfies all five laws the Lean assumes of δ
(monotone, intersecting submodular, jointly convex, pairs = distance, triangles ≤ half
perimeter): `tools/laws_check.py`, 0 violations in 3,000 exact trials in ℝ² (hull half
perimeter) and 60 Monte Carlo trials in ℝ³ with common random numbers; negative control
(diameter², not submodular) caught 46/500. Had mean width violated a law, the headline would
imply that no non-trivial flat exists.

**F4. `meanWidth` is the standard normalised mean width (first intrinsic volume).** By hand:
for S = {a, b}, max(⟨G,a⟩,⟨G,b⟩) = ⟨G,a⟩ + max(0, ⟨G,b−a⟩), so W = √(2π)·‖b−a‖·E[Z₊] =
‖b−a‖. For a planar triangle (or polygon) K, projecting G to its plane leaves a standard 2-d
Gaussian, E h_K(G) = E‖G₂‖ · (1/2π)∫h_K(θ)dθ = √(π/2)·perimeter/(2π), times √(2π) gives
perimeter/2; dimension of E does not matter. Monte Carlo (`MEANWIDTH-CHECK.txt`): segment in
ℝ¹ and ℝ³, 3-4-5 triangle in ℝ² and translated in ℝ³, unit square, singleton — all within
four standard errors of length, half perimeter, 0; negative control without √(2π) fails.
Junk-value traps: none in the statement. `S.Nonempty` is a required argument; the support
function is `sup'` over a nonempty set; integrability is proved (`Width.lean:74-82`); no
division, no `sInf`; dim E = 0 forces S = {0} and W = 0 correctly; the sphere measure
`Measure.toSphere volume` appears only inside proofs (`AngularWidth`, `WidthSphere`), where a
junk value would have to survive the kernel to matter.

**F5. Minor encoding notes, no effect on the headline.** `X : Type` and index types in
`Type 0` (universe-restricted); the chosen CAT(0) segment is `Classical.choose`, harmless
because CAT(0) segments are unique (`CATZero.eq_segment_of_dist`); `P.diagonal` of a set is
defined through `S.equivFin`, and `price_binaryDiagonal_eq` (`SpectralDiagonal.lean:51-69`)
shows it depends only on the occupied set.

## 5. Relation to the 9/4 audit

20 of the 179 modules are among the 592 of `mm-intake/CLOSURE-MODULES.txt`
(`flatlaw-intake/SHARED-WITH-MM.txt`, 2,549 lines): the arithmetic-circuit and tensor basics
(`MatrixMultiplication.{Model, Arithmetic.*, ComplexArithmetic.Complexity, Polynomial.ExpressionFamily, Tensor.*}`,
`SpectralBooks.{ArithmeticExponent, Asymptotic, Circuit, Flattening, FormalCircuit, MatrixMinors, Rank, RankLimit, Scaling, Tensor}`).
**159 modules, 24,488 lines, were not covered by that audit** (`NOT-IN-MM.txt`): 120
`LinearAlgebra.SpectralBooks` (the price structure, site tensors, the flat law and its
Gaussian/width machinery), 36 `Probability.Perceptron`, 2 `Geometry.HyperbolicGroups`
(`Basic`, `CATZero`), 1 `Analysis.AffineBernstein.SphereIsometry`. Consistent with the 9/4
report §3(i): neither proof imports the other.

## 6. Denominators

| | monorepo | headline closure | supplier slice (F1) | flat-existence chains (F2) |
|---|---|---|---|---|
| `.lean` files | 211,642 (9/4 report's count, not re-measured) | 179 | 380 | 7,242 / 18,768 |
| lines | 37.9 M | 27,037 | 50,617 | 881,636 / 2,117,412 |
| scanned mechanically | — | 179 | 380 | 0 |
| statement read and unfolded | — | the three headline theorems, every definition they mention down to Mathlib (`stdGaussian` excepted) | supplier statements | top statements only |
| proofs read | — | `SpectralFlatLaw.lean` in full, `FlatLaw.lean` top level, `SpectralDiagonal.lean`, `DiagonalMonotonicity.lean`; the other ~170 not | `PlacedDiagonal.lean`, `innerProductSpace_catZero`, `rawDiagonalJointConvexity` top level | none |
| built / axioms / checkers | — | 0 / not run / not run | 0 | 0 |

## 7. Slice build (feasible; not run)

The closure is small (179 modules, Mathlib only), about 30% of the 9/4 slice that built in
about 50 minutes on 4 cores; budget (lesson 14) ~0.75 MB × 179 ≈ 135 MB of project `.olean`
plus Mathlib's cache — well within a 16 GB machine. The supplier probe needs 380 modules and
the external Brouwer package, which the repository's `lakefile.lean` fetches and patches: vendor
it by hand as the 2026-10-08 report did, never run that lakefile. The flat-existence chains
(F2) are not slice-feasible on one machine without the lesson-14 budget being done first.

```bash
# in a fresh empty directory, with the read-only clone at $M (commit 0a7d702)
python3 -I audits/mm-intake/tools/closure2.py $M/lean OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
mkdir slice && cd slice && echo 'leanprover/lean4:v4.34.1' > lean-toolchain
cp ../audits/flatlaw-intake/tools/slice-lakefile.toml lakefile.toml
while IFS= read -r f || [ -n "$f" ]; do r=${f#$M/lean/}; mkdir -p "$(dirname "$r")"; cp "$f" "$r"; done < ../closure_files.txt
lake update && lake exe cache get && LEAN_NUM_THREADS=1 lake build OAI
lake env lean ../audits/flatlaw-intake/tools/axioms.lean      # expect [propext, Classical.choice, Quot.sound]
# then leanchecker per module batch, and lean4export of flatDiagonalLaw_chart for con-leche / con-ron / nanoda
# supplier probe: add the 380-module closure (+ FixedPointTheorems vendored), copy tools/Probe-Discharge.lean
# to Probe/Discharge.lean, lake build Probe; it prints the probe's axioms
```

## 8. Instrument notes

- `closure_modules.txt` has no trailing newline, so `wc -l` reports 178 for 179 modules (the
  9/4 report's `while read` incident; the copy loop here guards with `|| [ -n "$f" ]` and 179
  files were copied and scanned).
- `meanwidth_mc.py` first used a fixed 3% band and flagged the singleton (true value 0,
  estimate 0.037, s.e. 0.029); replaced by four standard errors. `laws_check.py` first used a
  fixed 0.02 tolerance for Monte Carlo-versus-exact comparisons and flagged 2 pairs in ℝ³ (pure
  sampling noise); replaced by four standard errors for those comparisons only. Both first
  outputs are recorded here, not averaged away.
- A recursive `grep -r` over the 211k-file tree took several minutes; `rg` with `-t lean` is
  the workable tool, and a 20 s search-tool timeout is too short for this monorepo.

## 9. Plain-language summary

Is the headline sound? As far as this pass can say without building it, yes: the 179 files it
depends on contain no escape hatch, no metaprogramming and no axiom, and the statement says
exactly what the README says. It has not been compiled or axiom-checked here; that is the
next step and is cheap (§7).

What does it actually say? "If a system of tensor prices contains a flat piece of Euclidean
space, then on that piece the price of a bit shared among finitely many sites is their
normalised mean width — the length for two sites, half the perimeter for three." The
definition of mean width is the standard one and was checked by hand and numerically. The
two assumptions beyond "a flat piece exists" (CAT(0), joint convexity) are proved elsewhere in
the repository for every price system, so they are not hidden gaps. This is the paper's
Theorem 5.3, not its main results: the existence of flats (Theorem 1.2) and the Hilbert-space
price system (Theorem 1.1) are not in this closure.

Is it non-vacuous? Only as much as the existence of a flat. The repository claims flats
elsewhere — a plane over every field, and every dimension in prime characteristic — through
chains of 7,000 and 19,000 modules that also claim new lower bounds on the matrix
multiplication exponent. Those were not audited. Until they are, read the theorem as a sound
conditional: a correct description of what a Euclidean flat would force, with the question
of whether one exists left open by this audit.
