# openai/math — claimed Lean proof that the matrix multiplication exponent is 9/4

Status: **no defect found; statement EXACT; the headline's import closure built here with
clean axioms and replayed by `leanchecker`, 2026-12-13.** What did not run is stated first:
no externally developed kernel (nanoda, con-leche, con-ron) saw the proof; `leanchecker`
shares Lean's own kernel, so its pass is a check on the stored environment, not an
independent implementation; the comparator itself was
not run (its two checks, statement equality and permitted axioms, were reproduced by hand);
the repository's own `lakefile.lean` was not executed. The mathematics was read at the top
of the route and at the places an error was most likely, not checked: of about 258,000
lines roughly 10% were read line by line. The claim is far beyond the published state of
the art in both directions and has not been reviewed by a specialist.

Artifact: `github.com/openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`
(2026-12-12), preprint directory
`preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026`, whose
README links `lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean` and the scope note
`lean/docs/107.md`. The repository is a monorepo: 211,642 `.lean` files, 37.9 M lines,
about 780 preprints, 40 Lake dependencies. Lean `v4.34.1`; Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, which carries the upstream tag `v4.34.1`.
Authorship: "OpenAI"; the papers and Lean are presented as machine-produced. PAIRED in
form, BARE in substance: a comparator challenge (`ComparatorChallenges/MatrixExponent.lean`
and `.json`) exists but is by the same author as the proof. Intake: `mm-intake/`.

## 1. The claim

`square_exponent (F) [Field F] : formalOmega F 1 1 1 = 9/4`, with `dual_exponent`
(`formalAlpha F = 1/2`) and `rectangular_exponent` (an exact formula for every real weight
triple). In words: over every field, the total arithmetic-circuit exponent of n × n matrix
multiplication is exactly 9/4. This asserts both an upper bound well below the best
published one (ω < 2.3713) and a superquadratic lower bound on general arithmetic circuits
for matrix multiplication, which would be the first superlinear lower bound of its kind.

## 2. Verdict by rung

| rung | result |
|---|---|
| statement | EXACT. Read line by line (`ComparatorChallenges/MatrixExponent.lean`, 136 lines over `import Mathlib`): straight-line programs with free constants and inputs, unit-cost `add`/`sub`/`mul`; correctness as equality in `MvPolynomial` with Σ_j X_{ij}X_{jk}; `FormalAdmissibleExponent τ` := ∀ ε > 0 ∃ C > 0 ∀ N ≥ 1 ∃ a correct program for the ⌈N^{w31}⌉ × ⌈N^{w12}⌉ × ⌈N^{w23}⌉ format of cost ≤ C·N^{τ+ε}; `formalOmega` := `sInf` of admissible τ. No clause weakened; the `sInf` set is non-empty (naive algorithm) and bounded below, so no junk value can produce 9/4. Division-free model: weaker than the paper's for the lower bound, which is the safe direction. |
| statement equality | the 39 project constants reachable from the three theorem types were dumped from the solution environment and from the challenge environment (`tools/dump.lean.tpl`); after normalising module-specific hygienic binder names the two dumps are byte-identical, as are the three theorem types. `definition_names` in the comparator config is empty, so no definition is a hole. |
| trust surface | closure of the headline: 592 project modules, 257,771 lines, importing Mathlib only. Zero `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `run_cmd`, `#eval`, `initialize`, `elab`, `macro`, `syntax`, `simproc`. 18 `set_option` (17 `maxHeartbeats`, one `exponentiation.threshold 300`, two `linter.auxLemma false`). 1,526 `notation`, 62 `attribute`, 5 local instances, 42 `inductive`. |
| supply chain | Mathlib pin is an upstream tag; the nine packages Lake resolved for Mathlib equal the repository manifest's revisions. The other 31 dependencies of the monorepo are not in the closure and were not fetched. |
| build | the 592 closure files and the challenge file were copied into an isolated project with a minimal `lakefile.toml` (Mathlib at the pinned commit, `autoImplicit false`) and built with `lake build`: 9,518 jobs, 0 errors, about 50 minutes on 4 cores. SHA-256 of every file built: `mm-intake/SLICE-SHA256.txt`. |
| axioms | `#print axioms` on `square_exponent`, `dual_exponent`, `rectangular_exponent`, `MatrixExponent.omega_eq`: `[propext, Classical.choice, Quot.sound]` each (`mm-intake/AXIOMS.txt`). |
| `leanchecker` | all 592 project modules replayed in 20 batches, every batch exit 0 (`mm-intake/LEANCHECKER.txt`). One all-at-once run and nine batches were first killed for lack of memory (exit 137); the cause was the checker's parallel replay (13 GB), and each passes with `LEAN_NUM_THREADS=1` (peak 3.2 GB). Exit 137 was treated as no verdict (playbook lesson 21). Mathlib's modules were not replayed. |
| export | `lean4export` 3.1.0 (tag v4.34.0, built against v4.34.1) of the three theorems with dependencies: 1.21 GB NDJSON, SHA-256 `90444ef2…8b5f44`; it contains exactly 3 `axiom` records, 68,852 `thm`, 22,258 `def`, 1,517 `inductive`, 39 `opaque`. Not replayed by an external kernel here. |
| argument | route mapped; both load-bearing new results read to a mechanism and tested numerically against known facts; no contradiction found (§4). |

## 3. What the papers claim versus what the Lean proves

From `mm-intake/argument/PAPERS.md`. The linked paper proves the lower bound only, by
contradiction with a "list distinctness" volume bound. No manuscript in the scope note
proves ω ≤ 9/4 in its own text; an earlier preprint claims it over ℂ; "over every field" is
credited to outside preprints. The Lean headline is stronger than any manuscript: exact
α = 1/2 (the paper has 1/2 ≤ α ≤ 2/3) and an exact rectangular formula that appears in no
manuscript. The paper therefore cannot serve as the reference for the Lean; the reading
below is from the Lean alone. The claim contradicts no published theorem: the formula is
subadditive and monotone on 2·10⁶ random pairs (`tools/convex.py`), never above a published
upper bound nor below a published lower bound, and no explicit identity in the literature
gives an exponent below 2.25.

Two further alignment points. (i) Companion paper. The Lean proof does not depend on the
companion "Euclidean geometry in the asymptotic spectrum of tensors": that paper's own
formalisation, `OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean`, is not among the 592
closure modules, and the geometric content the lower bound needs (spectral distances on
EPR-graph tensors, Busemann convexity, the six-site identity) is proved inside the closure
under `MatrixExponent/Spectral/`. The written 9/4 paper does lean on the companion for tools
stated without proof. (ii) Division. The comparator-checked headline is for division-free
programs. The closure also proves `MatrixExponent.omega_eq : omega F = 9/4` for a
rational-function model with a division gate (`MatrixExponent/RationalCircuits.lean`,
definitions read; same three axioms), on the route to the headline. The paper's per-n
statements (at least ⌈n^{9/4}/2⌉ nonscalar multiplication or division gates at every n ≥ 2;
border rank ≥ n^{9/4}) were not found in the top-level files of the closure; the Lean
theorems are asymptotic exponents counting all gates. Not all 592 modules were searched for
them.

## 4. The argument, as read from the Lean

Nodes in `mm-intake/argument/`; each cites only `file:line` that was read.

- **Bridge** (ROOT). `formalOmega` and a rational-circuit exponent `MatrixExponent.omega`
  are both tied to tensor rank: rank ≤ 2·cost, and recursion from a rank decomposition with
  padding to every N. Reduction to prime fields; ω depends only on the characteristic, both
  inequalities proved.
- **Upper bound** (UPPER). Strassen's comparison theorem plus one new inequality valid for
  every point of the asymptotic spectrum, `character_bound`:
  4(pX·BC + pY·AC + pZ·AB) ≤ (A+B+C)²; at A = B = C = 1 it gives ω ≤ 9/4. Proved from a
  "charged separation" degeneration, a shared-tag inequality
  f(shared A) ≥ (Σ f(A_i)^{1/pX})^{pX}, two toric degenerations of the polynomial
  multiplication tensor, and a growth lemma. Tests (reader's scripts, `numtest/`): the
  inequality and each ingredient hold at gauge points and quantum functionals; the three
  explicit degenerations pass brute-force checks over F_p for small parameters.
- **Lower bound** (ROOT, HARD). ω ≥ 9/4 is equivalent to a spectral point at
  (3/8, 3/8, 3/8), obtained by a dichotomy and a contradiction with `Tagged.Hard`: there
  exist σ > 0, w₀ such that for w ≥ w₀ every exact tensor network (tables with ≤ 3
  bit-valued legs, arbitrary entries in a finite field, contraction summing over internal
  bits) computing the tagged-permutation indicator on n = 3w·2^w bits has ≥ 2^w·w·w^σ
  vertices. By the reader's inference the model simulates fan-in-2 Boolean circuits with
  constant overhead, so this would be an Ω(n·(log n)^σ) circuit lower bound for an explicit
  function in P; it is below the O(n log n) sorting-network upper bound, so not refuted.
- **How Hard is proved** (HARD, COMPILE, SUMCOST). A hierarchy by diagonalisation against
  non-uniform networks (a closed network holding many copies of the adversary so each
  processor needs a small share of its description), and a speed-up "if Hard fails every
  network compresses by w^{−α} over many copies". The speed-up is network coding across
  copies: an exact "six-site identity" writes a power of two EPR pairs as a sum, with a
  number of terms fixed independently of the multiplicity, of local images of an 8-edge EPR
  graph with fewer wire units than routing. The selector for the sum is a hidden variable
  whose width is charged; the accounting closes with the Lean's constants. The hierarchy and
  the speed-up concern the same model, cost and parameter window.
- **The one new spectral claim under both** (SPLITS). Every spectral distance
  d(i,j) = log φ(EPR_ij) on multi-party EPR-graph tensors is Busemann convex with unique
  midpoints; proved from explicit restrictions (triangle inequality by routing, a fermionic
  anticommutation identity over ℤ, a catalytic convexity restriction) and Strassen's
  theorem. Tested on all 31 cut semimetrics of six sites and 102 quantum-functional star
  metrics: no violation (these metrics have degenerate geodesics). The cut constraints of
  the six-site identity are all met, and only because it is a sum. Auditor's own remark: in
  dimension 2 the Schouten identity ε_AB ε_CD = ε_AC ε_BD − ε_AD ε_BC is an exact two-term
  instance of such an identity at half the routing cost, so the phenomenon is real.

- **The dichotomy** (DICHOTOMY). `SharedPrice`: if a spectral point extends to one more
  party within given prices for each parameter value separately (outside a finite set), one
  extension works for all values. If it fails, a valued lift and a tripod construction with a
  strong minimum principle give D = D_* = Σa − (Σ1/a)⁻¹ everywhere, hence the contact point
  (D_*(1,1,1) = 8/3, 6/(8/3) = 9/4) and a whole surface of spectral points that yields the
  rectangular formula and α = 1/2; this branch uses the upper-bound inequality twice. If it
  holds, sorting with exponent p < 2 follows in the same network model as `Tagged.Hard`, and
  compression "for every η" contradicts Hard; the reader found no quantifier mismatch (p
  never meets σ). Transfer between fields goes from any field down to some F_p by residue
  specialisation, the direction that needs no equality across characteristics.

Escalations raised by readers and their state: E1 (lower bound rests on an unpublished
circuit-type lower bound) open as a claim, not refuted; E2 (upper bound rests on a new
universal spectral inequality) open as a claim, tested; E3/E4 (the Busemann-convexity claim)
tested against all known spectral points, proof read, open for an expert. No reader found a
statement of the Lean that contradicts a known fact.

## 4a. Big integers and kernel arithmetic

Essentially none. Longest literal in the closure source: 11 digits (20000000000); 94
seven-digit-or-longer constants, all slack constants in symbolic bounds. No primality or
factorisation certificates, no modular-power chains, no numeric tables; factorials and
binomials occur only symbolically. No `native_decide`, no `decide +kernel`; the `decide`
calls on numerals that were looked at are of the kind `4 ≤ 10000000`. Two explicit large
powers: `2 ^ 100` inside a real inequality proved by `linarith` and never evaluated
(`Rectangle/Folding/Swap.lean:198`), and `((4 * 5) ^ 300 : ℕ)`, a 391-digit radix parameter
(`Sphere/Price/Run.lean:514`) under the closure's only `set_option exponentiation.threshold
300`, so the elaborator evaluates that power once; whether the kernel also reduces it was
not traced. In the 1.21 GB export (91,110 declarations including Mathlib dependencies)
there are 2,473 `natVal` literals, the longest 39 digits; 20^300 is not among them. The
kernel exposure of this proof is definitional unfolding (1,684 `decide` sites over small
finite types, 1,442 `rfl`-closed theorems), not arithmetic.

## 5. Denominators

| | monorepo | closure of the headline |
|---|---|---|
| `.lean` files | 211,642 | 592 (+1 challenge) |
| lines | 37,857,503 | 257,771 |
| built here | — | 593 of 593 |
| scanned mechanically | — | 593 of 593 |
| read line by line | — | statement files in full; about 70 files on the route in whole or part (seven nodes) |
| kernel-exposure markers unexamined | — | 1,684 `decide` sites, 223 bare-`rfl` theorems, 1,219 closing-`rfl`, 94 seven-digit numerals |

Read only at the top level: the dichotomy's two branches. Not read at all: the analytic
lemmas under the tripod (strong minimum principle, `one_rate`), the sorting-network and routing layers, the universal processor
(≈ 10k lines), most of the compilation chain's proof bodies, the in-tree asymptotic-spectrum
theory beneath `strictComparison`.

## 6. Instrument notes

- `scan_kernel_risk.py` reports 11 `run_cmd` sites that are `import Lean.Elab.Tactic.Omega`
  lines: its marker matches the import. Not fixed in this pass.
- A `while read` loop dropped the last closure file (no trailing newline); the first scans
  ran on 591 files. The file was restored before the build and `scan_repo.py` was rerun on
  all 593.
- The first slice build failed on a glob error in the auditor's own `lakefile.toml`
  (`globs` naming one module makes its imports non-buildable); corrected to `OAI.+`.
- Building and running nanoda was blocked by the session's permission policy; no external
  kernel ran.
- Auditor: one Claude-family agent with subagents of the same family; independence is
  between passes, not between models.

## 7. Reproduce

```bash
git clone --depth 1 https://github.com/openai/math && cd math && git rev-parse HEAD   # 0a7d702b…
python3 -I audits/mm-intake/tools/closure2.py math/lean OAI.LinearAlgebra.SpectralBooks.ExactExponent
# copy closure_files.txt + ComparatorChallenges/MatrixExponent.lean into an empty project with
# audits/mm-intake/tools/slice-lakefile.toml and lean-toolchain = leanprover/lean4:v4.34.1
lake update && lake exe cache get && LEAN_NUM_THREADS=1 lake build OAI ComparatorChallenges
lake env lean audits/mm-intake/tools/axioms.lean
# dump.lean.tpl with IMPORT := the solution module, then the challenge module; normalise
# `<module>.<n>._hygCtx` and diff
```

## 8. Plain-language summary

Is the headline sound? The statement says what the README says, with nothing weakened. Its
entire import closure is small, contains no escape hatch and no metaprogramming, and built
here from source against upstream Mathlib with only the three standard axioms. So if the
theorem is false, the fault is in Lean's kernel or Mathlib, not in a trick in the source
that this audit could find. The proof was not checked by an independently written kernel
here, which is the step that would address a kernel fault directly; the 1.2 GB export is the
input for that. `leanchecker` did replay every project module successfully, but it uses the
same kernel.

Is the mathematics believable? Reading found a real argument, not a degenerate one: two new
structural theorems about the asymptotic spectrum of tensors, each derived from explicit
tensor restrictions that pass brute-force and numerical tests, and neither contradicted by
any known spectral point, known upper bound or barrier we could check. That is evidence
against a hidden inconsistency being exploited. It is not confirmation: the conclusions
(ω = 9/4, and a superlinear lower bound for an explicit function in a model that appears to
contain Boolean circuits) would each be among the largest results in the field, 90% of the
proof bodies were not read, and no specialist has looked.

Can an intermediate theorem be reused? `character_bound` and the shared-tag inequality
(upper side), Busemann convexity of spectral distances and the six-site identity (lower
side), and `Tagged.Hard` are on the route, non-vacuous as far as read, and stated in
standard terms; each is unreviewed and should be treated as a lead.
