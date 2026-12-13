# NODE-ROOT: `square_exponent`, `dual_exponent`, `rectangular_exponent`

Paths are relative to `slice/OAI/LinearAlgebra/` unless they start with `ComparatorChallenges/`.
Nothing was compiled. Everything here comes from reading the source. "Lean says" means the source text says it. "I infer" marks my own reading.

---

## 1. Statement

### 1.1 Headline (SpectralBooks/ExactExponent.lean:11-12, 15-27, 50-61)

```lean
theorem square_exponent (F) [Field F] : formalOmega F 1 1 1 = 9/4 :=
  (formalOmega_square_eq_omega F).trans (MatrixExponent.omega_eq F)
theorem dual_exponent (F) [Field F] : formalAlpha F = 1/2
theorem rectangular_exponent (F) [Field F] (a b c : ℝ) : formalOmega F a b c = <sorted formula>
```

### 1.2 The definitions in the statement, and agreement with the challenge file

| challenge object | solution location | agrees? |
|---|---|---|
| `Gate` (constant/input/add/sub/mul) | MatrixMultiplication/Model.lean:11-16 | identical |
| `Gate.cost` (0,0,1,1,1) | Model.lean:22-27 | identical |
| `Program` (snoc list of gates, registers `Fin r`) | Model.lean:41-43 | identical |
| `Program.cost` | Model.lean:54-56 | identical |
| `MatrixInput`, `MatrixAlgorithm`, `MatrixAlgorithm.cost` | Model.lean:60, 68-71, 85 | identical |
| `gatePolynomial`, `registerPolynomial`, `FormalCorrect` | SpectralBooks/FormalCircuit.lean:23-25, 28-30, 39-41 (`variable … [CommRing F]`, line 20) | identical |
| `wireDimension N w = ⌈N^w⌉₊` | SpectralBooks/Scaling.lean:15 | identical |
| `FormalAdmissibleExponent`, `formalOmega` | SpectralBooks/ArithmeticExponent.lean:23-26, 29-30 | identical |
| `dualExponent`, `formalAlpha` | SpectralBooks/Elongated.lean:140-141, DualExponent.lean:14 | identical |

Model.lean also has extras that the challenge lacks: `Gate.eval`, `Program.eval`, `matrixInputs`, `MatrixAlgorithm.eval`, `Correct`, `AdmissibleExponent`, `omega`, `innerSize`, `rectangularOmega` and `complexAlpha` (lines 29-37, 49-52, 62-66, 77-83, 89-110). None of them appears in the headline statement.

**`abbrev eval.match_1 := @cost.match_1` (Model.lean:37).** Lean says it only defines a reducible alias named `Gate.eval.match_1` for the auxiliary matcher `Gate.cost.match_1`. I infer the reason. `cost` is declared before `eval` and both match on the same five constructors, so Lean reuses `cost.match_1` as the matcher for `eval` and never generates the name `eval.match_1`. The alias keeps a name that existed when `eval` was compiled first. The same pattern appears at Arithmetic/Programs.lean:123 and at SpectralBooks/FormalCircuit.lean:75-77, where the source comment reads "Keep the matcher name exported by earlier builds of this module". It cannot change the meaning of `Gate.cost` or of any statement-level definition. At most it adds one constant name that a name-by-name comparator could see. Risk: none for soundness.

**Plain-language statement.** A program is a straight-line arithmetic circuit over a field `F`. Constants and inputs are free; each `+`, `−` and `×` costs 1; there is no division. It computes `N₃₁×N₁₂` by `N₁₂×N₂₃` matrix multiplication *formally*: every output register equals `Σ_j x_{ij} y_{jk}` as a polynomial in `F[x,y]`, which is stronger than agreeing as functions over a finite `F`. Here `N_w = ⌈N^w⌉`. A number `τ` is admissible if for every ε>0 there is a C such that every `N ≥ 1` has such a program of cost at most `C·N^{τ+ε}`. `formalOmega F w12 w23 w31` is the infimum of the admissible τ.

- `square_exponent`: ω(F) = 9/4 for every field.
- `dual_exponent`: sup{t∈[0,1] : formalOmega F 1 1 t = 2} = 1/2. Note that the small dimension t sits on `w31`, the **row** dimension of the left factor, and not on the inner dimension. The solution moves it to the standard position with `Rectangle.cycle` (MatrixExponent/FieldExtension.lean:99), which uses the cyclic symmetry of tensor rank.
- `rectangular_exponent`: put `A,B,C = max(·,0)`, sorted as x ≥ y ≥ z. Then `formalOmega = x + y + max((x+y)z − xy, 0)² / (4xyz)`. On a coordinate plane the ratio `0/0` evaluates to 0, which is the intended value (see Oddities).

---

## 2. Argument (top-down map, following proof terms)

### Level 1: the bridge from formal circuits to the rational-circuit ω

`formalOmega_square_eq_omega` (SpectralBooks/SquareRankModel.lean:43-52) proves `formalOmega F 1 1 1 = MatrixExponent.omega F`.

`MatrixExponent.omega` (MatrixExponent/RationalCircuits.lean:44) is defined as `sInf {s | Admissible F s}`, where `Computes F n m` (line 37) means: starting from constants and the variables inside the fraction field `Frac F[x,y]`, m steps of `+ − × ÷`, each dividing only by a nonzero element (lines 30-35), produce all `n²` entries `Σ_k x_{ik} y_{kj}` (line 27-28). In words, it is the exponent of **formal rational circuits with division**, over F, under the same "∀ε ∃C ∀n" limit as the challenge. It is the standard definition, with no tensor rank and no border rank in it.

Both quantities are tied to ordinary tensor rank R(⟨n,n,n⟩) over F:

- Circuit to rank: `matrixTensor_rank_le_twice_cost` (SpectralBooks/Circuit.lean:153) gives `R(⟨b,c,a⟩) ≤ 2·cost` for a FormalCorrect program, through `…_twice_multiplicationCount` (Circuit.lean:141). This is Strassen's bilinear-rank ≤ 2·(non-scalar multiplications) argument on the degree-(1,1) part of the formal polynomials. It is valid over any field because correctness is a polynomial identity. For the rational model, `omega_lt_iff_rank` (FieldExtension.lean:120) uses `exponent_lt_iff_rank` (FieldExtension.lean:72), which relies on `bilinearize` (Bilinearize.lean:126: a rational circuit of size m gives rank ≤ 2m over `Frac`), on `descend_saving` (FieldExtension.lean:63) and on `Specialization`.
- Rank to circuits, for **every** N: `rpow_formalOmega_le_tensorRank` (SpectralBooks/FormalRecursion.lean:95) gives `n^{formalOmega} ≤ R(⟨n,n,n⟩)`. It goes through `rpow_formalOmega_le_of_block_step` (line 50: recursion `cost(n·m) ≤ R·cost(m) + 6Rn²m²` from a rank-R decomposition, with `square_formal_block_step`) and `squareAdmissible_of_power_costs` (line 27). The second lemma passes from sizes `a^t` to all N by padding (`exists_power_cover`, `P.pad`, cost preserved) at a constant-factor loss `a^{τ+ε}`. The rational side is `omega_lt_of_rank` (RankCriterion.lean:57).
- The two are then compared through asymptotic rank (`asymptoticRank` is the infimum over k of R(T^{⊗(k+1)})^{1/(k+1)}, SpectralBooks/Tensor.lean:59; `tensorRank` is `Nat.find`, Tensor.lean:45). `square_asymptoticRank_eq_rpow_formalOmega` (SquareExponent.lean:75) and `rpow_omega_le_asymptoticRank` (SquareRankModel.lean:28) are evaluated at n=2.

All of this is standard (Strassen 1969/1973, padding, recursion). I read the top-level proofs and they are as described. Both directions are really proved in the text I read, modulo the children listed below.

For the rectangular and dual statements the bridge is `formalOmega_eq_integral` (RectangularCircuitModel.lean:126). It is a cost-exact translation, both ways, between register programs and the set-based division-free model `Integral.Computes` (`program_build`/`read_build`, lines 20-101). Then `Integral.agreement` (Integral/UpperBound.lean:362) proves that the division-free and rational rectangular exponents are equal over a field (through ranks again), and `Integral.exponent_eq` (Integral/RingFormula.lean:8) gives `Integral.exponent = U` from `Rectangle.exponent_eq` over every field (`of_fields`, UpperBound.lean:373, which passes to a residue field of a maximal ideal).

### Level 2: `omega_eq` and `omega_eq_and_rigidity`

MatrixExponent/FieldFormula.lean:8-13:
```
omega_eq_and_rigidity F := contact_of_installations (fun p _ => Rounds.installable (ZMod p)) F
omega_eq F := (omega_eq_and_rigidity F).1
```
`contact_of_installations` (Realization.lean:15-20) feeds `BatchDescent.hard (ZMod p)` and `(Rounds.installable …).reduction` into `contact_of_network_estimates` (Obstruction.lean:19-30). That proof is:

1. `Rectangle.of_prime_fields` (Rectangle.lean:85-96) reduces every field to the prime fields ZMod p. The upper bound `Rectangle.upper` (Rectangle.lean:21) is unconditional. A strict saving below U over F specializes to some F_p by `prime_specialization` (Rectangle.lean:73, through `specializeRank`), and that contradicts the prime-field statement. Then `U 1 1 1 = 9/4`.
2. For a fixed prime p, `contact_of_not_shared` (Valued/Shared.lean:593) states: `¬SharedPrice(AlgebraicClosure F_p) → ω=9/4 ∧ Rigidity`.
3. `¬SharedPrice` is proved by contradiction. SharedPrice gives sorting networks (`Routing.sorting_of_shared_price`, Routing/Dual.lean:319). Sorting plus the arity reduction from Rounds gives `Compression` of distinctness networks (`compresses_of_stages`, Shaving/Network.lean:342). That contradicts `incompatible (seed) (manyList_of_tag (hard p)) shrink.lists` (Iteration.lean:76).

So the real structure is a **dichotomy on the asymptotic spectrum**: either "prices can be shared" (an extension property of spectral points), which yields fast sorting and contradicts an unconditional tensor-network lower bound; or prices cannot be shared, which forces a spectral point at the 9/4 contact.

### Level 3a: the UPPER bound ω ≤ 9/4 (Strassen's spectral duality plus a new inequality on spectral points)

Spine: `Rectangle.upper` (Rectangle.lean:21-29) → `upper_of_diagonal (support K) (diagonal K)` (Rectangle/Rows.lean:383) after `small_field`/`exponent_extension`. Also `MatrixExponent.upper_bound` (UpperBound.lean:44) reads `discrete_bound F 1 1 1` directly.

- **Duality, standard.** `Rectangle.support` (Rectangle/Support.lean:111) states that `exponent F a b c = max` over monotone semiring homs `f : Tensor F (Fin 3) →+* ℝ≥0` (spectral points; `Point`, Rows.lean:435) of `a·d01 + b·d02 + c·d12`, where d_ij come from f (`Prices`, Rows.lean:442). One inequality is `score_le_exponent` (Support.lean:56). The other is `Spectrum.strictComparison` (Spectrum/Comparison.lean:215, Strassen's Vergleichssatz: if f(x) < f(y) at every spectral point then x^r ≤ C·y^r), plus existence of a maximizing point. This is Strassen's asymptotic spectrum duality, and it is standard.
- **Key inequality, new.** `DiscreteBound F` (Coefficients.lean:30) says: for all positive integers A,B,C, `exponent F (AB) (AC) (BC) ≤ (A+B+C)²/4`. At A=B=C=1 this is exactly **ω ≤ 9/4**. `diagonal_of_discrete` (Face/Contact.lean:40) turns it into `dStar(x,y,z) = x+y+z − xyz/(xy+yz+zx) ≤ 1` for every price triple. `upper_of_diagonal` then maximizes the load over that region, and `polar` (Rows.lean:236) yields the closed form U.
- `discrete_bound` (UpperBound.lean:31) → `closed_fulfills` (line 22) → `coeff_discrete character_bound` (Rectangle/CharacterRank.lean:106; Rectangle/Poly.lean:97). For every `Character` f (a monotone semiring hom on restriction classes of tensors over an algebraically closed field `Coeff`, Upper/Tensor/Semiring.lean:229) with exponents pX,pY,pZ ∈ [0,1] defined by f(dotX n) = n^{pX} (Upper/Character/DotsPower.lean:55-79), it claims
  **4(pX·BC + pY·AC + pZ·AB) ≤ (A+B+C)².**
  At A=B=C=1 this reads pX+pY+pZ ≤ 9/4, and `square_value_eq_rpow` gives f(⟨n,n,n⟩) = n^{pX+pY+pZ}.
- How the inequality is proved: `character_bound` applies `weighted_growth` (Rectangle/Weighted.lean:78), a discrete potential/telescoping lemma (`growth`, line 52), to the prices `log f(polynomialTensor(m+1,n+1))` (Upper/PolynomialTensor.lean:24, polynomial multiplication tensor of rank a+b−1). The concavity and row estimates (`concave`, `poly_row`, Poly.lean:29, 46) come from the **shared-tag inequality** `Character.shared_tag_optimized_of_pos` (Upper/Character/Tag.lean:24):
  `(Σ_i f(A_i)^{1/pX})^{pX} ≤ f(shared A)`, where `shared A` tags the branches A_i on legs Y,Z and shares leg X (Upper/Separation.lean:29). It is applied to the "determinant" and "tripling" degeneration families (Upper/TagPolynomialBranches.lean:24-103). The inequality itself comes from `tag_count_fiber` (Upper/Character/TagFinite.lean:52, type-class fibers of tensor powers), `charged_separation_equal` (Upper/Character/ChargedSeparation.lean:46) and `finite_charged_separation` (Upper/Separation.lean:273): 5M copies of `shared A` degenerate, with polynomial degree ≤ (M−1)², to ⊕_h A_h ⊗ ⟨M-pairing⟩. The characteristic is handled by `Fourier.exists_weights` (Fourier.lean:15), which uses a primitive root of order 5M or 5M−1.
- Upper-bound subtrees (file count / lines): Upper 32/5,106; Integral 39/5,591 (contains a parallel copy `Integral/Upper/*` with the same file names; the route via Rectangle/Poly.lean:1-5 imports `MatrixExponent.Upper.*`); TensorSpectrum 27/3,507; Spectrum 4/652; part of Rectangle (49/21,647 shared with the lower side).

**Assessment.** The key inequality is a new universal constraint on the whole asymptotic spectrum (every point has ω-value ≤ 9/4). Together with duality it implies ω ≤ 9/4, far beyond the published 2.371. The heuristic sanity checks I did hold: the support/quantum functional with uniform θ has pX = 2/3 and satisfies it; the flattening points satisfy it with equality structure; U is convex and homogeneous. But the content sits entirely in the shared-tag/charged-separation construction and the two degeneration families. **ESCALATE (E2).**

### Level 3b: the LOWER bound ω ≥ 9/4

`square_iff_contact` (Face/Contact.lean:101) proves `ω = 9/4 ↔ Prices F (3/8,3/8,3/8)`: there is a spectral point with d_ij = 3/4 on all three pairs, i.e. pX = pY = pZ = 3/4. The lower bound is therefore the **existence of a new spectral point with ω-value 9/4**. It is never constructed explicitly. It is obtained by contradiction through the dichotomy above, so the number 9/4 on this side comes from the same U/dStar geometry as the upper side (`symmetric_maximizer`, Face/Contact.lean:74).

- Contact side: `Valued.contact_of_not_shared` (Valued/Shared.lean:573-579, for countable infinite F) works by `by_contra bad`. It builds `SharedPrice` through an uncountable extension E, `sharedPrice_of_disk`, `diskSync_of_collapse` and `Problem.gap_eq_zero` (line 535). The hypothesis `hF : ∀ Y, Leaves F E Y → False` is discharged by `fun _ _ t => bad t.contact`. `Leaves` is a structure (Prices/Motion/Rigidity.lean:91: an atlas, a leaf map K0 E → X, midpoints, a gap identity, leaf tests). `Leaves.contact` (Prices/Motion/Tripod.lean:549) is a **theorem**, not a field: Leaves → `tripod` (line 540) → homogeneous twig atlas → `square_of_limit` / `rigidity_of_limit`. In words: if spectral prices cannot be synchronized, nonconstant "motion" gives three branches on a disk tree, which give contact on a tripod, and the tripod propagates contact to every shape. Subtrees: Valued 7/4,028; Prices 15/8,463; Spectral 12/4,283; Rectangle (Face, Profile, Minimum, Verification, Twig …).
- Sorting side: `sorting_of_shared_price` (Routing/Dual.lean:319) via Radix, Install, Transport, Routing; `Rounds.installable` (Rounds/Installation.lean:32, via `Rounds.installable_of_controller` and `SphereScale.controlled`); `Installable.reduction` (Rounds/Install.lean:157); `compresses_of_stages` (Shaving/Network.lean:342). Subtrees: Routing 25/14,577; Rounds 25/15,010; Sphere 68/47,297; Assembly 69/51,541; Packing 14/10,252; Shaving 4/983; Radix 6/1,730; Install 5/2,581; Transport 3/1,296; Lookup 6/710. I assigned these by import names only; I did not trace which ones are reached.
- Network lower bound: `incompatible` (Iteration.lean:76) combines three properties of `Realizes F w t m` (Network.lean:93): an exact trivalent tensor network for the t-fold product of the 0/1 "list of 2^w records of 2w bits is duplicate-free" function, with m = vertices + exterior bits.
  - `Seed` is the upper bound O(listBits·w²) via Batcher/bitonic sorting (Distinctness.lean:51).
  - `ManyList` is the lower bound m > t·listBits·w^σ (ListBounds.lean:20).
  - `Compression` is the self-improvement that SharedPrice supplies (ListBounds.lean:25).

  Iterating the compression J times contradicts ManyList. `ManyList` comes from `Tagged.manyList_of_tag (hard p)` (Tagged/Reduction.lean:382), and `Tagged.Hard F` (Tagged/Hard.lean:11) states:
  **∃σ>0, eventually in w: every exact `Net` computing `tag F w` has ≥ 2^w·w·w^σ vertices**, where `tag` (Tagged/Tags.lean:108) is the 0/1 indicator that a list of 2^w index-tagged rows is a permutation of `label A = [(i, A_i)]`. Input size ≈ 3w·2^w bits.
  `BatchDescent.hard` (BatchDescent/Hard.lean:17) proves it unconditionally for finite F: `Processor.hard_of_descent (descent (compilation_of_encoded ∘ encoded))`, with `hard_of_resists` (Diagonal/Broadcast.lean:556). `Resists` (Diagonal/Bounds.lean:12) is a diagonalization/hierarchy statement: some network of size N·w^k resists every `Wide` implementation of size C·N·d of its d-fold power. `Descent` (Bounds.lean:23) is a speedup statement: **if ¬Hard**, every network of size M near N can be implemented on d copies at size d·(M·w^{−α} + exterior). Subtrees: BatchDescent 26/17,986; Processor 16/10,165; Diagonal 9/4,531; Protocol 6/4,005; Tagged 7/1,829.

**Assessment, ESCALATE (E1).** `Tagged.Hard` is an unconditional N·(log N)^σ lower bound on exact bounded-arity tensor networks over F_p for an explicit function. I infer, and this is not in the Lean, that a fan-in-2 Boolean circuit of size s becomes a `Net` of size O(s): use copy tables `bit → bit×bit` and gate tables `bit×bit → bit` (arity ≤ 3 is allowed, Network.lean:61), then sum over internal wires; the unique consistent assignment contributes exactly 1. So `Hard` would imply a superlinear general Boolean-circuit lower bound for an explicit function, which is a long-standing open problem. The proof shape is a self-speedup ("easy permutation-checking ⇒ every network compresses by w^{−α}") against a size hierarchy. Both halves need expert reading.

### Level 3c: dual and rectangular

`dual_exponent` uses `formalOmega_eq_integral`, `Integral.agreement` and `Rectangle.cycle` to identify `formalAlpha` with `Rectangle.dual F 1 1`. Then `dual_square hr hs` (Rectangle/Dual.lean:184) needs both `ω = 9/4` and `Rigidity`. `Rigidity` (Rectangle/Model.lean:59) is a disjunction: either exponent = U at all positive shapes, or exponent < U at all "active" shapes. `of_prime_fields` returns the left disjunct (Rectangle.lean:96). `rectangular_exponent` uses `Rectangle.exponent_eq` (FieldFormula.lean:19-22) = `all_shapes rigid square` (Rectangle/Dual.lean:147), and coordinate planes are handled by `coordinate_plane` (Rectangle/Bounds.lean:96).

---

## 3. Children (ranked; core first)

| # | name | file:line | statement (math) | role | weight |
|---|---|---|---|---|---|
| 1 | `BatchDescent.hard` / `Tagged.Hard` | BatchDescent/Hard.lean:17; Tagged/Hard.lean:11; Tagged/Tags.lean:29,81,101,108 | Exact trivalent tensor networks over finite F for the tagged-permutation indicator need ≥ 2^w·w·w^σ vertices | sole source of the lower bound's contradiction; superlinear circuit-type lower bound | core (E1) |
| 2 | `hard_of_resists`, `resists`, `descent`/`encoded`/`compilation_of_encoded` | Diagonal/Broadcast.lean:556, 813; Processor/Resistance.lean:62-69; BatchDescent/Encoded.lean:82; BatchDescent/Compilation.lean:783, 867; Diagonal/Bounds.lean:12,23; Processor/Labels.lean:135 | hierarchy (Resists) + "¬Hard ⇒ universal w^{−α} speedup" (Descent) ⇒ Hard | proof of #1 | core |
| 3 | `Character.shared_tag_optimized_of_pos` + `finite_charged_separation` + `tag_count_fiber` | Upper/Character/Tag.lean:24; Upper/Separation.lean:273; Upper/Character/TagFinite.lean:52; Upper/Character/ChargedSeparation.lean:46 | (Σ f(A_i)^{1/pX})^{pX} ≤ f(shared A) for every spectral point | key new inequality for the upper bound | core (E2) |
| 4 | `character_bound` / `weighted_growth` / `poly_row` | Rectangle/Poly.lean:97, 46, 29; Rectangle/Weighted.lean:78 | 4(pX·BC+pY·AC+pZ·AB) ≤ (A+B+C)² for every spectral point | gives ω ≤ 9/4 and the dStar ≤ 1 region | core |
| 5 | `Valued.contact_of_not_shared` + `Leaves.contact`/`tripod` | Valued/Shared.lean:573, 535; Prices/Motion/Tripod.lean:540, 549; Prices/Motion/Rigidity.lean:91 | ¬SharedPrice(F) ⇒ a spectral point at (3/8,3/8,3/8) ⇒ ω=9/4 ∧ Rigidity | contact half of the dichotomy | core |
| 6 | `Routing.sorting_of_shared_price` | Routing/Dual.lean:308-323; Prices/Sync.lean:19 | SharedPrice(\bar F_p) ⇒ sorting networks with exponent p∈(1,2) | sorting half of the dichotomy | core |
| 7 | `Rounds.installable` / `Installable.reduction` / `compresses_of_stages` | Rounds/Installation.lean:32; Rounds/Install.lean:144-175; Shaving/Network.lean:342 | sorting + installation ⇒ Compression of `Realizes` | feeds `incompatible` | core |
| 8 | `incompatible`, `seed`, `ListBounds` defs, `Network.Realizes` | Iteration.lean:76; Distinctness.lean:51; ListBounds.lean:14-32; Network.lean:59-94 | Seed ∧ ManyList ∧ Compression ⇒ False | glue for the contradiction; check the model definitions | standard/glue (definitions to unfold) |
| 9 | `Rectangle.support` + `Spectrum.strictComparison` | Rectangle/Support.lean:111; Spectrum/Comparison.lean:215 | exponent = max over spectral points of the load; Strassen's comparison | duality underlying both sides | standard (Strassen 1988) |
| 10 | `upper_of_diagonal`, `rigidity_of_contact`, `polar`, `diagonal_of_discrete`, `square_iff_contact` | Rectangle/Rows.lean:383, 393, 236; Face/Contact.lean:40, 101 | dStar ≤ 1 ⇒ exponent ≤ U; contact ⇔ ω=9/4 | optimization giving U and 9/4 | glue (elementary real analysis) |
| 11 | `of_prime_fields`, `prime_specialization`, `exponent_extension`, `omega_lt_iff_rank`, `bilinearize`, `descend_saving` | Rectangle.lean:73, 85; FieldExtension.lean:63, 72, 89, 120; Bilinearize.lean:126; Specialization.lean:109 | ω depends only on the characteristic; rank characterization of the rational model | field reductions | standard (Strassen, Schönhage) |
| 12 | bridge: `rpow_formalOmega_le_tensorRank`, `matrixTensor_rank_le_twice_cost`, `square_asymptoticRank_eq_rpow_formalOmega`, `formalOmega_eq_integral`, `Integral.agreement` | FormalRecursion.lean:95; Circuit.lean:153; SquareExponent.lean:75; RectangularCircuitModel.lean:126; Integral/UpperBound.lean:362 | formalOmega = rational ω = log_n of asymptotic rank | definitional bridge | standard |

---

## 4. Oddities

1. **ESCALATE E1, lower bound = new circuit lower bound.** `Tagged.Hard` (Tagged/Hard.lean:11-14) is proved without hypotheses (BatchDescent/Hard.lean:17). By my simulation argument (inferred, above), it implies an Ω(N·log^σ N) lower bound for general fan-in-2 Boolean circuits computing an explicit function. That is far beyond any published result. The proof uses diagonalization (`Resists`) together with a conditional universal speedup (`Descent`). An expert should check the `Wide` model, `Cheap` tables (Processor/Labels.lean:135: tables realizable at quasilinear cost may be used as single gates) and the cost accounting in `Descent`/`Resists`. The question is whether `Resists` lower-bounds the same quantity that `Descent` upper-bounds. Ten-minute check: compare the `Wide F D L … m` and `PowerSize` arguments in Diagonal/Bounds.lean:16-18 versus 30-34.
2. **ESCALATE E2, upper bound = new constraint on the asymptotic spectrum.** Every spectral point is claimed to satisfy pX+pY+pZ ≤ 9/4 (Poly.lean:97 at A=B=C=1). The content is in the charged separation (Upper/Separation.lean:29-41, 273) and the determinant/tripling degeneration families (Upper/TagPolynomialBranches.lean). An expert should check that characters are monotone under *degeneration* and not only restriction, and where that is proved (Upper/Character/Degeneration.lean, not opened).
3. **`Classical.epsilon` field (Coefficients.lean:43-52).** `Coeff` is an ε-chosen algebraically closed field: a counterexample to `Fulfills` if one exists. This is valid logic (the laws for Coeff imply the laws for all closed fields), but all of Upper/* is proved for one opaque field of unknown characteristic. Fourier.lean:15-30 handles the characteristic. No issue seen.
4. **Two parallel trees** `Upper/*` and `Integral/Upper/*` with identical file names, and two copies of `character_bound` (Rectangle/Poly.lean:97 and Integral/WeightedGrowth.lean:98). The route uses `Upper/*` (Rectangle/Poly.lean:1-5). The `Integral` copy should be confirmed as off-route or equivalent.
5. **Three different `omega`s.** `MatrixMultiplication.Arithmetic.omega` (Model.lean:95) uses functional correctness (`Correct`, Model.lean:82-83), which is too weak over finite fields. `MatrixExponent.omega` (RationalCircuits.lean:44) is formal, with division, and is the one on the route. `ComplexArithmetic.omega` (ComplexArithmetic/Complexity.lean:131) is the third. The headline uses `formalOmega` and bridges only to the second. This is fine.
6. **`variable (hfinite : … RadicalTest …)`** (ArithmeticExponent.lean:137-141, `include hfinite`). The conditional results `formalOmega_radicalTest_of_rank_bound` and `formalOmega_square_lower_bound_of_rank_bound` (bound 3/√2 ≈ 2.12, lines 174-188) have **no users** outside that file (grep). `hfinite` is never discharged and is **off-route**. The same holds for `formalOmega_square_lower_bound_of_order_two` (SquareExponent.lean:91) and `dualExponent_le_of_radicalTest` (Elongated.lean:144, bound √3−1).
7. **Junk values checked.** `formalOmega` and `omega` are `sInf`. The sets are nonempty (naive algorithm, ArithmeticExponent.lean:33) and bounded below (`load_le`, used at FormalRecursion.lean:90), so the 0 junk value cannot yield 9/4. `dualExponent` is `sSup` of a subset of [0,1] containing 0, so it is fine. `wireDimension` uses `⌈N^w⌉₊` with N ≥ 1: negative weights give 1 (RectangularCircuitModel.lean:145-154), matching the `max · 0` in the statement. In the rectangular formula, `/(4xyz)` with z = 0 divides `0²` by 0, which is 0 and is the intended value (Model.lean comment at Rectangle/Model.lean:50-51). No Nat subtraction or `rpow` at 0 was seen on the route.
8. **Local instances / `Classical.choice`** occur only inside constructions (Packing, Protocol, the DecidableEq instances in Packing/FieldLift.lean:28 and Protocol/Focus.lean:618,659) and in `pX` (DotsPower.lean:55), which is `choose` of a proved ∃. None stands in for an unproved object. Grep found no `axiom`, `sorry`, `opaque`, `implemented_by`, `extern` or `native_decide` in the slice.
9. **Logic shape.** `contact_of_not_shared` (Valued/Shared.lean:575-579) uses the negated goal `bad` to discharge `Leaves → False`. This is valid classical reasoning, but it means the 9/4 spectral point is never exhibited.

## 5. Coverage

Read in full: ComparatorChallenges/MatrixExponent.lean; SpectralBooks/ExactExponent.lean, SquareRankModel.lean, RectangularCircuitModel.lean, SquareExponent.lean, ArithmeticExponent.lean; MatrixMultiplication/Model.lean; MatrixExponent/FieldFormula.lean, Realization.lean, Obstruction.lean, RationalCircuits.lean, Rectangle.lean, Rectangle/Model.lean, ListBounds.lean, Iteration.lean, Network.lean, Distinctness.lean, Tagged/Hard.lean, BatchDescent/Hard.lean, Coefficients.lean, UpperBound.lean, Rounds/Installation.lean, Integral/RingFormula.lean, Upper/Character/Tag.lean, Rectangle/CharacterRank.lean.

Read partially: SpectralBooks/Tensor.lean:30-86, FormalRecursion.lean:1-105, Circuit.lean:140-162, FormalCircuit.lean:1-20, 60-80, Scaling.lean:15-21, DualExponent.lean:14-20, Elongated.lean:140-146; MatrixExponent/Rounds/Install.lean:1-178, Valued/Shared.lean:1-60, 520-608, Prices/Sync.lean:1-53, Rectangle/Rows.lean:330-470, Face/Contact.lean:1-140, Rectangle/Poly.lean:1-123, Rectangle/Weighted.lean:1-100, Upper/Separation.lean:1-60, 255-288, Upper/TagPolynomialBranches.lean:1-120, Upper/Character/TagFinite.lean:20-87, Upper/Character/ChargedSeparation.lean:40-75, Upper/Character/DotsPower.lean:40-90, Upper/Character/Dots.lean:15-40, Upper/PolynomialTensor.lean:1-60, Upper/Tensor/Semiring.lean:215-250, Fourier.lean:1-40, Spectrum/Comparison.lean:200-240, Rectangle/Support.lean:90-125, Tagged/Tags.lean:1-113, Diagonal/Bounds.lean, Diagonal/Broadcast.lean:540-600, Processor/Resistance.lean:1-71, Processor/Labels.lean:120-150, BatchDescent/Encoded.lean:10-40, 60-110, Routing/Dual.lean:300-340, Prices/Motion/Rigidity.lean:80-130, Prices/Motion/Tripod.lean:1-30, 520-580, Integral/UpperBound.lean:340-380, FieldExtension.lean:80-140.

Not opened: everything else, in particular Sphere, Assembly, Packing, Routing internals, Protocol, Processor internals, BatchDescent internals, Upper/Character/Degeneration.lean, Upper/Character/PolynomialDegeneration.lean, TensorSpectrum/*, Bilinearize.lean, Specialization.lean, Rectangle/Dual.lean (`dual_square`, `all_shapes`, `positive_shapes`), and Valued/* except Shared.lean.
