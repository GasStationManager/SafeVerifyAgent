# NODE-DICHOTOMY: `contact_of_network_estimates`, `SharedPrice`, `Leaves.contact`, `sorting_of_shared_price`

Paths are relative to `slice/OAI/LinearAlgebra/MatrixExponent/`. Nothing was compiled or run.
"Lean says" means the source text says it. "I infer" marks my own reading.

**Verdict, in brief.** No ESCALATE trigger fired. (i) The contact has a supplier:
`Leaves.contact` (Prices/Motion/Tripod.lean:549-553) is a proved theorem, and it is fed by a
non-constructive but explicit chain (moving family → Leaves → ultrafilter-limit tripod → strong
minimum principle → spectral point (3/8,3/8,3/8)). (ii) There is no σ-versus-p quantifier mismatch.
The sorting exponent p < 2 is never compared with Hard's σ. It enters only as ρ = p − 1 < 1 in a
lookup overhead `(1+u)^ρ`, and the comparison with σ goes through a `Compression` statement that
holds for **every** η > 0 (Shaving/Network.lean:158-252, Iteration.lean:76-160). (iii) The
characteristic-0 transfer goes in the correct direction: an upper bound (a rank saving) over any
field specialises to a prime field (Rectangle.lean:73-83, 85-96). Two structural points deserve
expert attention (§4): the **lower-bound** contact uses the **upper-bound** inequality dStar ≤ 1 and
the half-width rank bound (both from E2), so E2 carries both sides; and the rectangular lower bound
for all shapes rests on a global strong-minimum-principle propagation that has no manuscript
counterpart (PAPERS.md §4(i)).

---

## 1. Statement

### 1.1 The dichotomy (Obstruction.lean:19-30, Realization.lean:15-20, FieldFormula.lean:8-9)

```lean
theorem contact_of_network_estimates
    (hard : ∀ p [Fact p.Prime], Tagged.Hard (ZMod p))
    (stage : ∀ p [Fact p.Prime], Prices.SharedPrice (AlgebraicClosure (ZMod p)) → ArityReduction (ZMod p))
    (F : Type*) [Field F] : omega F = 9/4 ∧ Rectangle.Rigidity F := by
  apply Rectangle.of_prime_fields _ F; intro p _
  apply contact_of_not_shared            -- needs ¬SharedPrice(F̄_p)
  intro sync
  obtain ⟨q, hq, hq', sort⟩ := Routing.sorting_of_shared_price sync
  have shrink := compresses_of_stages hq hq' sort (stage p sync)
  exact incompatible (seed _) (Tagged.manyList_of_tag (hard p)) shrink.lists
```

### 1.2 `SharedPrice` unfolded (Prices/Sync.lean:19-27)

```lean
def SharedPrice (F) : Prop :=
  ∀ (S I) [Fintype S] [DecidableEq S] [Nonempty S] (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [..] (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ),
      (∀ s ∉ B, ∀ w : List I, ∀ T, pad T ≤ (w.map (fun i => evalFamily (X i) (P i) s)).prod → f T ≤ (w.map p).prod) →
      ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (pad T) = f T) ∧
        (∀ i s, s ∉ B → g (evalFamily (X i) (P i) s) ≤ p i)
```

The definitions behind it:
- `Raw K S` (Spectral/Semiring.lean:20-26) is an S-party tensor written as a sum of `term` pure
  tensors with finite legs. `Restricts` (36-38) is restriction by local linear maps on each leg.
  `Tensor K S` (267-268) is the quotient by mutual restriction, ordered by restriction (279-289).
  It is a commutative semiring under ⊕ and ⊗ (312). A **spectral point** is a monotone semiring
  homomorphism `f : Tensor F S → ℝ`: a point of Strassen's asymptotic spectrum of S-party tensors.
- `pad` (Spectral/Rank.lean:17-21, 416-418) adds one new party with a trivial 1-dimensional leg.
- `evalFamily X P z` (Prices/Sync.lean:12-14) is the (S+1)-party tensor with coefficient table
  `b ↦ P(b)(z)`. It is a one-parameter polynomial family of tensors evaluated at z ∈ F.
- The hypothesis is exactly the right-hand side of `Tensor.extension_iff` (Prices/Tensor.lean:507-512),
  an extension theorem of Strassen/Positivstellensatz type: for **each single** z ∉ B, f extends to
  a spectral point g_z of (S+1)-party tensors with g_z(X_i(z)) ≤ p_i for all i.

**Plain mathematics.** Fix a spectral point f on S-party tensors, a finite exceptional set B, finitely
or infinitely many polynomial families X_i(z) of (S+1)-party tensors, and prices p_i. Suppose that for
every parameter z ∉ B separately, f can be extended to one more party so that each X_i(z) costs at
most p_i. Then **one** extension g works for all z ∉ B simultaneously. In the extension the
spectral "price" of the new party is shared by all parameter values. `Synchronization`
(Sync.lean:31-38) is the equivalent "mixed products" form: the assisted cost of a product with
independently chosen parameters is bounded by the bound for a common parameter. Sync.lean:40-51
proves Synchronization ⇒ SharedPrice through the extension theorem. I infer that this is the
non-interaction of extension obstructions across parameter values.

### 1.3 The two branch statements

- `Valued.contact_of_not_shared` (Valued/Shared.lean:573-579): for F countable and infinite,
  `¬SharedPrice F → omega F = 9/4 ∧ Rigidity F`.
- `MatrixExponent.contact_of_not_shared` (Shared.lean:593-601): the same for finite F, with
  hypothesis `¬SharedPrice (AlgebraicClosure F)`. It descends by `omega_extension` and
  `exponent_extension` (exponent unchanged under field extension).
- `Routing.sorting_of_shared_price` (Routing/Dual.lean:319-323), for finite F:
  `SharedPrice (AlgebraicClosure F) → ∃ p, 1 < p ∧ p < 2 ∧ Lookup.Sorting F p`.

---

## 2. Argument

### 2.1 Branch ¬SharedPrice ⇒ contact, as a paper proof

**Logic shape (Lean says, Shared.lean:575-579).** The theorem is proved by contraposition:
¬(ω = 9/4 ∧ Rig) ⇒ SharedPrice. Let `bad` be the negated goal. Then `Leaves F E Y → False` holds
because `t.contact : ω = 9/4 ∧ Rig` contradicts `bad`. So the real content is
**(A) "no Leaves ⇒ SharedPrice"** and **(B) "Leaves ⇒ ω = 9/4 ∧ Rigidity"**. (B) is the proved
supplier, `Leaves.contact`.

**(A) Valued lift and motion.**
- `uncountable_extension` (Shared.lean:296-305) takes E = Frac(F[x_r : r ∈ ℝ]), which is
  uncountable. `K0 E` is a valued field with a ℚ-valued valuation, constant on F.
- `sharedPrice_of_disk` (268-293) lifts the spectral point f to integral tensors over the valuation
  ring O, with scalars priced by e^{−val} (`exists_lift`). The parameter z then ranges over the
  disk val ≥ 0. The lemma reduces SharedPrice to `DiskSync` (98-106): a uniform finite-slack
  version on the open disk.
- `diskSync_of_collapse` (486-) and `Problem.collapse` (459-484): if the "gap" vanishes identically,
  then `joint_collapse` applies. The gap is the spectral wire distance between new-party sites
  placed at different parameters, in a jointly optimal extension. When it vanishes, all
  parameter sites coincide in one extension. The extension criterion (`Assignment.exists_iff`) then
  yields the common g.
- `Problem.gap_eq_zero` (535-561): G E acts isometrically on a complete hull of sites
  (`action_hull`). If some g moves the marked point o, then `Moving.constant`
  (Prices/Motion/Rigidity.lean:840-856) produces `Leaves` through `h.limit` (a nonconstant orbit;
  ultrafilter and completion, non-constructive). Under `hF` that is impossible, so the action fixes
  o and the gap is 0.
- `Leaves` (Rigidity.lean:91-96) consists of an atlas A on a metric space X, a leaf map L : K0 E → X,
  midpoints, the tree metric `dist(L x, L y) = diskGap(x,y)` (= 2(1 − val(x−y)) on branches,
  `branch_leaf` 110-115), and submean `LeafTests`.
- `Atlas` (Prices/Chord.lean:24-34) assigns to every finite placement v : S → X a functional of the
  form `d·log₂ f` (`ordinary`, Prices/Space.lean:22-28) for a spectral point f of S-party tensors.
  The assignments are compatible under re-placement, and the price of the 2-dimensional wire between
  sites i and j equals dist(v i, v j). I infer that an atlas is an isometric embedding of a metric
  space into the "spectral space" of all compatible spectral points.

**(B) Leaves ⇒ contact (Tripod.lean:219-553; Face/Contact.lean).**
1. *Four-point estimate* (`three_rays`, Tripod.lean:279-334). Take four sites x₀..x₃ on the tree.
   Cross distances are 2l and within-pair distances are h (`cross`, `h₀₁`, `h₂₃`). Then:
   - **Lower bound** `lower` (245-274): for an isosceles triple with sides a,a,h, the triangle price
     satisfies P(2) ≥ a + h/4. Proof: normalise to a spectral point with arm lengths (a−h/2, h/2, h/2)
     (`prices_of_ordinary`, Rectangle/Profile/Arms.lean:200-221) and apply **DiagonalBound**
     dStar ≤ 1 (`Rectangle.diagonal F`, Face/Contact.lean:98-99 = `diagonal_of_discrete
     (discrete_bound F)`), which is the **upper-bound inequality E2**.
   - **Upper bound** `one_rate` (Prices/Motion/Zoom.lean:405-441):
     P(label 2) + P(label 3) + (1/2 − ε)h ≤ 2·P(2). It is fed by `weak_private` (Tripod.lean:203-216),
     a sequence of explicit `Decodes` identities (Zoom.lean:101-104). These are built from
     `threshold_rank` (187-201): R(⟨s,s,s^{1/2}⟩) ≤ s^{2+δ}, obtained from
     `upper_of_diagonal … (1,1,1/2)`. That is again the **E2 upper bound**, at U(1,1,1/2) = 2, made
     explicit by `exponent_lt_iff_rank`. It also uses `sparseApprox` (162-175; `sparse_power`,
     TreePrice.lean:738, not opened). The step `finite_cost` (Zoom.lean, not opened) turns an
     explicit Decodes identity into a spectral inequality.
   - The result is P(tripod marks) ≤ 2l + (1/4 + 3ε)h, using `B.collision_point` and
     X ≤ 3/2 + ε (FourArms.lean:639, 853, not opened).
2. *Zoom and limit* (`ray_atlas`, 431-446). Rescale by zoom n = n+1 and take an ultrafilter limit
   (`Atlas.scaled_limit`, Chord.lean:155; compactness via `Tensor.compact_ordinary`, Chord.lean:126).
   Then take the tangent at the origin (`Twig.tangent`, Arms.lean:340). The result is a
   **homogeneous** atlas on the tripod `Twig` (three rays, Arms.lean:123-183). Its label
   D(a) = price of ⟨2⟩ on the three arm tips, `label`, Arms.lean:179.
3. *Tripod properties.* `Homogeneous.star` (Arms.lean:258-284) gives a `StarTripod`
   (Face/Contact.lean:138-143, 401-402): D > 0; Prices(a/D(a)); D is 1-homogeneous; D is convex
   along each arm; D(a)+a_i is monotone (transport); and D ≤ Σa (star). `Tripod.lower` (164-175)
   gives **D(a) ≥ D_*(a) := dStar(a) = Σa − (Σ1/a)⁻¹**, again from DiagonalBound. So
   defect(v) = D(v⁻¹) − D_*(v⁻¹) ≥ 0 (`defect_inv`, 155-162).
4. *Zero at the face* (`estimate`, 465-510; `zero_of_integer`, 512-538). D(i,1,1) ≤ i + 3/2 + 6ε
   for large i. Also D_*(i,1,1) = i + 2 − i/(2i+1) = i + 3/2 + 1/(2(2i+1)). So the defect tends to 0
   as the reciprocal length 1/i → 0: `limit D 1 1 = 0`.
5. *Rigidity / strong minimum principle.* `face_zero` (Face/Contact.lean:743-783;
   Minimum/FaceZero.lean:651) moves the face zero to an interior zero. `vanishes`
   (Profile/Scale.lean:417) then makes the defect vanish identically, given `Regular` (206-235) and
   `Comparison` (from `Homogeneous.uniform`, Verification/Geometry/Ray.lean:885, not opened). Hence
   D = D_* everywhere, and `boundary_of_limit` (810-817) gives
   **Prices F (x/dStar, y/dStar, z/dStar) for all x,y,z > 0**: a 2-parameter family of spectral
   points filling the whole surface {dStar = 1}.
6. *The value 9/4* (`square_of_limit`, 823-827). At (1,1,1), dStar = 3 − 1/3 = 8/3, so the point is
   Prices(3/8, 3/8, 3/8) and d_ij = 3/4. `square_iff_contact` (101-117): exponent(1,1,1) ≥
   load = d₀₁+d₀₂+d₁₂ = 9/4 by duality (`support F`, standard). The upper bound gives ≤ 9/4.
   Arithmetic checks: D_*(1,1,1) = 8/3 ✓; 6/(8/3) = 9/4 ✓; AM–HM gives (Σ1/a)⁻¹ ≤ Σa/9, so
   D_* ≥ (8/9)Σa with equality iff the arms are equal ✓. `symmetric_maximizer` (74-96): load 9/4 with
   dStar ≤ 1 forces x+y+z = 9/8 and (Σx)(Σxy) ≤ 9xyz, hence x = y = z = 3/8 ✓. **Where 3/8 comes
   from:** the unit tripod at equality D = D_*, divided by D_* = 8/3. The 8/9 is the AM–HM constant
   at equal arms.

**Which inequalities are new, and their sources.**

| inequality | source | constructive? |
|---|---|---|
| dStar ≤ 1 for every spectral point | E2 (`discrete_bound`) | explicit degenerations + Fourier (per NODE-UPPER) |
| R(⟨s,s,s^{1/2}⟩) ≤ s^{2+δ} | E2 via `upper_of_diagonal` and `exponent_lt_iff_rank` | an existence statement (rank witness from duality) |
| Decodes ⇒ spectral bound (`finite_cost`) | explicit identity | statement only (not opened) |
| Leaves from nonconstant motion | `Moving.limit` | ultrafilter/completion |
| tripod limit | `scaled_limit`, `tangent` | compactness |
| defect ≡ 0 from a face zero | `face_zero`, `vanishes`, `Homogeneous.uniform` | real analysis (strong minimum principle), not opened |

### 2.2 Branch SharedPrice ⇒ sorting ⇒ compression ⇒ ⊥

**Statements.**
- `Lookup.Sorting F p` (Lookup/Defs.lean:55-64): ∃C ∀ wire a with t = wd(a) bits, there is a
  `DNet` (FunctionNetwork.lean:41-42: a `Net` realising the 0/1 graph tensor of a function) of size
  m ≤ C·2^t·(1+t)^p that sorts the 2^{t+1} query and dictionary rows into the specified order.
  **Model:** the same `Net F` as `Tagged.Hard`: 3-leg tables with arbitrary entries, cost = vertex
  count. The `Cheap F 50000 2` table class does **not** occur in this branch. It belongs to Hard's
  proof (BatchDescent/Encoded.lean:83, BatchDescent/Dictionary.lean:141).
- The supply chain (Dual.lean:308-323): `wide_of_shared_price` gives `Radix.WideTag F`
  (Radix/WideTag.lean:9-11): ∀ζ > 0 ∃A ≥ 2, C ∀ w ≥ 1, v ≥ w^A, there is a `Net` for `tag F w (word v)`
  of size ≤ C·2^w·v·w^ζ. Then `short_of_wide` (Radix/Estimate.lean:140-191, radix passes with
  t = 1/A) gives `ShortTag F (2 − t/2)` (Lookup/ShortTag.lean:6-9): Nets for **exactly Hard's
  function** `tag F w (word w)` of size ≤ C·2^w·w^p. Then `sorting_of_tag` (Lookup/Scan.lean:267-277)
  gives `Sorting F p`.

**Asymptotic → finite networks (found).** `routes_of_shared_price` (Dual.lean:174-199) uses
SharedPrice(F̄) only through `models_of_shared_price` (Routing/GeometrySharp.lean:698-715). That lemma
makes every spectral space saturated, hence satisfying the projective and affine incidence bounds
(`HasModels`, GeometryPrices.lean:692-695). `Rigid` (GeometryPrices.lean:96-99) is a uniform
displacement statement for isometric actions on such spaces. The compactness step is
**`Rigid.finite_detection`** (GeometryPrices.lean:735-): it extracts finite S, H, radius r, a finite
tensor table T, and tolerance ρ. `Rigid.parameters` (Parameters.lean:873-883) packs these, with
`atlas` (Routing/Control/Decor.lean:249-283: a finite menu of `Proposal` trades, each carrying an
explicit restriction `cmp`, place_trade). From this, `Parameters.core_protocol`
(Parameters.lean:853-866) gives constants C, R, t **independent of w** such that for all w ≥ t:

(∏_i wire(i, g⁻¹i))^w ≤ Σ_{j∈L} bundle(…), with |L| ≤ (w+1)^{C|I|}.

This is an exact restriction, not an asymptotic one. I did not trace how the |L| ≤ (w+1)^{C|I|}
summand count is paid for in the Install/Transport/Radix chain (see Expand next).

**Exponent matching with Hard (Lean, read in full).**
- `manyList_of_tag (hard p)` (Tagged/Reduction.lean:344-407) turns Hard's σ into ManyList with some
  η₀ ∈ (0, σ) (`parameters`). It packs t width-w lists into one tag instance of width w+v
  (`transfer`, `space`). ManyList (ListBounds.lean:20-23): 3m > t·n·w^{η₀} for n = listBits w = 2w·2^w.
- `incompatible` (Iteration.lean:76-160) calls Compression with **η = η₀/4** and gets γ. It sets
  b = min(γ, η₀/2)/2 and J > 3/b, and starts from Seed m₀ ≤ C·n·w² ≤ n·w³. Each step gives
  m' ≤ d(m·h^{−γ} + t·n·h^{η₀/4}) ≤ d·m·w^{−b} (`absorb`, 47-72, using ManyList t·n·w^{η₀} ≤ 3m and
  w ≤ h = ⌈log₂ n⌉ ≤ w²). After J steps m ≤ t·n·w^{3−Jb} < t·n. But ManyList gives
  3m > t·n·w^{η₀} ≥ 3t·n. Contradiction.
- `Compression` holds for **every** η > 0 (ListBounds.lean:25-32). It comes from `Compresses.lists`
  (Shaving/Network.lean:316-332) and `compresses_of_stages` (342-377) via `shave` (158-252) with
  ρ = p − 1 ∈ (0,1). The choices are A = min(1,η)/8, δ = (1−ρ)/10, β = δA, b' = β + (1+δ)A,
  x = (1−δ)A and γ = (x − b'ρ)/2. Here γ > 0 because 1 − δ − (1+2δ)ρ ≥ 0.7(1−ρ) > 0, and
  2a + x ≤ 3A ≤ η (`hroom`). The cost chain: J arity stages shrink the size by h^{−x}, and the arity
  grows to u ≤ h^{b'}. `lookup_network` (Lookup/Network.lean:58-79) realises 2^u copies of every
  u-ary table at cost 2^u·s·(1+u)^{p−1} ≤ 2^u·s·h^{b'ρ}. Field descent adds (log h)² (finrank ≤
  C·log h, `finish_cost`). Net: m' ≤ d·m·h^{−γ}. The additive term e·h^η is the trivial case
  m ≤ e·h^η with d = 1.
- **Where the slack comes from (I infer from the above):** only ρ < 1, i.e. p < 2. Sorting with
  overhead t^{p−1} per bit lets a u-ary table be looked up for less than the u-bit cost per row that
  the stages save. σ never meets p. The polynomial factor w^p in ShortTag is **not** what
  contradicts Hard. (It would do so directly only if σ > p − 1, which is not known.) The task's
  concern is therefore met by the "∀η" uniformity of `Compresses`. That uniformity rests on
  `ArityReduction` (Shaving/Defs.lean:52-59: ∀δ,β ∃α ∀a<α, J … with field degree ≤ C·log log n),
  which is supplied by `Rounds.installable` (Rounds/Installation.lean:10-14), not opened.

### 2.3 Field (task 4)

`of_prime_fields` (Rectangle.lean:85-96): for each positive shape, exponent_F ≤ U is unconditional.
If exponent_F < U, `prime_specialization` (73-83) applies. `exponent_lt_iff_rank` gives a finite
rank decomposition, and `specializeRank` reduces its coefficients to a finite residue field K of
some characteristic p. Then `exponent_extension (ZMod p) K` gives exponent_{F_p} < U, contradicting
the prime-field result. **Direction:** savings (upper bounds) move from F, including ℚ, to some F_p.
Lower bounds are required at **every** p, and `Hard` is proved for every finite field. This is the
correct direction, and it needs no equality across characteristics. Within each p the dichotomy runs
on F̄_p (countable, infinite), and the conclusion descends to F_p by `omega_extension` and
`exponent_extension` (Shared.lean:597-601; invariance under extension, standard).

### 2.4 Exact α = 1/2 and the rectangular formula (task 5)

The rectangular lower bound does **not** come from the single point (3/8,3/8,3/8). It comes from the
**family** Prices(x/dStar, y/dStar, z/dStar), x,y,z > 0, produced in step 5 above
(`boundary_of_limit`). `rigidity_of_contact` (Rectangle/Rows.lean:393-423) states: given one interior
contact and Propagation, exponent(a,b,c) ≥ load(a,b,c; that point) = U. The point is chosen by
`polar … achieves` where area < U, and the flattening bound `bounds` covers the rest. The upper
bound is `upper_of_diagonal`. Then `positive_shapes` (Rectangle/Dual.lean:123-130) shows the square is
active, so ω = 9/4 excludes the strict disjunct. `all_shapes` (147-151) adds the coordinate planes.
`dual_eq`/`dual_square` (176-186) give dual(1,1) = ab/(a+b) = 1/2. `Rectangle.exponent_eq`
(FieldFormula.lean:19-22) = `all_shapes`. I did not open `Integral.exponent_eq`
(Integral/RingFormula.lean:8); NODE-ROOT reports that it reduces to `Rectangle.exponent_eq`.

---

## 3. Children

| name | file:line | statement (math) | role | weight | read |
|---|---|---|---|---|---|
| `SharedPrice` | Prices/Sync.lean:19 | one-party extension of a spectral point is shared across all parameter values | dichotomy pivot | definition | read |
| `Tensor.extension_iff` | Prices/Tensor.lean:367, 507 | extension with bounds ⇔ product test | Positivstellensatz for the restriction semiring | standard (Strassen/Fritz type) | statement |
| `sharedPrice_of_disk`, `diskSync_of_collapse`, `Problem.collapse`, `gap_eq_zero` | Valued/Shared.lean:268, 486, 459, 535 | zero gap ⇒ common extension ⇒ SharedPrice | branch (A) | core | proofs read (top level) |
| `Moving.constant` / `limit` | Prices/Motion/Rigidity.lean:840 | nonconstant orbit ⇒ Leaves | supplier of Leaves | core | statement + top |
| `Leaves.contact`, `tripod`, `estimate`, `three_rays`, `lower` | Prices/Motion/Tripod.lean:549, 540, 465, 279, 245 | Leaves ⇒ homogeneous tripod with face-zero defect ⇒ ω = 9/4 ∧ Rig | branch (B) | core | read |
| `one_rate`, `finite_cost`, `weak_private`, `sparseApprox` | Zoom.lean:405; Tripod.lean:203, 162 | private-product upper bound on 4-site prices | the "8/3 sharpness" input | core | one_rate read; finite_cost not opened |
| `face_zero`, `vanishes`, `Homogeneous.uniform` | Minimum/FaceZero.lean:651; Profile/Scale.lean:417; Verification/Geometry/Ray.lean:885 | strong minimum principle for the defect | rigidity propagation | core | statements only |
| `square_iff_contact`, `symmetric_maximizer`, `rigidity_of_contact` | Face/Contact.lean:101, 74; Rows.lean:393 | contact ⇔ ω = 9/4; boundary family ⇒ exponent = U | glue | glue | read |
| `sorting_of_shared_price`, `wide_of_shared_price`, `short_of_wide`, `sorting_of_tag` | Routing/Dual.lean:319, 308; Radix/Estimate.lean:140; Lookup/Scan.lean:267 | SharedPrice ⇒ WideTag ⇒ ShortTag(p<2) ⇒ Sorting(p) | branch 2 | core | statements + short_of_wide parameters |
| `models_of_shared_price`, `Rigid.finite_detection`, `Rigid.parameters`, `core_protocol` | GeometrySharp.lean:698; GeometryPrices.lean:735; Parameters.lean:873, 853 | spectral rigidity ⇒ finite hop menu ⇒ explicit restriction of the w-th power, constants independent of w | the asymptotic→finite step | core | statements read |
| `compresses_of_stages`, `shave`, `lookup_network`, `Compresses.lists` | Shaving/Network.lean:342, 158, 316; Lookup/Network.lean:58 | Sorting(p<2) + ArityReduction ⇒ Compression for every η | exponent bookkeeping | core (bookkeeping read in full) | read |
| `ArityReduction` / `Rounds.installable` | Shaving/Defs.lean:52; Rounds/Installation.lean:10 | uniform arity reduction under SharedPrice | supplies ∀η | core | definition only |
| `incompatible`, `manyList_of_tag` | Iteration.lean:76; Tagged/Reduction.lean:382 | Seed ∧ ManyList ∧ Compression ⇒ ⊥ | contradiction | glue (checked) | read |
| `of_prime_fields`, `prime_specialization` | Rectangle.lean:85, 73 | savings specialise to some F_p | field reduction | standard | read |

## 4. Oddities

1. **E2 sits under the lower bound too.** The contact argument uses dStar ≤ 1 (`lower`,
   `Tripod.lower`) and the half-width rank bound R(⟨s,s,s^{1/2}⟩) ≤ s^{2+δ} (`threshold_rank`). Both
   come from `discrete_bound`. So a failure of E2 invalidates both ω ≤ 9/4 and ω ≥ 9/4. (Lean says.)
   This is consistent with PAPERS.md (Thm motion uses "the upper bound that half-width multiplication
   has rank N^{1+η}").
2. **Leaves ⇒ ω = 9/4 exactly.** Any nonconstant moving family over F̄_p forces ω = 9/4. With
   `shared_of_saving` (Shared.lean:603-607), ω < 9/4 ⇒ SharedPrice. The content of the lower bound is
   therefore "SharedPrice(F̄_p) is false", and that is supplied only by the network contradiction
   (E1).
3. **Rectangular lower bound beyond the manuscripts.** The whole surface {dStar = 1} is claimed to
   be realised by spectral points (`boundary_of_limit`) through a strong minimum principle on the
   tripod defect. PAPERS.md §4(i) notes that the manuscript proves only the weaker Cor 1.3. The
   analytic lemmas (`vanishes`, `face_zero`, `Homogeneous.uniform`) are unread.
4. **Conditional sorting below n·log n (I infer).** Sorting(p<2) means sorting 2^t keys of ~t bits
   with t^{p−1} = o(t) overhead per bit, i.e. o(n log n) size. Assuming the network coding
   conjecture, published conditional results (Farhadi–Hajiaghayi–Larsen–Shi 2019) suggest that such
   circuits need Ω(n log n). This is not a contradiction in the Lean, because Sorting is derived only
   under SharedPrice, which the development then refutes. It does show how strong the SharedPrice
   branch is.
5. `core_protocol`'s summand count (w+1)^{C|I|} with |I| possibly exponential in the address length.
   I did not check how this is charged (the Install/Transport chain is unopened).
6. ShortTag networks compute **exactly** Hard's function. A direct contradiction would need
   σ > p − 1. The development correctly does not rely on this.
7. None seen of: `sorry`/axioms, vacuous hypotheses, or `True` placeholders on the parts read.

## 5. Coverage

Read in full or near full: Prices/Sync.lean; Obstruction.lean; Realization.lean; FieldFormula.lean;
ListBounds.lean; Iteration.lean:1-160; Rectangle.lean:1-100; Lookup/Defs.lean; Lookup/ShortTag.lean;
Radix/WideTag.lean; Shaving/Defs.lean; Rounds/Installation.lean.
Partial: Valued/Shared.lean:1-40, 90-112, 262-305, 440-609; Prices/Motion/Tripod.lean:1-555 (all except
lines 40-99); Prices/Motion/Rigidity.lean:1-140, 820-857; Prices/Chord.lean:1-140;
Prices/Space.lean:15-40; Prices/Tensor.lean:355-380, 425-440, 500-546; Prices/Motion/Zoom.lean:95-125,
400-442; Spectral/Semiring.lean:15-40, 260-290, 365-380; Spectral/Rank.lean:12-30, 410-420;
Spectral/Wire.lean:15-30; Spectral/Transport.lean:478-490; Rectangle/Face/Contact.lean:30-275,
395-480, 670-860; Rectangle/Rows.lean:355-425, 425-470; Rectangle/Profile/Arms.lean:115-360;
Rectangle/Dual.lean:118-200; Rectangle/Model.lean:50-70; Routing/Dual.lean:1-30, 100-240, 280-366;
Routing/GeometrySharp.lean:690-740; Routing/GeometryPrices.lean:85-110, 680-790;
Routing/Parameters.lean:805-900; Routing/GeometryControl.lean:80-130; Routing/Control/Decor.lean:235-300;
Radix/Estimate.lean:1-30, 130-191; Lookup/Scan.lean:260-280; Lookup/Network.lean:40-80;
Shaving/Network.lean:1-60, 150-379; Tagged/Reduction.lean:340-407; FunctionNetwork.lean:35-50.
Not opened: FourArms.lean (collision_point, small_X), TreePrice.lean (sparse_power), Zoom.lean
finite_cost, Minimum/*, Profile/Scale.lean, Verification/Geometry/Ray.lean, Valued/{Uniform,
Continuity, Extension, StarWeights}, the internals of Install/Transport/Radix/Sphere/Rounds, and
Integral/RingFormula.lean.

**Expand next.**
1. `Homogeneous.uniform` + `vanishes` + `face_zero`: does the strong minimum principle really force
   defect ≡ 0 from one face zero? This carries ω ≥ 9/4 and the whole rectangular formula.
2. `finite_cost` / `one_rate` / `sparse_power`: is the 4-site private-product upper bound valid? This
   is the only place where "D − D_* → 0" is produced.
3. `Rigid.finite_detection` → `core_protocol` → Install chain: is the (w+1)^{C|I|} summand count
   absorbed into C·2^w·v·w^ζ for every ζ?
