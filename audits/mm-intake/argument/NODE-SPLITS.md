# NODE-SPLITS: `splits` / `busemann` / `unique_midpoint` / `six_gap` / `six_site` / `cube_site`

Paths are relative to `slice/OAI/LinearAlgebra/MatrixExponent/`. Nothing was compiled or run from
the source. "Lean says" means the source text says it. "I infer" or "my computation" marks my own
work. Starting point: NODE-COMPILE E3.

**Verdict, in brief: CONSISTENT WITH ALL KNOWN SPECTRAL POINTS. Not refuted.**
- The gauge points (flattening ranks) are spectral points in the Lean's sense. The Lean does not
  exclude them by any extra axiom.
- Every gauge point satisfies `six_gap`, `busemann`, `unique_midpoint` and `square`, and so do all
  the quantum-functional star metrics I tested. Several of these hold with room to spare.
- They can hold because the only known spectral metrics have **degenerate geodesics**:
  - a cut metric takes only the values 0 and 1, so no site lies strictly inside a segment of
    positive length;
  - in a star metric, an interior point must have θ = 0.
  So Busemann convexity says nothing about these points, and it is false for mixtures of them.
- Busemann convexity is **not** an extra axiom. The Lean derives it from three **explicit local
  restrictions** among graph tensors with two marked indices. The key one is a fermionic
  (exterior-algebra) splitting of the identity through an EPR catalyst. Tensor-power amplification
  and a halving recursion follow. I checked each coefficient identity by hand.
- The only non-constructive step is Strassen's comparison theorem (`strictComparison`), applied to
  all monotone semiring homs. This is the same class `six_gap` quantifies over.
- The cut test of the six-site packet (Task 4) cannot fail.
  - Per cut, a single term needs at most 2b of the < 4b budget.
  - However, the single-term LP over **all** cuts has value exactly 4 (two-commodity flow = cut,
    Hu). So every saving term fails some cut, and the saving exists only through the bounded
    direct sum.
- **No ESCALATE-REFUTATION.** Instead, a re-aimed escalation (E4): the mathematical content is a
  new structural theorem, "spectral wire metrics are Busemann convex". Its proof is short and
  looks correct to me.

---

## 1. Statement (Task 1)

### 1.1 Tensors, preorder, semiring (Spectral/Semiring.lean)
- `Raw K S` (20-25): a finite sum of pure tensors on the site set S. Site s has the finite leg type
  `leg s`, and the coefficient array is `coeff x = Σ_i Π_s factor i s (x s)` (33-34). **The sites
  are the parties.** `Tensor K (Fin 6)` is the space of 6-party tensors and `Tensor K (Cube n)` the
  space of 2^n-party tensors. These "sites" have nothing to do with the 3-legged network vertices.
  The networks reach these tensors only through `place` and `Packet` (Packets.lean:16-28).
- `Restricts A B` (36-38) holds when there are linear maps L_s : K^{A.leg s} → K^{B.leg s}, one
  per site, with B.coeff = (⊗_s L_s) A.coeff. This is ordinary restriction by local linear maps
  over the field K, for any field.
- `Tensor K S` (266-268) is `Raw` modulo mutual restriction. `X ≤ Y` means "Y restricts to X"
  (279-283). `+` is the direct sum: legs and terms become `⊕` (46-50). `*` is the site-wise
  Kronecker product (52-54). Together these make a `CommSemiring` (312-329). The constants 0 and 1
  are the empty tensor and the unit tensor ⟨1⟩, and n is the n-party unit (GHZ) tensor ⟨n⟩ on all
  sites (Wire.lean:32 `shared_all`).
- `wire K a b n = shared K {a,b} n` (Wire.lean:16-30) is the EPR pair of dimension n between
  sites a and b, with every other site trivial (coordinate fixed to 0). `wire K a a n = 1`
  (Transport.lean:201).
- **Spectral point**, as the Lean uses it: `f : Tensor K S →+* ℝ` together with `Monotone f`
  (CubeGadget.lean:48, Transport.lean:483-495). Inside the duality theorem the codomain is ℝ≥0
  (Comparison.lean:17-18, Gadget.lean:154). There is **no further axiom**: no symmetry, no
  continuity, and no normalisation beyond the ring-hom laws.
- **Gauge points are included (my check).** Fix a nonempty proper S' ⊂ S. Let r(A) be the rank of
  A.coeff flattened across S'|S'ᶜ.
  - r is invariant under mutual restriction and monotone, because local maps act as
    (⊗_{S'}L)·M·(⊗_{S'ᶜ}L)ᵀ.
  - r is additive: `Raw.add` puts the A-block and the B-block on disjoint coordinates (46-50), so
    the flattening is block diagonal.
  - r is multiplicative, since the flattening of a Kronecker product is a Kronecker product.
  - r(0) = 0 and r(1) = 1.

  So r is a monotone `RingHom` to ℝ. On wires, d_r(a,b) = 1 if S' separates a and b, and 0
  otherwise (cf. the manuscript, prices.tex:49).
- `dist f a b = log f(wire a b 2) / log 2` (Transport.lean:483-484). The following properties are
  all proved:
  - `price_wire`: f(wire a b n) = n^{dist}, for all n (515-527);
  - 0 ≤ dist ≤ 1 (506-513);
  - symmetry, dist(a,a) = 0, and the triangle inequality (488-534).

### 1.2 The claims
- **`Splitting d V`** (Transport.lean:546-558). Here d is a pseudometric and V is a family of
  functions F(c,j). Two conditions:
  - `wire`: F(c,j) = n^{d(c,j)} lies in V.
  - `split`: for every F ∈ V, every a,b with d(a,b) > 0 and every r > 0, there are u, v ∈ V with
    - F ≤ u + v pointwise;
    - u(a,·) ≤ F(a,·) and v(b,·) ≤ F(b,·);
    - for every c on an a–b geodesic (d(a,c) + d(c,b) = d(a,b)):
      u(c,j) ≤ F(b,j)·r^{d(c,b)} and v(c,j) ≤ F(a,j)·r^{−d(a,c)}.
- **`splits`** (776-836) states `Splitting (dist f) (family f)` for every monotone ring hom f. Here
  `family f` (740-742) is the set of functions (c,j) ↦ w·f(T placed with its first marked index at
  c and its second at j). T ranges over all tensors with two marked q-dimensional indices
  (`Marked`, `placePair`, 394-401), and w ≥ 0.
- **`busemann`** (838-842; abstract form 685-712). If c lies at fraction u along a–b and x lies at
  fraction u along s–t, then d(c,x) ≤ (1−u)·d(a,s) + u·d(b,t). The number u is any real. It is
  forced into [0,1] whenever the segment has positive length.
- **`unique_midpoint`** (844-848; 714-721). If c and x are both metric midpoints of a and b, then
  d(c,x) = 0.
- **`six_gap`** (CubeGadget.lean:48-49). The sites are 0..5 = A,B,C,D,M,N. The demand is
  wire(A,B)·wire(C,D) and the supply is the 8 wires AC, AM, CM, DN, BC, BN, CN, DM (16-23). For
  every monotone ring hom f there is an i with f(demand) < f(supply_i)^4. **In distances:**
  d_AB + d_CD < 4·max_{e ∈ supply} d_e.
- **`six_site`** (95-98) and **`six_packets`** (Packets.lean:30-41). There are b, C and a finite
  H ⊂ ℕ^8 with Σ_i h_i < 4b for every h ∈ H, such that for all z ≥ 1:

  (EPR_AB ⊗ EPR_CD)^{⊗bz} ≤ C·⊕_{h∈H} ⊗_i EPR_{e_i}^{⊗h_i z}  (qubit EPR pairs)

  `six_packets` repackages this as a `Packet` (Path.lean; I did not open it).
- **`square`** (238-243). There is a κ ∈ (1,2) such that, for every finite S, every spectral point
  and all a,b,c,d: d(a,c)² + d(b,d)² ≤ κ·(d(a,b)² + d(b,c)² + d(c,d)² + d(d,a)²).
- **`cube_site`** (361-365). The demand is all ordered antipodal EPR pairs on the 2^n-party cube,
  taken to the power bz. The supply is the ordered cube edges. The per-term budget is
  L·Σh < n·2^n·b, where L ≥ 1 is arbitrary and n ≥ k₀.

### 1.3 The duality theorem used
- **`strictComparison`** (Spectrum/Comparison.lean:215-257). Hypotheses:
  - the semiring is ordered, with monotone + and · (`hadd`, `hmul`);
  - 0 ≤ a for every a;
  - a ≠ 0 implies 1 ≤ a;
  - every a is ≤ some natural number;
  - y ≠ 0;
  - f(x) < f(y) for every monotone ℝ≥0-valued semiring hom f.

  Conclusion: there is C ∈ ℕ with x^r ≤ C·y^r for all r. This is Strassen's Vergleichssatz in its
  "strict gap ⇒ constant overhead" form. It is proved in-tree: adjoin y ≤ x, take a Positivstellensatz
  catalyst (`TensorSpectrum.catalyst_of_no_state`, not opened), then absorb the catalyst (`absorb`,
  91-132). Its hypotheses hold for `Tensor K S`: `exists_bound`, `zero_le` and `one_le` are at
  Rank.lean:363-377, and the monotonicity lemmas at Semiring.lean:331-335.
- **How an exact finite-power identity comes out** (`powered_gadget`, Gadget.lean:148-175). It runs
  in three steps:
  1. `uniform_margin` (27-57) takes the pointwise gap ∃i f(D) < f(W_i)^d. It uses compactness of
     the spectrum (`compact_points`, Comparison.lean:43-50) and a finite subcover to get one
     exponent pair (n, p) with p + L < d·n and ∃i f(D)^n < f(W_i)^p.
  2. `strictComparison` is applied with x = D^n and y = Σ_i W_i^p. This gives
     D^{nz} ≤ C·(Σ_i W_i^p)^z.
  3. `profile_bound` (78-144) expands the multinomial into a fixed menu H of rounded profiles.
     Here the k^z multinomial count is paid by (Π_i W_i)^{kz}, which uses the fact that the supply
     graph is connected (`six_connected`, CubeGadget.lean:27-44: ⟨2⟩ ≤ Π supply).

  So "bounded sum of local maps" means restriction from the direct sum C·⊕_h, which is exactly
  Strassen's form. **This is the standard theorem, applied to the same unrestricted class.**

## 2. Translation and test on known spectral points (Task 2; script and output in `numtest/splits_numtest.{py,out}`, my computation, exact rationals)

| claim (in d) | gauge points: all 31 cuts of 6 sites | star metrics θ_i+θ_j (102 θ, incl. all vertices, pair/triple-uniform, random) | mixtures of cuts (not spectral) |
|---|---|---|---|
| six_gap: d_AB+d_CD < 4·max_e d_e | holds; max ratio **2** (slack ≥ 2, e.g. S={A,C}) | holds; exact LP sup ratio **3**, at θ=(⅓,⅓,0,⅓,0,0) (A,B,D independent in the supply graph) | **fails**: the supply-graph metric (edges 1, AB=CD=2) is ½(δ_A+δ_ACM+δ_ABCM+δ_ADM+δ_ABCN+δ_ACDMN) and gives ratio 4 |
| busemann (all 6^6 tuples, u forced or u ∈ {−3,−1,0,⅓,½,1,2,7}) | 0 violations in 2,170,368 instances | 0 violations in 2,155,746 | ℓ1 square δ_{ab}+δ_{ad}: 24 violations |
| unique_midpoint | 0 violations | 0 violations | ℓ1 square: 8 violations (b and d are both midpoints of a,c, with d(b,d)=2) |
| square (quadratic, needs κ<2; linear, needs <4) | 1; 2 | 1; 2 | ℓ1 square: 2; 4 |

**Why the known points pass (I infer).**
- A cut metric is {0,1}-valued. If d(a,b) = 1, the geodesic conditions force u ∈ {0,1}, which
  means c ≡ a or c ≡ b. If d(a,b) = 0, every point involved collapses. So `busemann` and
  `unique_midpoint` hold trivially.
- For a star metric, c lies inside a segment only if θ_c = 0. Two such midpoints have
  d(c,x) = θ_c + θ_x = 0.
- In `six_gap`, the failing case forces C and M to be two midpoints of AB with d(C,M) = 0 after
  d(M,N) = 0. This configuration needs a genuinely ℓ1 (non-unique-geodesic) metric. Such a metric
  is a mixture of cuts, never a single cut or a star.
- The threshold exponent is 2 for the gauge points and 3 for the quantum functionals. The Lean
  needs 4, the routing cost. **The statement is strict but not tight on any known point.**

The inequalities are not preserved under convex combinations (third column). That is harmless,
because the spectrum is not convex.

## 3. Argument: what proves `splits` and `six_gap` (Task 3)

All of the following were read to the bottom.

**Explicit restrictions used.** Each is a `Restricts` with written local maps. I checked every
coefficient identity by hand.
1. `wire_triangle` (Transport.lean:196-199):
   EPR_ac ≤ EPR_ab ⊗ EPR_bc (join the labels at b, `shared_join` 172-194). This gives the
   triangle inequality.
2. `six_connected` (CubeGadget.lean:27-44): ⟨2⟩ on all 6 sites ≤ Π supply, via a spanning tree.
3. `exterior` (Transport.lean:23-143): the fermionic anticommutator. On the subsets of size l−1 of
   [q] (dimension H), with neighbouring levels of dimension P ≤ rH and M ≤ H/r (the level is chosen
   to maximise |level|/r^l):

   c_k c_i† + c_i† c_k = δ_{ik}·Id_H

   The identity holds over ℤ, so in every characteristic.
4. `child_sum` (425-435): T_{c,j} ⊗ EPR_ab^H ≤ child_U ⊕ child_V. Here
   child_U(i,…,h_a,h_b) = Σ_k U(i,k,h_a,h_b)·T(k,…), and U + Vᵀ = δ_{ik}δ_{h_a h_b} by (3).
   The proof applies a coordinate pullback to `array_sum`, the fact that a sum of arrays is a
   restriction of their direct sum. **This is the reverse ("convexity") direction.** A q-index
   sitting at c, together with an H-dimensional catalyst pair a–b, splits into two branches.
5. `child_here` (437-451): child at (a,j) ≤ T_{a,j} ⊗ EPR_ab^H. Site a applies the kernel and
   site b copies the catalyst index.
6. `child_cross` (453-471): child_{LD} at (c,j) ≤ T_{b,j} ⊗ EPR_ac^H ⊗ EPR_cb^P. Site a forwards
   its catalyst index to c through EPR_ac, site c applies L, and site b applies D.

**The interpolation step (`split`, 792-836).** Divide by the catalyst price H^{d(a,b)}. If c lies
on an a–b geodesic, H^{d(a,c)}·(rH)^{d(c,b)}/H^{d(a,b)} = r^{d(c,b)}, so
F(c) ≤ r^{d(c,b)}F(b) + r^{−d(a,c)}F(a). Choosing r gives F(c) ≤ 2·F(a)^{1−p}F(b)^p, i.e. log F is
convex along geodesics up to +1.
- `one_segment` (671-681) applies this to F = wire of dimension 2^n and lets n → ∞ (`slope`) to
  remove the +1.
- `halve` (622-654) iterates the split k times on the swapped family, and `busemann` (685-712)
  sends k → ∞.
- `unique_midpoint` is busemann with p = ½ and (s,t) = (a,b).
- `six_gap` (50-91) is then elementary. Suppose the gap fails. The triangle inequality gives
  d_AB = d_CD = 2l. Then M and N are both midpoints of CD, so d(M,N) = 0. Next C and M are both
  midpoints of AB, so d(C,M) = 0. This forces l = 0, so every supply wire has price 1, which
  contradicts f(⟨2⟩) = 2 ≤ Π f(supply).

**First step that is not an explicit restriction:** `strictComparison` inside `powered_gadget`.
It is standard and is applied to the same class (all monotone ℝ≥0-valued homs, which contains the
gauge points). Everything upstream of it is restriction, ⊕, ⊗ and real analysis.

I found no gap in this chain. `TensorSpectrum.exists_power_of_monotone_multiplicative` (used by
`price_wire`) and the Positivstellensatz catalyst were not opened. Both are standard statements.

## 4. Direct cut check of the conclusion (Task 4; my computation)

- **Source graph and multiplicities.** The source is the 8 supply pairs above, with multiplicity
  h_i·z in term h, and C·|H| terms in all. The target is AB and CD, each with multiplicity b·z.
  The H in `six_site`/`six_packets` is existential, so the gauge condition can only be tested in
  the form "max_{h∈H} cap_S(h) ≥ b·dem_S for every cut S".
- **Every cut passes.** Every cut that separates a demand crosses at least one supply edge. A term
  that puts dem_S·b ≤ 2b < 4b on one crossing edge meets that cut. So **no refutation is
  possible.**
- **Tightest cuts.** {A,C,M} and {A,D,M} each cross 3 supply edges and both demands (ratio 3/2).
- **Single-term LP.** Minimise Σh subject to all 31 cuts. The value is **exactly 4**, attained by
  h = AC+CM+BC+DM. The dual certificate is the cut mixture ½(δ_A+δ_ACM+δ_ABCM+δ_ADM+δ_ACN), whose
  value is 4. So any one term with Σh < 4b fails some cut. The saving exists only because a
  constant number of terms covers different cuts, and z → ∞ makes each term's failure exponential.
  - Under LOCC (one state, per-cut entanglement monotone, two-commodity flow = cut), the same LP
    says no saving is possible.
  - Restriction to a direct sum is a different resource. Branching is coherent and no
    communication is used. The known spectral points do not exclude it: quantum functionals
    alone need only Σh ≥ 3b per term (vertex-cover LP = 3).
  - This is consistent with the known separation between rank-type and min-cut bounds. Matrix
    multiplication (the triangle graph) has rank 7 < 8 only through sums.
- **Square placement** (CubeGadget.lean:264, M→a, N→c). The crossing diagonals of a 4-cycle are
  built from its sides. The single-term LP is again 4, and the per-cut requirement is ≤ 2.
- **Cube (`cube_site`, analytic).**
  - Gauge points: a cut crosses at most N = 2^n ordered antipodal wires, so a term needs
    ≥ N·b units on its cut.
  - Quantum functionals: by minimax, an averaged term needs vertex loads ≥ 2b, so Σh ≥ N·b.
  - Routing needs n·N·b.
  - The claimed budget n·N·b/L lies in the window [N·b, n·N·b) exactly when L < n. The Lean picks
    n = 2^k with L²(2κ)^k < 4^k (352-359), so L < √n.

  Consistent.

## 5. Children

| name | file:line | statement | role | weight |
|---|---|---|---|---|
| `strictComparison` | Spectrum/Comparison.lean:215 | gap at all spectral points ⇒ x^r ≤ C y^r | duality | standard (Strassen Vergleichssatz) |
| `compact_points`, `uniform_margin`, `profile_bound`, `powered_gadget` | Comparison.lean:43; Gadget.lean:27, 78, 148 | gap ⇒ finite menu H, budget < d·b | packaging | glue (read) |
| `exterior`, `anticommutator` | Transport.lean:123, 77 | fermionic CAR on adjacent exterior levels, with dimension ratios r and 1/r | algebraic engine | core (read; correct) |
| `child_sum`, `child_here`, `child_cross` | Transport.lean:425, 437, 453 | the three explicit restrictions of §3 | source of convexity | core (read; identities checked) |
| `splits`, `busemann`, `unique_midpoint` | Transport.lean:776, 838, 844 | spectral wire metrics are Busemann convex | new structural theorem | core (read to the bottom) |
| `six_gap`, `six_site`, `six_connected` | CubeGadget.lean:48, 95, 27 | §1.2 | compiler gadget | core (read) |
| `square`, `placed_bound`, `squared_gap` | CubeGadget.lean:238, 133, 192 | κ < 2 quadrilateral inequality | feeds the cube | core (read) |
| `cube_gap`, `cube_site`, `Cube.energy_bound`, `cube_connected` | CubeGadget.lean:305, 361; Path.lean | Enflo-type energy bound ⇒ cube packet | diagonalisation side | core (energy_bound not opened) |
| `place`, `place_add_le`, `place_wire` | Place.lean:497, 527, 541 | merging sites is monotone and multiplicative, and subadditive on ⊕ | transfer | glue (statements read) |
| `price_wire` | Transport.lean:515 | f(wire n) = n^d | glue | standard |

## 6. Oddities

1. **No refutation (the required test).** Every gauge point satisfies `six_gap`, `busemann`,
   `unique_midpoint` and `square`. The gap is strict with slack, at most ratio 2 against the 4
   required. This is not a near miss: the property is invisible on cut metrics.
2. **ESCALATE (E4, re-aimed E3).** The load-bearing new mathematics is the short argument in
   Transport.lean:23-143 and 383-471 plus 593-721. Together with Strassen duality it gives a coded
   saving that **no single tensor-product term can realise** (single-term LP = 4, §4). The question
   for an expert, ten minutes: does the restriction child_sum + child_cross
   ("T_c ⊗ EPR_ab^H ≤ T_b⊗EPR_ac^H⊗EPR_cb^{rH} ⊕ T_a⊗EPR_bc^H⊗EPR_ca^{H/r}" for c on a geodesic)
   hold? I checked it and it does. Is "every spectral wire metric is Busemann convex" a known or
   at least believable theorem? It is consistent with the manuscript's stronger CAT(0) claim
   (curvature.tex:1-40, 195-219; compressor.tex:214-232). The Lean takes a shorter route than the
   manuscript: no geodesic extension and no ultralimits.
3. `busemann` lets u be an arbitrary real. This is harmless, because the hypotheses force
   u ∈ [0,1] unless a segment is degenerate.
4. The manuscript's motif lemma (compressor.tex:214-224) uses squared, weighted energies (31/16).
   The Lean's `six_gap` uses the cruder max-form with exponent 4, so the two differ in form. Only
   the Lean form is on the route.
5. Junk values: `dist` uses `Real.log` of f(wire) ≥ 1, which is never 0 or negative
   (`price_bounds`, 498-504). None seen.

## 7. Status

| link | status |
|---|---|
| Tensor, Restricts, ⊕, ⊗, order, wire, dist | read in full |
| gauge points are admissible homs | my check (§1.1) |
| price_wire, triangle, nonneg, ≤ 1 | read |
| exterior / CAR | read, correct |
| child_sum / child_here / child_cross | read, identities checked by hand |
| splits → busemann → unique_midpoint (real analysis) | read, correct |
| six_gap, six_connected, six_site | read, correct |
| square, placed_bound, squared_gap | read (algebra not re-derived) |
| cube_gap / cube_site | read; Cube.energy_bound statement only |
| powered_gadget, uniform_margin, profile_bound | read |
| strictComparison | top level read; catalyst/Positivstellensatz internals not opened (standard) |
| numeric tests: cuts, stars, mixtures, LPs | done, numtest/splits_numtest.{py,out} |

**Verdict: CONSISTENT WITH ALL KNOWN SPECTRAL POINTS.**
- A universal bound is provable because `busemann` follows from explicit restrictions (a fermionic
  catalyst splitting), not from an extra axiom.
- The known points satisfy it vacuously, since their geodesics are degenerate.
- The six-site saving lives entirely in the bounded direct sum, which gauge points cannot detect
  term by term.

## 8. Coverage

Read:
- Spectral/Semiring.lean (full); Spectral/Wire.lean (full); Spectral/Transport.lean (full,
  1-851); Spectral/CubeGadget.lean (full); Spectral/Packets.lean (full);
- Spectral/Place.lean:480-547; Spectral/Rank.lean:340-380;
- Spectrum/Gadget.lean (full); Spectrum/Comparison.lean (full);
- PROTOCOL, NODE-ROOT, NODE-HARD, NODE-COMPILE;
- manuscript curvature.tex:1-60 (plus grep hits), prices.tex:40-60, compressor.tex:146-232.

Not opened: Spectral/Path.lean (`Packet`, `Cube.energy_bound`, `cube_connected`), the rest of
Place/Rank, and the TensorSpectrum/* internals (`catalyst_of_no_state`,
`exists_nnreal_character_of_nonempty_stateSet`, `catalytic_power_iteration`,
`exists_power_of_monotone_multiplicative`).
