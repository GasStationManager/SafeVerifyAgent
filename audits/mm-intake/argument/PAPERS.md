# Informal-side intake: claimed omega = 9/4

Scope: what the manuscripts claim and how, so the Lean can be aligned against it. The sources are
read-only and untrusted. Nothing was compiled or executed except two small numeric checks I wrote
myself (section 4). Paths below are relative to `/home/user/openai/math/preprints/`.

Short names:
- (A) `The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/*.tex`: the lower-bound paper.
- (B) `Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/*.tex`: the geometric framework.
- (C) `Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/build/`.
- (D) `Complex-Matrix-Multiplication-Below-2.258-and-Rectangular-Bounds-September-24-2026/build/`.
- (E) `Matrix-Multiplication-Nine-Fourths-October-2-2026/build/paper.tex`. This paper was not on the brief's list, but (A) cites it as `nine` for the 9/4 upper bound over C, so I read it in full (1023 lines).
- (P) `Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026`. (A) depends on it (`oaP`). I only grepped it for the cited theorems.

---------------------------------------------------------------------------------------------------

## 1. The papers: main theorems, models, dates, formalisation claims

### (A) "The matrix multiplication exponent is nine fourths", Nov 24 2026
- **Theorem 1.1 (thm:square, intro.tex):** "Over every field F, the exponent of square matrix
  multiplication is omega_F = 9/4."
- **Model (intro.tex):** "omega_F is the infimum of the real numbers s for which two n x n matrices can be
  multiplied in O_{F,s}(n^s) scalar operations. We use formal arithmetic circuits. Their inputs are
  independent variables, their constants lie in F, and their gates can add, subtract, multiply or
  divide by a nonzero rational function. Each output must agree with the corresponding entry of the
  product as an identity of rational functions. This convention applies also over finite fields."
  **Divisions are allowed.**
- **Corollary 1.2 (cor:tight):** "For every n>=2 and every field F, the geometric border rank of T_n is
  at least n^{9/4}, and the asymptotic rank of T_n over F equals n^{9/4}. Every formal arithmetic
  circuit over F for this product has at least ceil(n^{9/4}/2) nonscalar multiplication or division
  gates."
  - Rank: the minimal number of products in a bilinear algorithm over F.
  - Geometric border rank: Zariski closure over F-bar.
  - Asymptotic rank: lim rank(T^{⊗j})^{1/j} over F.
- **Corollary 1.3 (cor:rectangular):** "For all positive integers a,b,c, the geometric border rank of
  T_{a,b,c} and its asymptotic rank over F are at least max{ab,bc,ca,(abc)^{3/4}}. Over every field,
  1/2 <= alpha_F <= 2/3."
  - **(A) does NOT claim alpha = 1/2 or the exact rectangular formula.** It proves only
    alpha <= 2/3, from 3(2+beta)/4 <= 2.
- **Upper bound:** not proved in (A) as a new result. The intro says: "The 9/4 upper bound was
  established over C by [nine = (E)] and over every field by Amanov, van den Berg and Zuiddam [abvz,
  arXiv:2610.30054], following Lü's extension to arbitrary characteristic [lu, arXiv:2610.18914]."
  - The proof of Theorem 1.1 (obstruction.tex) ends: "The upper bound over every field is due to
    Amanov, van den Berg and Zuiddam."
  - contact.tex, around line 683, also re-derives omega_F <= 9/4 from the tripod inequality
    (see section 2).
- **Lean (per README):** "The Lean development proves the square exponent 9/4 for **division-free**
  circuits computing formal polynomial identities over every field. The scope document also states the
  formalized dual and rectangular exponents." The link is
  `lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L11-L12`.
  - The manuscript itself never mentions Lean.

### (B) "Euclidean geometry in the asymptotic spectrum of tensors", Nov 24 2026
- **Theorem 1.1 (Euclidean prices):** "Let k be any field and K any real Hilbert space. There is a
  compatible assignment H(T;x) to every tensor over k and every placement x of its indices in K with
  the following properties."
  1. "A binary wire between u and v costs ||u-v||. More generally, H(Delta_S(q)) = W(S) log_2 q," where
     W(S) is the mean width, normalised so that a segment has its length.
  2. For each finite S of positive diameter, H = W(S) log_2 F_S for a spectral point F_S.
  3. H depends only on the distances and is 1-homogeneous.
- **Theorem flats (thm:flats):** "Over every field there is a spectral flat of every positive finite
  dimension."
  - The proof is by contradiction, via port graphs, tagged-permutation compression and a final
    "diagonal argument" on a universal weighted computation. Its precedent is cited as Williams' "faster
    algorithms imply lower bounds".
- **Theorem flatlaw (ew.tex:161):** "Suppose R^D embeds isometrically in a spectral space. For every
  nonempty finite set V, the price of its binary diagonal is delta(V) = W(V)."
- **Relevance to matrix multiplication:** Euclidean flats give ratio 2 for MM. The intro of (A) says
  "Prices coming from Euclidean flats give ratio two [oaG]. A different geometry is needed to reach 9/4."
  So (B) supplies tools (the CAT(0) extension, joint convexity, spectral comparison, Tag, ports,
  oracle descent), not the number 9/4.
- **Lean (per README):** "On a convex Euclidean chart with jointly convex diagonal prices, the formal
  development identifies the price of a shared bit with the normalized mean width." That is a
  conditional form of thm:flatlaw. **It does not include the existence of flats (thm:flats)**, which is
  the hard part. The link is `SpectralFlatLaw.lean#L98-L104`.

### (C) "Staggered extraction for exact matrix multiplication over every field", Sep 24 2026
- **Theorem 1.1:** "Over every fixed field F, the arithmetic exponent of square matrix multiplication
  satisfies omega_F < 2.371054886006746 < 2.371054887."
- **Model:** "O(n^{tau+o(1)}) scalar additions and multiplications."
- **Method:** a laser method on CW_5 (Coppersmith–Winograd tensor with q = 5), with strands of length
  8 split into 4, 2 and 1, joint extraction across depths, and staggering. It is certified by a Python
  interval verifier with mpmath (`verification/scripts/verify_parameters.py`). The README says the
  verifier checks "finite certificates, not the tensor constructions or limiting arguments".
- **Contains nothing about 9/4.** There is no Lean claim in the README or the tex. `lean/docs/107.md`
  lists it as an accompanying paper.

### (D) "Complex Matrix Multiplication Below 2.258 and Rectangular Bounds", Sep 24 2026
- **Theorem 1.1:** "Over C, the arithmetic matrix-multiplication exponents satisfy
  omega < 1129/500 = 2.258, alpha > 0.465, w(0.709) < 2.092," where w(k) = omega(1,k,1).
- **Transfer corollaries:**
  - Corollary cor:characteristic-transfer (08-comparison.tex:318) gives the square bound and the
    k = 0.709 bound for char 0 and for every positive characteristic outside an **uncomputed finite
    set S of primes**.
  - The alpha bound holds in char 0 only. The paper says: "No dual-exponent transfer in positive
    characteristic is asserted."
- **Method:**
  - A group-tensor "pairwise separation lemma" (Behrend-style).
  - The CW tensor with border rank 3.
  - Viscosity-solution comparison for an attainable-value function, plus a polynomial barrier.
  - An exact numerical certificate (C++/GMP replay; the inputs include an 18 MB file `qP780_gmp`).
  - The rectangular bounds come from label trees and entropy certificates.
  - The reproducibility section says: "These programs are not a proof-assistant formalization."
- **Contains nothing about 9/4.**

### (E) "An Upper Bound of 9/4 for the Matrix Multiplication Exponent", Oct 2 2026
- **Theorem 1.1:** "For every eps>0, two n x n complex matrices can be multiplied using O_eps(n^{9/4+eps})
  arithmetic operations. In particular, omega <= 9/4."
- The field is **C**. The concluding Remark says the coefficients can be taken in a number field.
- There is no Lean statement in its README.

### `lean/docs/107.md` (scope note)
- It claims, over every field: omega(F;1,1,1) = 9/4 and alpha(F) = 1/2.
- It also claims the exact formula omega(F;a,b,c) = x+y+[max(0,(x+y)z-xy)]^2/(4xyz).
- Model: "counts additions, subtractions, and multiplications in **division-free** programs and
  requires formal polynomial identities even over finite fields."
- The comparators are in `ComparatorChallenges/MatrixExponent.lean` L106-107, L110-118 and L121-131.
- **Mismatch 1.** No manuscript states alpha = 1/2 (upper bound on alpha) or the exact rectangular
  formula. (A) proves only alpha <= 2/3 and the lower bound max{ab,bc,ca,(abc)^{3/4}}.
- **Mismatch 2.** (A) allows divisions, while the Lean model is division-free. The Lean model is the
  weaker model for a lower bound, so this mismatch is harmless in that direction.

---------------------------------------------------------------------------------------------------

## 2. The upper bound omega <= 9/4

### Which paper claims what
- **(E) claims omega <= 9/4 over C.**
- (D), at 2.258, and (C), at 2.371055, are earlier and weaker results from the same group, dated
  Sep 24. Each is subsumed by (E) over C. (C) remains the best bound over all fields that comes from
  this group's own papers.
- 9/4 "over every field" is attributed, in (A), to **external** preprints:
  - Lü (arXiv:2610.18914), who is said to prove the separation step in arbitrary characteristic.
  - Amanov–van den Berg–Zuiddam (arXiv:2610.30054), who are said to give the bound over every field.
  - I cannot check these citations: their arXiv numbers are later than my information.
- So: yes, one paper, **(E), claims 9/4 only over C**. None of the four listed papers (A)–(D) proves
  9/4 over every field in its own text. (A) does contain an internal re-proof via the tripod
  inequality (described below).

### The proof in (E), in about 900 lines

**Spectral framework.**
- A tensor character is an additive, multiplicative, restriction-monotone map lambda with
  lambda(1) = 1, i.e. Strassen's spectral point.
- Lemma 2.1 ("Detecting characters", proved in the appendix by Hahn–Banach-style separation and
  Schauder–Tychonoff): if k < d^nu, then some lambda has lambda(T_d) >= k. Here nu = inf log_n R(T_n).
  This is Strassen's duality, reproved.
- Write lambda(B_X(m)) = m^{p_X}, where B_X(m) = x Σ y_i z_i is an oriented dot product, and similarly
  for B_Y and B_Z.
- Since T_m = B_X(m) B_Y(m) B_Z(m), we get lambda(T_m) = m^{3t} with t = (p_X+p_Y+p_Z)/3.
- **Goal: show t <= 3/4 for every character.**

**Prop 3.1, Finite separation (the key new idea).**
- Input: A = Σ_h A_h, where the A_h share the X leg and have disjoint, matched Y_h and Z_h sectors.
- Claim: 5M copies of A degenerate to ⊕_h A_h ⊗ B_X(M).
- Method:
  1. A Fourier projection with phases ζ^{2rg}, ζ^{r(u-h)} and ζ^{r(-v-h)} keeps the terms with
     u - v + 2(g-h) = 0.
  2. The weights w(X_{a,g}) = g², w(Y_{h,b,u}) = hu - h², w(Z_{h,c,v}) = -hv give total weight (g-h)².
  3. The weight-0 part is the full direct sum, with each block getting its own copy of X.
- This needs roots of unity of order 5M, which is why the result is over C.
- **I checked the phase and weight algebra: it is correct.**

**Cor 3.2, Shared-leg entropy inequality:**
lambda(T) >= e^{p_X H(q)} ∏ lambda(T_i)^{q_i}.

**Profile.**
- Let C(a,b) be the polynomial-multiplication tensor, with R = a+b-1.
- The profile is P(a,b) = (∏_{π∈S_3} lambda_π(C(a,b)))^{1/(6t)}.
- Basic properties: P(1,b) = b, P(a,b) = P(b,a) and P(a,b) <= (a+b-1)^{1/t}.

**The two polynomial inequalities.**
- Lemma 4.1, Discrete concavity: 2P(a,b) >= P(a,b+1) + P(a,b-1). The proof uses the determinant
  filtration D = uw - vs.
- Lemma 4.2, Shifted tripling: P(a,3h+a-1) >= 3P(a,h). The proof is a three-sector degeneration.

**Lemma 5.1, Diagonal growth (pure combinatorics):** these properties imply P(a,a) >= a^{4/3}.

**Where 9/4 comes out (proof of Thm 1.1):**
- a^{4/3} <= P(a,a) <= (2a-1)^{1/t} forces t <= 3/4.
- Hence lambda(T_d) <= d^{3t} <= d^{9/4} for every character.
- Lemma 2.1 then gives nu <= 9/4.
- In short, **the 4/3 in the diagonal growth lemma, together with 3t, gives 9/4.**
- Sanity check: I verified the four profile properties for the flattening-rank characters
  (t = 2/3, P = sqrt(ab(a+b-1))). They hold.

**Rectangular upper bound.** No paper in the set derives the exact rectangular formula. (A) cites
Uznański (arXiv:2610.10494) and [abvz] for "the rectangular version", which gives alpha >= 1/2.

**Internal re-derivation in (A).**
- Prop tripod (boundary.tex:15) states D(a) >= D_*(a) = Σa_i - (Σ1/a_i)^{-1}. Here D is the
  common-label rate of three sites with pairwise distances a_i + a_j.
- AM–HM gives D_* >= (8/9)Σa_i.
- Hence every spectral point gives T_n value n^{2Σa_i} <= n^{9/4}.
- contact.tex:683-703 says: "The unconditional inequality of Proposition tripod gives a geometric
  proof of the known square upper bound."
- The first half of Prop tripod is proved in contact.tex sec:profiles–sec:energy from the
  polynomial-multiplication profile. It uses Lü's interpolation form (contact.tex:107).

---------------------------------------------------------------------------------------------------

## 3. The lower bound omega >= 9/4 in (A)

### Architecture: a proof by contradiction through network complexity, not a direct spectral lower bound

1. **Thm 2.2, Volume of list distinctness (thm:many), unconditional.**
   - Statement: vol_k(D_w^{⊗t}) > t·n_w·w^σ for 1 <= t <= 2^w over a finite field k.
   - D_w tests whether 2^w words of 2w bits are pairwise distinct; n_w = 2w·2^w.
   - The proof (list.tex) is a dichotomy:
     - In fields "without ports" it uses Lemma uniform-demand (CAT(0) spectral-space distances), the
       Product theorem [(P), Thm prod:main] and the graph entropy bound [(P), cor:graph-entropy].
     - In fields "with ports" it uses the exact batch lower bound [(P), Thm thm:batches]:
       vol((U_n^*)^{⊗k}) > k·n^{1+δ}. Here U_n^* is a signed-counting tensor of a universal machine.
       It also uses oracle descent [(B), prop:oracle-descent].
2. **Thm 2.1, Compression of tensor powers (thm:shaving), conditional on omega_k < 9/4.**
   - Statement: every trivalent network of size m <= n^{1.05} with e >= n exterior bits has a power
     V^{⊗d}, with d = n^{o(1)}, of size <= d(m·h^{-γ} + e·h^η).
3. **Prop 2.3:** iterate (2) J times on Batcher's sorting network for D_w. The volume per bit becomes
   O(w^η) < w^σ, contradicting (1). So omega_k >= 9/4 over finite k.
4. **Lemma 2.4 (bilinearize), 2.5 (specialize):** pass to an arbitrary F through a single bilinear
   identity whose coefficients are reduced to a finite residue field.

### Where 9/4 enters
**Thm motion (motion.tex:53):** "If such a family exists, square matrix multiplication over F has
exact rank at least n^{9/4} for each side n." Here "such a family" is a nonconstant family of sites
x_z over a valued field K_0 satisfying the disk comparisons.

The steps:
1. Prices on a four-tip tree.
2. The collision argument and the rectangular decoder (Lemma secondary). This uses the
   **upper bound** that half-width multiplication (n × √n × n) has rank N^{1+η}.
3. These give D(1,1,b) - D_*(1,1,b) -> 0 as b -> ∞ on a tangent tripod.
4. The rigidity half of **Prop tripod** gives D(1,1,1) = D_*(1,1,1) = 3 - 1/3 = **8/3**.
5. The tripod with unit arms gives price(T_n) = 6·log n <= (8/3)·log r, so r >= n^{6/(8/3)} = n^{9/4}.

The rest of the chain, under omega_F < 9/4:
- Thm motion rules out moving families.
- Synchronization (Thm sync) and Simultaneous pricing (Cor sharedprice) follow.
- Sphere prices (Thm sphere): fermionic "sphere tensors" attain the transport bound.
- Incidence inequality (Thm incidence).
- Conditional stable sorting (Thm sort), with exponent p < 2.
- Local concentration (Lemma local, with local-plant, local-motion and core-width).
- Compression of a tensor power (Lemma macro).
- These give Thm shaving.

**The obstruction is not a single new explicit functional.** It is a hypothetical spectral space
with a CAT(0) extension, plus "sphere tensors" and network compression. The spectral points are used
non-constructively.

### Barriers and known results: what the paper says
**Laser-method and irreversibility barriers.** history.tex says these barriers "address algorithms
that pass through specified intermediate tensors [limits, irreversible]". It also says ABvZ "proved
that 9/4 is optimal for a specified set of degenerations and combination rules [abvz, Thm 5.4].
Theorem 1.1 gives the matching lower bound for unrestricted arithmetic circuits."

**Known rank lower bounds.**
- The paper cites Bläser 5/2·n² - 3n, Landsberg 3n² - o(n²) and Landsberg–Michałek 2n² - log n - 1.
- It adds: "A constant factor above n^2 disappears on taking roots."

**Strassen's conjectures.**
- consequences.tex says explicitly that the result **refutes Strassen's tight-tensor conjecture**
  [Strassen1994, Conj. 5.3]: "Strassen's conjecture for tight tensors predicts asymptotic rank n^2 in
  this case. Corollary 1.2 gives n^{9/4}."
- It does not mention that this also refutes the asymptotic rank conjecture.

**Conflict with a cited preprint.** The paper says it contradicts Sun's preprint (arXiv:2610.13971v1):
"At n=2^8 the proposed upper bound is 2^17 and our lower bound is 2^18."

**Not mentioned at all** (grep for Efremenko, Garg, barrier, superlinear, Baur, natural, Raz: no hits
besides the above):
- The EGOW and GMOW barriers for flattening and rank methods.
- That omega > 2 refutes the widely believed conjecture omega = 2. The intro only states the
  conjecture and "We show that the arithmetic exponent exceeds the exponent of the output size by
  exactly one quarter."
- That ceil(n^{9/4}/2) gates is roughly N^{1.125} in N = 2n² inputs. That would be the first
  superlinear general arithmetic-circuit lower bound for an explicit constant-degree polynomial map.
- **That Theorem 2.2 is, by itself, an unconditional superlinear lower bound.** Take t = 1:
  element distinctness needs trivalent tensor-network volume n·(log n)^σ over F_p. Boolean circuits
  embed in such networks with linear overhead (the proof of Prop 2.3 does exactly this). So this gives
  a Boolean circuit lower bound of n(log n)^σ for an explicit function. That is beyond the known
  explicit bound of about 3.1n.
- Note on EGOW/GMOW: the method is not a flattening or rank method, so those barriers do not formally
  apply. The paper does not argue this.

---------------------------------------------------------------------------------------------------

## 4. Consistency checks on paper

### (i) The rectangular formula f against published data
I wrote `chk.py` in the scratchpad and ran it on random points and a grid.

**Values of f:**

| Point | f | Comparison |
| --- | --- | --- |
| (1,1,1) | 2.25 | |
| (1,1,1/2) | 2 | so alpha = 1/2 |
| (1,1,0.75) | 2.0833 | |
| (1,1,2) | 3.125 | <= 3.2503, the published upper bound: OK |
| ω(1,0.709,1) | 2.0616 | < 2.092 from (D): OK |

**Against published lower bounds (all fine):**
- alpha = 0.5 >= 0.321334 (published).
- f >= 2 everywhere.
- f >= x+y everywhere (flattening bound).
- f >= 3(x+y+z)/4 everywhere ((A)'s Cor 1.3): no violations in 2·10^5 samples.
- f is midpoint-convex (0 violations) and degree-1 homogeneous, as an exponent function must be.
- Every published upper bound (Coppersmith, Le Gall–Urrutia, VXXZ/ADVXXZ, (C), (D)) is >= f, because
  all are >= 2.37 at the square and >= 2 at alpha.

**Conclusion:** f is never above a published upper bound and never below a published lower bound.

**Observation:** f equals, to grid precision,

sup over tripod arms a of [x(a1+a2) + y(a2+a3) + z(a3+a1)] / D_*(a).

So the exact formula is what (A)'s tripod equality D = D_* would give for all shapes. But (A) only
states the weaker Cor 1.3. For example, at (1,1,0.75), (A) proves >= 2.0625 while f = 2.0833. The
lower-bound half of the Lean rectangular claim has **no manuscript counterpart**.

### (ii) Small and explicit cases
**Exact-rank claim r >= n^{9/4}:**

| n | n^{9/4} |
| --- | --- |
| 2 | 4.76 |
| 3 | 11.8 |
| 4 | 22.6 |
| 5 | 37.4 |
| 6 | 56.3 |
| 8 | 107.6 |
| 10 | 177.8 |
| 12 | 268 |

- Each is below the known ranks: 7, 23, 47–49, 93, 153, 343, and so on.
- Every explicit finite identity has exponent log_n r > 2.77, for example:
  - Strassen: 2.807.
  - ⟨3,3,3;23⟩: 2.854.
  - ⟨4,4,4;47⟩: 2.777.
  - Pan 70: 2.795.
  - Bini: 2.78.
  - Schönhage: 2.55.
- Direct-sum constructions only certify tau with Σ(abc)^{tau/3} <= r, where tau > 2.37. That is
  automatically compatible with 9/4.
- I know of no explicit finite identity or border identity giving an exponent below 2.25.
- **The claim contradicts no published theorem.** The only stated conflict is with Sun's v1 preprint,
  which the paper itself raises.

**The small-n checks are uninformative:**
- n^{9/4} exceeds Bläser's 2.5n² - 3n only for n >= 40.
- It exceeds Landsberg–Michałek's border bound 2n² - log n - 1 only for n >= 16.
- The circuit bound n^{9/4}/2 exceeds about 2n² only for n >= 257.

### (iii) "ceil(n^{9/4}/2) nonscalar mult/div gates"

| n | bound |
| --- | --- |
| 2 | 3 |
| 3 | 6 |
| 4 | 12 |
| 5 | 19 |
| 6 | 29 |
| 7 | 40 |
| 8 | 54 |
| 9 | 71 |
| 10 | 89 |
| 11 | 111 |
| 12 | 135 |

- These sit far below the trivial n³ and below the known ranks.
- Lemma bilinearize gives rank_{F-bar} <= 2q, the standard factor 2 between multiplicative and
  bilinear complexity. Its proof (dual numbers u² = v² = 0) looks correct.
- In the division-free Lean model this is the same quantity without division gates.

---------------------------------------------------------------------------------------------------

## 5. Named results on the route, in order (A unless marked)

1. Thm square (intro): omega_F = 9/4.
2. Thm 2.1 **shaving** (obstruction): conditional compression of tensor powers. Proved in shaving.tex.
3. Thm 2.2 **many**: unconditional list-distinctness volume bound. **Relies on (P) Thm thm:batches,
   (P) Thm prod:main, (P) cor:graph-entropy, (B) prop:oracle-descent, (B) def:tag and (B) def:ports.**
4. Prop 2.3 finitefield: finite-field lower bound, via Batcher plus iteration of (2) against (3).
5. Lemma 2.4 bilinearize: rank <= 2q.
6. Lemma 2.5 specialize: Zariski/Nullstellensatz reduction to a finite field.
7. Cor tight and Cor rectangular (consequences.tex).
8. Background (background.tex) **cites (B) for**:
   - the CAT(0) extension (thm:geometry);
   - joint convexity (prop:joint-convexity);
   - ultralimits (sec:limits);
   - Zariski-closed price sublevels and field-extension invariance (sec:spectra);
   - strict spectral comparison (lem:spectral-comparison).

   These are stated without proof in (A).
9. Lemma uniform-demand: ports dichotomy, case without ports.
10. Thm extension (price extension test), Lemma geodesic (geodesic determination and submean),
    Lemma pinning (prices.tex). thm:extension builds on (B) thm:extension.
11. Thm gauss (Gauss lift) and Lemma star (specialization and star inequality) (valued.tex).
12. **Thm motion**: a nonconstant family gives rank >= n^{9/4} (motion.tex).
13. **Prop tripod**: D >= D_*, plus rigidity of equality.
    - Lemma secondary: decoder with short rows. **Uses the upper bound alpha >= 1/2.**
    - The two-copies collision argument (boundary.tex).
14. Lemma continuum-profile and **Prop profile-rigidity** (contact.tex). These use Lü's Prop 2.1.
    Then Lemma increasing-returns, continuum-energy and energy-compare; the strong minimum principle;
    and **Cor extremal-price** (all wire lengths 3/4 at a maximising point).
15. **Thm sync** (synchronization) and Cor sharedprice.
16. Prop fusion and Lemmas dimension (c = π/√3) and width (fermions.tex). These use (B) thm:crossing.
17. **Thm sphere** (sphere prices), Lemma sphere-added, Cor sphere-caps, Cor universal.
18. **Thm incidence** and Cor inc-link.
19. **Thm sort** (conditional stable sorting, p < 2). Lemma batch-table (lookup.tex), Lemmas sort-inc,
    sort-geometry and sort-local-tests, and Prop sort-protocol. These use (B) sec:protocol and
    lem:slack-compaction.
20. **Lemma local** (local concentration) and Lemma seam. Lemma plant-probes (local-plant). The
    local-motion section. Lemmas core-width and powered-gadget (core-width.tex).
21. **Lemma macro** (compression of a tensor power, rounds.tex) and Lemma fixed-transcript
    (assembly.tex, which uses (B) app:trace). round-iteration.tex.
22. Lemma table-descent, then the proof of Thm shaving.

Notes:
- **(A) has no explicit "not formalised", "sketch" or computer-computation disclaimers.**
- The dependence is concentrated in background.tex (results from (B) stated without proof) and in
  list.tex. list.tex rests on (P), a paper claiming superpolynomial arithmetic-circuit lower bounds
  for the permanent and Hamiltonian cycle.
- (C) and (D) depend on numerical certificates. (D)'s certificate takes some analytic allowances "as
  inputs; it does not prove those estimates".

---------------------------------------------------------------------------------------------------

## 6. Assessment (OPINION)

The three least believable steps:

1. **Thm many (list.tex) and its imports from (P) and (B).** Unconditionally, it yields a superlinear
   (n·polylog) lower bound for an explicit function, in a model that contains Boolean circuits.
   Through (P) it also yields superpolynomial permanent lower bounds. Both would be landmark results,
   and (A) treats them as black boxes. In the "ports" case the argument even routes through a
   universal-machine diagonalisation.
2. **The rigidity half of Prop tripod and Thm motion.** This is where "defect -> 0 at one long arm"
   is propagated to equality D(1,1,1) = 8/3 on the equal tripod. It is a strong-minimum-principle
   argument on an abstract CAT(0) spectral space with valuation-indexed families. It is the single
   place 9/4 is produced for the lower bound, and it is hard to check.
3. **Thm shaving, built on Thm sort (p < 2) and Lemma local.** The claim is that a strict saving in
   matrix multiplication compresses every trivalent network by a polylog factor per copy. It is a
   very long chain (Parts II–IV, about 150 KB of TeX) with many uniformity quantifiers ("for all
   sufficiently large", d = n^{o(1)}, K/k of degree O(log h)), where an error could hide.

By contrast, the upper bound (E) is short. I spot-checked its key algebra and it looks sound, though
it would itself be a major advance over the published bound of 2.3713.
