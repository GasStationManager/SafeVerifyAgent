# NODE-HARD: `Tagged.Hard` / `BatchDescent.hard` / `hard_of_resists`

Paths are relative to `slice/OAI/LinearAlgebra/MatrixExponent/`. Nothing was compiled or run.
"Lean says" means the source text says it. "I infer" marks my own reasoning.

**Verdict, in brief.** I found no refutation. Hard is not refuted by any known upper bound,
Resists and Descent concern the same model, cost measure and parameter window, and no definition
makes Hard vacuous or trivial. The top-level contradiction (`hard_of_resists`) is correct; I checked
it line by line. All the content sits in two deep children: a self-referential **direct-sum
diagonalisation** (Resists) and a **universal amortised compression** that holds if Hard fails
(Descent). Hard is unconditional, and the model contains fan-in-2 Boolean circuits and
mod-p counting circuits with O(1) overhead. So the Lean claims an n·(log n)^σ circuit lower bound
for an explicit function in P. That is far beyond the state of the art. **ESCALATE (E1, refined):**
this is not a refutation. It is a pointer to the two lemmas an expert must check (§6).

---

## 1. Statement

### 1.1 The Lean (Tagged/Hard.lean:11-14)

```lean
def Hard (F : Type) [Field F] : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ m,
    Net F (inputs w (word w)) .unit (tag F w (word w)) m →
    (2 : ℝ) ^ w * w * (w : ℝ) ^ σ ≤ m
theorem hard (F) [Field F] [Finite F] : Tagged.Hard F      -- BatchDescent/Hard.lean:17-18
  := Processor.hard_of_descent (descent fun bad => compilation_of_encoded (encoded bad))
```

### 1.2 Unfolded definitions

- **Wires** (Network.lean:14-22, 40-43). A wire type is a binary tree of `bit`/`unit` leaves.
  `Val` gives its value set (Bool, Unit, products). `wd` counts its bits. Every bond is a single
  bit, so the **bond dimension is 2**. Bundles are only groupings of bits.
- **`Rewire`** (Network.lean:45-56). Permutations and reassociations of bit positions. They cost
  nothing and preserve `wd` (Diagram/Wide.lean:263-264, `Rewire.width`).
- **`Net F a b k v`** (Network.lean:59-71). An inductive predicate: "the tensor
  `k : Val a → Val b → F` is the contraction of a network with v vertices". The constructors are:
  - `table`: any F-valued tensor with `wd a + wd b ≤ 3`, i.e. **≤ 3 bit legs, arbitrary entries
    in F** (8 values). Cost 1.
  - `par`: tensor product, costs add.
  - `comp`: contraction `Σ_y k x y · l y z` over a shared bundle, costs add.
  - `trace`: self-contraction, which allows cycles. Cost unchanged.
  - `pre`/`post`: rewiring. `empty` is the scalar 1 with cost 0.

  The vertex count v excludes exterior wires (comment, line 58). The model is **non-uniform**,
  with one network per w. Fan-out is unbounded but must be built from 3-leg tables. The
  semantics is **exact contraction: a sum over all internal bit assignments, computed in F**.
- **`word w`** is w bits. `tree w a` holds 2^w records of type a (Network.lean:73-79).
  `flatten` lists the records (81-83).
- **`inputs w a`** = `tree w a × tree w (row w a)`, with `row w a = word w × a`
  (Tags.lean:78-81). For a = `word w` the input is A = (A_0..A_{N−1}) with A_i ∈ {0,1}^w, and
  B = (B_0..B_{N−1}) with B_j ∈ {0,1}^w × {0,1}^w, where N = 2^w.
  **Number of input bits: n = 3w·2^w.**
- **`label w A`** = [(i, A_i)]_{i<N}, where i is the w-bit binary address (`indices`,
  Tags.lean:84-88, 101-102). It is duplicate-free (`label_nodup`, 104-106).
- **`tag F w a (A,B) ()`** = `permuted F w (label w A) B` = 1 if the list B is a permutation of
  [(i,A_i)], and 0 otherwise (Tags.lean:29-30, 108-110). The output wire is `unit`, so the
  tensor is the 0/1 indicator function on n bits, with values in F.

**Mathematical statement.** Let F be a field. There are σ > 0 and w₀ such that for every w ≥ w₀
the following holds. Put N = 2^w. Let T be any tensor network with bit-valued bonds, where each
vertex carries an arbitrary F-valued tensor with at most 3 legs. Suppose T has 3wN open legs and
contracts exactly to the function (A,B) ↦ [B is a rearrangement of ((i,A_i))_{i<N}]. Then T has
at least N·w·w^σ vertices.

The theorem `hard` proves this for **finite** F only (`[Finite F]`, BatchDescent/Hard.lean:17).

### 1.3 Quantifiers, σ, and comparison with the trivial bound

- σ is existential and strictly positive, but no value is given. The bound holds **eventually
  in w** (for all large w), not only infinitely often. ¬Hard therefore reads: for every σ > 0
  there are infinitely many w with a network of size < N·w^{1+σ` (Lean: `frequent_tags`,
  BatchDescent/Dictionary.lean:378-384).
- **Trivial bound (I infer).** By induction on `Net`, wd a + wd b ≤ 3v. A table has ≤ 3 legs;
  `par` and `comp` add costs, and `comp` loses the shared legs; `trace` and rewiring do not
  increase legs. So every network for `tag` has v ≥ n/3 = w·2^w. **Hard says exactly: at least
  w^σ times the trivial bound.** It is superlinear by a (log n)^σ factor. It is not vacuous,
  because networks exist: Batcher gives O(2^w·w³), and the distinctness `Seed` gives
  O(listBits·w²) (NODE-ROOT, Distinctness.lean:51). It is not trivial, since σ > 0 is
  required eventually.
- **Simulation of Boolean circuits (I infer; this is not in the Lean).** A fan-in-2 gate
  z = g(x,y) becomes the 3-leg table [z = g(x,y)]. Fan-out becomes the COPY table [x=y=z]. The
  output becomes the 1-leg table [o = 1]. The contraction is then the number of consistent wire
  assignments, which is exactly f(x) ∈ {0,1}. A circuit of size s therefore gives a `Net` of
  size ≤ 3s + n. The model is in fact stronger than circuits. Because summation over internal
  bonds is built in, it contains mod-p counting (over F_2: parity-nondeterministic) circuits and
  arbitrary signed weights (`sign`, Tags.lean:19-23).
- **Consequence (I infer).** Hard(F_p) implies that every fan-in-2 Boolean circuit, and even
  every mod-p counting circuit, computing tag_w on n = 3w2^w bits has size
  ≥ (n·w^σ/3 − n)/3 = Ω(n·(log n)^σ). The best published explicit lower bound for general
  Boolean circuits is about 3.1·n. **No superlinear lower bound is known for any explicit
  function.**
- **Comparison with known upper bounds.** tag ∈ P. The AKS sorting network has O(N log N)
  comparators of O(w) gates, giving O(N·w²) = O(n·log n). Batcher gives O(n·log² n). The claimed
  lower bound n·(log n)^σ with an unspecified σ > 0 lies **below** these. **It is consistent
  with them and not refuted.** (Hashing and RAM tricks do not apply to circuits. I know of no
  O(n·(log n)^{o(1)}) circuit or counting network for permutation or distinctness checking. Such a
  network would refute Hard.)

## 2. Argument

### 2.1 `Resists F L` (Diagonal/Bounds.lean:12-18): the hierarchy

For every C ≥ 4 there are k and δ > 0 such that for all large w, with N = 2^w, the following
holds. There is a tensor U : Val a → F with wd a ≤ N and a `Net` of size ≤ N·w^k for it. Every
`Wide F D L` network for the d-fold tensor power U^{⊗d} (`power`, Diagram/Wide.lean:56-58;
`copies`, 14-16) costs **more than C·N·d**, for every d ≤ N^δ and every D with D² ≤ N.

`Wide K u L` (Diagram/Wide.lean:270-285) is the same calculus as `Net`, with two differences. A
table may have up to u legs if it lies in the label set L; it may also have ≤ 3 legs with
arbitrary entries. **The cost of a table is 1 + (number of legs).** `Net.wide` (lines 300-320)
shows that a `Net` of size m is a `Wide F 3 ∅` network of cost ≤ 4m. The proof uses
L = `Cheap F K q` (Processor/Labels.lean:135-136): tables T of arity A that have a `Net` of size
≤ (1+A)·K·(1+⌈log₂(1+A)⌉)^q, i.e. "quasilinear macro gates".

The trivial bound is cost ≥ d·wd a ≤ d·N. Resists says that U's power costs more than C times
the input size, with C arbitrary and k depending on C. This is a **direct-sum hierarchy for a
non-explicit U**. Counting gives it for d = 1, but not for large d: U has only ~N·w^k·log N bits
of description, while Wide networks of cost C·N·d have more than that once d ≫ w^k.

**How it is proved: a diagonalisation by a closed self-referential network.** Lean says (I read
the statements; I did not check the proofs below the statements):
- `resists_of_programmable` (Diagonal/Broadcast.lean:813-852) obtains U from `Implements`
  (lines 792-806). Here U is a **universal "processor"** on a tape of l + b + N/4 bits
  (`tape`, `feed`, Diagonal/Replay.lean:21-30): l = N/2048 literal bits ξ, b broadcast bits z,
  and N/4 link bits. For every adversary diagram G of cost ≤ C·N·d (after padding to
  d₀ = 2^{w/(32n)} copies by `repeat_trim`, Broadcast.lean:705-721), there are literals ξ_i, one
  per site i < 3r, with r = 2^{w/(16n)} ≈ d₀². With these literals, U on site i computes
  `branch code (simulate G-locally)` (`Programs`, Broadcast.lean:481-483).
- `scalar U ξ` = Σ_z Σ_y ∏_{u<R} U(feed(ξ_u, z, view_u y)) (Replay.lean:47-48) is a **closed
  network of R ≈ 3r copies of U** with shared broadcast z and link bits y. The scalar is
  evaluated in two ways:
  1. Through `Programs` and `branch_sum` (Replay.lean:110-131). The broadcast code is either the
     "unit branch" or a report q, so scalar = **1 +** Σ_q Σ_y ∏_u run_u(q, y).
  2. Through `replay` (Replay.lean:881-884) = `substitute` (Replay.lean:58-78) + `unpinned`
     (866-877). If G.eval = U^{⊗d}, replace each batch of d processors by G. Then
     scalar = Σ_z Σ_y ∏_{j<B} G(…) = Σ_q Σ_y ∏_u run_u(q, y). The second equality says that the
     processors' local simulations reproduce the contraction of B copies of G exactly, with
     multiplicity 1 per assignment (the docstring at line 879 says so).

  Together these give X + 1 = X in F, which is false (`diagonal`, Broadcast.lean:487-498).
- **Why this escapes the usual barrier (I infer).** Ordinary diagonalisation needs the adversary's
  description to fit in the input, which only defeats sublinear adversaries. Here the closed
  network contains B ≈ 3d₀ identical copies of G. Each processor needs only the description of a
  1/(3d₀) fraction of G, about C·N·log N/d₀ bits, which fits in l = N/2048 literal bits once
  d₀ ≫ C·log N. Each processor then simulates its region in all B copies. The replication from
  the tensor *power* is what pays for the description. I find this idea coherent and
  information-theoretically consistent. It is genuinely new to me.

### 2.2 `Descent F L` (Diagonal/Bounds.lean:23-34): speed-up from ¬Hard

If ¬Hard, there are C ≥ 4 and α > 0 such that for every κ > 0, **for infinitely many w**, with
N = 2^w, the following holds for **every** `Net` U : Val a → Val b → F of size v with
M ≥ v + wd a + wd b and N ≤ M ≤ N^{21/20}:
1. (Net version) There is d ≤ N^κ with `PowerSize U d m` (a `Net` for U^{⊗d}, plus exterior
   bits; Shaving/Defs.lean:18-19) and m ≤ d·(M·w^{−α} + e·w^{α/4}), where e = wd a + wd b.
2. (Wide version) There are d ≤ N^κ and D² ≤ N with a `Wide F D L` network for U^{⊗d} of cost
   ≤ C·d·(M·w^{−α} + e).

**Universality step.** Lean says: `descent` (BatchDescent/Encoded.lean:82-113) obtains both
versions from `Compilation F` (Encoded.lean:17-24) and the frequently-small tag networks
(`frequent_tags`). `Compilation` states that for all large w, every Net of size M in the window
has a d-fold `Wide` implementation of cost ≤ K·d·(M·w^{−a} + e). The labels are
`Allowed F w` (Dictionary.lean:408-410): **full-length sort tables** (arity in [w, 4w] record
bits, up to 2^{2w} records, cost = 1 + ports) and **short Cheap tables** of arity
≤ 2^{(log w)^3}. `expand` (Dictionary.lean:429+) then replaces every sort table by a network
built from a small tag network at that w. This works because in this counting model the sort
tensor is the relation "output is a sorted permutation of input", so **checking a permutation
is the same as computing a sort**. That is the role of the tag function, and the reason the
model behaves nondeterministically. Each sort table becomes a cheap table or a `Net` of
quasilinear size.

`Compilation` itself is also conditional. `encoded` (Compilation.lean:867-869) →
`encoded_of_rules` (Encoding.lean:855-891) → `sequence_recipe` (BatchDescent/Restore/Elect.lean:548-578),
which calls `choose_rotor (.inr ht)` (Packing/Beat.lean:202-208). That call extracts, from ¬Hard,
**one finite gadget** (a "rotor" of size ≤ c·2^y·w at a single width y) and composes it
recursively. The shape is like Strassen's (one good finite gadget gives an asymptotic saving,
with factor ρ^t ≤ 1/2). I infer the mechanism, but did not check it: the compiled network guesses
the whole transcript (all wire values, which the semantics sums over), groups the work into short
records, and checks consistency by sorting and dictionary lookup. That is where w^{−a} comes from.

### 2.3 Do Resists and Descent concern the same thing? Yes. I checked the interface.

| item | Resists (Bounds.lean:12-18) | Descent (Bounds.lean:23-34), as used |
|---|---|---|
| model | `Wide F D L` on `copies a d` → `copies .unit d`, tensor `power U d` | the same `Wide F D L (copies a d) (copies b d) (power U d)` |
| labels L | `Cheap F K q` for all K, q (Processor/Resistance.lean:62-63) | `Cheap F 50000 2` (Encoded.lean:83), instantiated at Resistance.lean:67-69 |
| arity | D² ≤ N | D = 2^{⌊w/2⌋}, D² ≤ N (Encoded.lean:111) |
| cost | Σ(1+arity) > (2C)·N·d | ≤ C·d·(M·w^{−α} + e) |
| copies | d ≤ N^δ | d ≤ N^κ, with J·κ ≤ min(δ, 1/40) |
| size window | U has `Net` size ≤ N·w^k | N ≤ M ≤ N^{21/20}; satisfied because t·N·w^{k+1} ≤ N^{1/40}·N·N^{1/40} (Broadcast.lean:604-612, `large` 527-542) |
| w | eventually | frequently (∃ᶠ). Combined by `.and_eventually … .exists` (Broadcast.lean:567-568) |
| order of constants | k, δ depend on C | C, α come first; resists is applied at 2C (line 559) |

I found no mismatch. The second (Wide) version is used only to produce a lower bound on M, and
the first (Net) version is used to iterate. Both come from one compiled graph (Encoded.lean:80-81).

## 3. `hard_of_resists` as a paper proof (Diagonal/Broadcast.lean:556-653)

Suppose ¬Hard. Descent gives C ≥ 4 and α > 0. Resists at 2C gives k and δ > 0. Put b = α/2 and
choose J > (k+1)/b and κ = min(δ, 1/40)/J. Pick one w at which the Descent conclusion holds
(frequently), the Resists conclusion holds (eventually), and w ≥ 2, w^{α/4} ≥ 3,
w^{k+1} ≤ N^{1/40}. Let U, a and v be the resistant data: wd a ≤ N, v ≤ N·w^k.

*Claim (j ≤ J).* There are t ≤ N^{jκ} and a `Net` for U^{⊗t} of size u with
u + tN ≤ tN·w^{k+1−jb}.
- j = 0: take t = 1 and u = v, since v + N ≤ N·w^{k+1}.
- j → j+1: put M = u + tN and e = t·wd a ≤ tN. Then N ≤ M ≤ N^{21/20}.
  - (a) Descent (Wide) applied to the `Net` for U^{⊗t} gives a Wide network for U^{⊗td} of cost
    m ≤ C·d·(M·w^{−α} + e). Resistance for U at td ≤ N^δ copies (`join`, lines 517-525) gives
    m > 2C·N·td. Hence 2tN < M·w^{−α} + e ≤ M·w^{−α} + tN, so **tN ≤ M·w^{−α}**.
  - (b) Descent (Net) gives a `Net` for U^{⊗td} of size u' with
    u' + tdN ≤ d·(M·w^{−α} + tN·w^{α/4} + tN).
  - By (a), the right side of (b) is ≤ d·M·w^{−α}(2 + w^{α/4}) ≤ d·M·w^{−α/2}, using
    w^{α/4} ≥ 3 (`absorb`, 544-554). Then
    d·M·w^{−α/2} ≤ td·N·w^{k+1−(j+1)b}.

At j = J the exponent k+1−Jb is negative, so u + tN < tN. This is impossible because u ≥ 0. ∎

I checked each inequality against the Lean. The logic is sound, and the contradiction uses
nothing except the two stated properties.

## 4. Barriers (judgement, my opinion)

- **Natural proofs.** These do not apply. The argument is a diagonalisation (Resists) plus a
  conditional simulation (Descent). It never exhibits a large, constructive property of truth
  tables. For n·polylog bounds the barrier is weak anyway.
- **Relativization.** The argument probably does not relativize cleanly, which is required.
  Descent compiles only *trivalent* networks (`G.Trivalent`, Encoded.lean:505). The processor in
  Resists must simulate the adversary's Cheap tables through their quasilinear `Net`
  realisations. With an oracle table available to the adversary but not to U's model, Resists
  breaks; with it available to both, the compiler would have to handle large-arity oracle
  vertices. So it is not obviously refuted by an oracle. I have no proof either way. A
  Wilson-style oracle (linear-size circuits for P^NP) does not contradict the non-uniform,
  C-dependent U of Resists, because U is not shown to be uniform.
- **Overall.** The model is **not** weak. It is non-uniform, has bounded arity, arbitrary 3-leg
  tables, cycles and summation, and contains general circuits. So the bound is surprising, and
  the theorem is a claimed breakthrough, not a triviality. The technique is genuinely new to me
  in two places: the replication trick that diagonalises against adversaries larger than the
  input, and "a cheap permutation check gives a polylog amortised compression of *every*
  trivalent network". Neither is excluded by a known barrier. Both are exactly where an error
  would sit if the slice does not actually compile.

## 5. Children

| name | file:line | statement (math) | role | weight |
|---|---|---|---|---|
| `Diagonal.hard_of_resists` | Diagonal/Broadcast.lean:556 | Resists ∧ Descent ⇒ Hard | contradiction (§3) | glue (proved, read) |
| `Processor.resists` | Processor/Resistance.lean:62 | Resists(Cheap K q) over finite F | hierarchy | core |
| `resists_of_programmable` + `Scheme.diagonal` | Broadcast.lean:813, 487 | Programmable ⇒ Resists; G = U^{⊗d} ⇒ 1 = 0 | diagonal step | core (statement and proof read at top level) |
| `Scheme.replay` / `unpinned` / `substitute` | Diagonal/Replay.lean:881, 866, 58 | the closed network of B·d processors with G substituted equals the sum over reports of local simulations | heart of the diagonalisation | **core, definition to unfold** |
| `programmable_of_control`, `control` | Processor/DispatchSize.lean:738; Resistance.lean:24 | a universal processor of size N·w^k simulates any local slice of any G of cost ≤ C·N·d | universality of U | core (not opened) |
| `BatchDescent.descent` | BatchDescent/Encoded.lean:82 | (¬Hard ⇒ Compilation) ⇒ Descent(Cheap 50000 2) | packaging | glue (read) |
| `Compilation` / `compilation_of_encoded` / `encoded` | Encoded.lean:17; Compilation.lean:783, 867 | ¬Hard ⇒ every trivalent network in the window compresses by w^{−a}, amortised, with sort and short tables | universal speed-up | **core** |
| `encoded_of_rules`, `sequence_recipe`, `choose_rotor` | Encoding.lean:855; Restore/Elect.lean:548; Packing/Beat.lean:202 | one finite small tag gadget ⇒ a recursive compression schedule | where ¬Hard is used | core (statements read) |
| `expand`, `Allowed`, `SortTables` | Dictionary.lean:429, 408, 402 | sort tables are replaced by tag-based networks of quasilinear size | sort = permutation check | core |
| `frequent_tags` | Dictionary.lean:378 | ¬Hard ⇒ for every ε, infinitely many w have a tag network ≤ w^ε·2^w·w | negation unpacked | glue (read) |

## 6. Status table and what to hand to an expert

| link | status |
|---|---|
| Hard statement and all definitions down to Mathlib (Net, Wire, tag, label, permuted) | read in full |
| Hard ⇒ circuit lower bound (simulation) | my inference; elementary |
| Not refuted by known upper bounds (AKS O(n log n) > n·(log n)^σ) | my inference |
| `hard_of_resists` | proof read and checked |
| Resists ↔ Descent interface (same model, cost, window) | checked |
| `resists_of_programmable`, `diagonal`, `branch_sum`, `substitute` | proofs read |
| `replay`/`unpinned` internals (`Pin.sum_masks`, `layout.virtual`, `route`) | statement only |
| `Programmable` / `control` (Processor/*, ~10k lines) | statement only |
| `descent` | proof read |
| `Compilation` ← `Encoded` ← `encoded_of_rules` ← `sequence_recipe` ← `choose_rotor` (BatchDescent ~18k lines, Packing) | statements only |

**First thing to hand to a complexity theorist:** `BatchDescent.Compilation`
(BatchDescent/Encoded.lean:17-24), together with `choose_rotor` (Packing/Beat.lean:202-208). The
claim: if exact permutation-checking networks of size 2^w·w^{1+ε} exist at infinitely many
widths, then every trivalent F-tensor network of size M ∈ [2^w, 2^{1.05w}] can be implemented on
d ≤ 2^{κw} copies at cost O(d·(M·w^{−a} + exterior)), using sort tables and polylog-arity tables.
This is the universality step. It applies to *every* network, including expander-like ones with
no small separators, so it is the more surprising half. Second: `Diagonal.Scheme.replay`
(Diagonal/Replay.lean:881), the exact multiplicity-one identity behind the direct-sum
diagonalisation.

## 7. Oddities

1. **ESCALATE (E1, refined).** Hard is an unconditional Ω(n·(log n)^σ) lower bound in a model
   that contains Boolean and mod-p counting circuits (inferred simulation, §1.3). It is consistent
   with known upper bounds, so it is not refuted. But it would be a landmark result, and its
   proof rests on the two core children in §6.
2. **Resists alone is strong (inference).** For each C it gives a U with `Net` size N·w^k whose
   d-fold power needs Boolean-circuit size > roughly (C/6)·(input size). If U were uniformly
   constructible in polynomial time, this would already beat the 3.1n state of the art for
   explicit functions. The Lean only proves U exists. I did not check uniformity.
3. **Descent is "frequently", Hard is "eventually".** This is correct: ¬Hard yields only
   infinitely many good widths (`frequent_tags`), and the combination with an eventually-true
   Resists is valid.
4. Hard is stated for any field but proved only for finite F. The route needs only ZMod p
   (NODE-ROOT). No issue.
5. `Net` does not count exterior wires (Network.lean:58). This does not affect Hard, because
   the trivial bound already forces v ≥ n/3.
6. Junk-value and real-number checks: `rpow` is used only at w ≥ 2 and N ≥ 1. Natural-number
   subtraction does not occur in the statements. None seen.

## 8. Coverage

Read in full: Tagged/Hard.lean; BatchDescent/Hard.lean; Diagonal/Bounds.lean; Network.lean;
Tagged/Tags.lean; Processor/Resistance.lean.

Read partially: Diagram/Wide.lean:1-70, 255-323; Shaving/Defs.lean:1-40;
Diagonal/Broadcast.lean:1-60, 420-867; Diagonal/Replay.lean:1-140, 855-887;
BatchDescent/Encoded.lean:1-140, 480-564; Processor/Labels.lean:120-150;
BatchDescent/Dictionary.lean:370-445; BatchDescent/Compilation.lean:770-872;
BatchDescent/Encoding.lean:820-894; BatchDescent/Restore/Elect.lean:548-578;
Packing/Beat.lean:202-227. Also PROTOCOL.md, NODE-ROOT.md (full) and PAPERS.md §§3, 5, 6.

Not opened: Processor/* other than Resistance and Labels; Diagonal/{Cuts, Physical, AlphabetCode,
TemplateSize, Fixing, Input}; most of BatchDescent (Plan, Pieces, Sweep, Transform, Header,
Observed, PortRelay); Packing; Tagged/Reduction.lean (`manyList_of_tag`).
