# NODE-COMPILE: `BatchDescent.Compilation` and the compression chain behind `Descent`

Paths are relative to `slice/OAI/LinearAlgebra/MatrixExponent/`. Nothing was compiled or run.
"Lean says" means the source text says it. "I infer" marks my own reading. This node
starts where NODE-HARD stopped (its §2.2 and §6).

**Verdict in brief.** No refutation. The compression does **not** work by cutting the
network into low-boundary blocks. It never looks at the graph structure. It pairs two
*copies* of the same wire bundle that sit in two different copy blocks. It then replaces
the pair by an **exact sum, with a bounded number of terms, of re-wired networks that have
fewer crossing bits**. This is a network-coding identity for 6-party EPR-graph tensors under
restriction (`six_site`). Strassen's Vergleichssatz derives it from a *new* claim that every
spectral point satisfies a gap inequality, which the source proves through a Busemann-convexity
property of "spectral distances" (`Spectral/Transport.lean`). The expander objection does not
bite, because the saving is produced per wire pair across copies and not per block. The
hypotheses exclude the identity/copy counterexample because the bound always contains
`+K·d·e`, which is at least the trivial lower bound. The equality is exact. The quantifiers
are used correctly. **ESCALATE (E3)**, but not as a refutation: the whole w^{−α} saving of
Descent, and with it the superlinear lower bound, has been relocated to one new mathematical
claim outside BatchDescent/Packing: `six_gap` (Spectral/CubeGadget.lean:48-80), which rests on
`unique_midpoint`/`busemann` (Spectral/Transport.lean:685, 714, 776 `splits`, 838-849). The
analogous `cube_site` (Spectral/CubeGadget.lean:361) carries the diagonalisation side. An
expert in the asymptotic spectrum of tensors should check these.

---

## 1. Statements (Task 1)

### 1.1 The cost model
- **`Wide K u L a b k s`** (Diagram/Wide.lean:270-285). It is the same calculus as `Net`
  (tables, ⊗, contraction over a shared bundle, trace, rewiring). A table may have any
  arity up to `u` if it belongs to the label set `L`, or arity ≤ 3 with arbitrary entries.
  **The cost of a table is 1 + (number of bit legs)** (line 275). Rewiring and trace are
  free. So a wide vertex costs in proportion to its width in bits, not 1. `Net.wide`
  (300-320) gives Wide cost ≤ 4·(Net size).
- **Trivial lower bound.** `Wide.width` (289-298) gives wd a + wd b ≤ cost. Every network for
  U^{⊗d} therefore costs ≥ d·e, where e = wd x + wd y. Every open leg of every copy is
  touched once. `PowerSize k d m` (Shaving/Defs.lean:18-19) is (Net size) + d·e.
- **`power k d`** (Wide.lean:56-58) is the d-fold tensor power on `copies x d` (14-16), which
  has independent exterior bits. "U^{⊗d} costs C·N·d" counts table-ports, with sort and
  short tables charged 1 + ports.
- **`Cheap F K q`** (Processor/Labels.lean:135-136): tables of arity A that have a `Net` of
  size ≤ (1+A)·K·(1+⌈log₂(1+A)⌉)^q. Descent uses `Cheap F 50000 2`.
- **Sort table** `sorter F a j` (BatchDescent/Dictionary.lean:133-134; arity 136): the 0/1
  relation [y = sortTree(x)] on 2^j records of type a, with arity 2·2^j·wd a.
  **`SortTables F w`** (402-404) requires w ≤ j ≤ 2w, w ≤ wd a ≤ 4w, and that the order have a
  `Fast` comparator, i.e. a DNet of size 10⁴(wd a+1) (108-109). **Short tables** are tables
  in `Cheap F 50000 2` of arity ≤ min(2^{(⌈log w⌉)^3}, 2^{w/2}). **`Allowed F w`** =
  SortTables ∪ short (408-410).
- **Tag network.** `Net` of size m for `tag F w (word w)`, the indicator of "B is a
  permutation of [(i,A_i)]", as in NODE-HARD.

### 1.2 `Compilation F` (BatchDescent/Encoded.lean:17-24)
There are K and a > 0 such that for every κ > 0 the following holds for all large w. Let x, y,
k be any `Net` of size v, and let M satisfy v + e ≤ M and 2^w ≤ M ≤ 2^{1.05w}. Then there is
d ≤ 2^{κw} with a `Wide F u (Allowed F w)` network for k^{⊗d} of cost
**s ≤ K·d·(M·w^{−a} + e)**. The statement is unconditional on its face. It is used only
through `¬Hard → Compilation` (Encoded.lean:82).

### 1.3 `Descent` (Diagonal/Bounds.lean:23-34) and how `descent` gets it (Encoded.lean:82-113)
Assume ¬Hard. Then there are C and α = a/2 such that for every κ, frequently in w, every Net U
in the window satisfies two things. (1) There is a `Net` for U^{⊗d} with
PowerSize ≤ d(M w^{−α} + e w^{α/4}). (2) There is a `Wide F 2^{⌊w/2⌋} (Cheap 50000 2)` network
for U^{⊗d} of cost ≤ C·d·(M w^{−α} + e). Proof (read): apply Compilation at w. Combine it with
`frequent_tags` at ε = a/16 (Dictionary.lean:378-384) and `short_cost` (Encoded.lean:28-56).
`expand` (Dictionary.lean:429-480) then turns every Allowed table into both forms at once
(`Service`, 313-316):
- a **sort table** becomes a Net of size ≤ C·10¹²·2^j·w through `sort_trivalent` (167-191).
  That is Columnsort lifted from one tag network at width w, with C = w^{a/16}. It also
  becomes a Wide(Cheap) network of cost ≤ 4⁶·9·2^j·w through `sort_wide` (155-165). That is
  Columnsort over cheap short sorters of arity ≤ 2^{w/2}, **with no tag hypothesis**.
- a **short table** is already Cheap, so its Net is ≤ 10¹²(1+A)(2+log³w)² ≤ C·(1+A).

The cost bookkeeping (`cost`, Encoded.lean:58-78) is correct as read.

**I infer:** the Wide half of Descent needs ¬Hard only through Compilation. Wide sorts are
linear-cost anyway because Cheap tables are charged 1 + ports.

### 1.4 `frequent_tags` (Dictionary.lean:378-384)
If ¬Hard, then for every ε > 0 there are infinitely many w with a tag network of size
≤ w^ε·2^w·w. The proof is by contradiction and is correct as read.

### 1.5 `choose_rotor` (Packing/Beat.lean:202-208) and `Rotor` (Packing/TetherHost.lean:328-338)
A **Rotor F Y w** is a *fixed* trivalent graph with Y·w input ports and Y·w output ports. For
every permutation σ of Fin Y there is an F-table assignment (`packet σ`) whose contraction is
the routing "record i goes to σ(i)" on w-bit records. In other words, it is a programmable,
rearrangeable permutation network in which only the tables depend on σ.
`Rotor.of_tag` (TetherHost.lean:349-387) obtains one from a tag network at width k by
hard-wiring the index fields to σ (`tag_program`). Its size equals the tag network's size.

`choose_rotor`, given D, k, ρ < 1 and B, returns t, y, w = y^A, a rotor R on 2^y records of
w bits, and c ≥ 1 with three properties: |R.V| + |R.E| ≤ c·2^y·w; every Δ ≤ D^{k^t} has
4Δ·2^{64⌈log 2Δ⌉} ≤ 2^y; and **B(1 + c + ⌈log w⌉)ρ^t ≤ 1/2**. Proof (read, 209-260+):
`frequent_tag` (183-198) gives tag networks with c ≈ 6|C|·2^i ≈ y^ζ at arbitrarily large y,
where ζ = 1/(b·p) is chosen *after* ρ and p. Then t = p·⌊log_u y⌋, so ρ^{−t} grows like a
fixed power of y that beats y^ζ.

**I infer:** Beneš gives c ≈ y. The subround degree blow-up (exponent 2700 per subround,
Beat.lean:22) forces y ≳ 2700^t, so ρ^{−t} = y^{O(1/(8b·ln 2700))} ≪ y. The only reason ¬Hard
is needed is to get a programmable permutation network whose per-bit overhead is y^{o(1)}
instead of y. One such finite gadget at one width suffices.

## 2. The compression as a paper algorithm (Task 2)

Recipe chain: `compilation_of_encoded` (Compilation.lean:783-856) ←
`encoded_of_rules` (Encoding.lean:855-891) ← `sequence_recipe` (Restore/Elect.lean:548-578) ←
`Recipe` (Plan.lean:688-694), with beats `Reduction F 8 3 (b^j)(n·j)(e^j)(H^j)((1/2)^j) C`.

**State.** The state is a `HostNet` (Packing/Frame.lean:98-121). It has the actual diagram
(all copies), a set V of *sites* (core vertices, each an aggregate of stations), and 2^h
*cells* (blocks of copies). Each edge e ∈ E is a bundle of u bits from (src e, ix e) to
(dst e, ix e) inside one cell. The potential is **X = |E|·u**, the number of bits on
inter-site edges (140). It also records `mass` (eliminated internal wires, 147), a load per
site (171-173) and degree bounds (`Bounded`, 175-176). A `Reduction`
(Packing/Projection.lean:741-753) maps G to `Expands` (601-603). That is a family of at most
2^{K·M} HostNets q_i, with fewer cells and narrower bundles u = b·z → z, and **Σ_i q_i.eval =
G.eval exactly**. Each q_i satisfies X(q_i) ≤ ρ·X(G) + C·(Z + σ), where Z is the exterior
charge and σ the slack, together with load, degree and mass bounds.

**Start.** `gathered` (Dictionary.lean:59-64, `eval_gathered` 85): G is replicated n = 2^h·u
times. Station v's u copies in cell i become one product table. X₀ ≈ 1.5·M·(copies).

**Subround (gain ρ = 1 − 1/(8b), Beat.lean:15, 57-94).**
1. *Matching* (Packing/Suffix.lean:232-240, `subround` 406): cells are 2-coloured thick/thin
   by an affine colouring with balanced loads. A thin unit out of site p is paired with a thick
   unit out of the same p in another cell. At least 3/8 of the units are matched, minus a
   B(K+1)|P| error term. **This uses no graph structure**: it pairs copies.
2. *Six-site identity* (Gadget, Packing/FieldLift.lean:404-412, from `six_packets`,
   Spectral/Packets.lean:30-41). For the matched pair, with demand pairs AB and CD (b·z bits
   each), (EPR_AB ⊗ EPR_CD)^{⊗bz} = Σ over at most C·|H| selectors of local maps applied to
   ∏_j EPR_{pair_j}^{h_j z}. The 8 supply pairs are AC, AM, CM, DN, BC, BN, CN, DM
   (Spectral/CubeGadget.lean:17-18), and **Σ_j h_j < 4b**. M and N are two new sites.
3. *Layout* (`side`, `cross_side`, FieldLift.lean:220-276). For each summand there is one
   global bit col, chosen from its profile. It either closes types 0-3 (A~C~M, D~N) or closes
   types 4-7 (B~C~N, D~M). The cheaper choice leaves survivors ≤ half the supply. Then
   `bound_survivors` (464) gives 2|Survivors| + count ≤ 2b|E|: each matched pair keeps at most
   (2b − ½)z of its 2bz bits. Closed wires go to `mass`. `eval_contract` (460) is the exact sum.

**Reset (loss ≈ 2·resetWidth, Beat.lean:107-134; HostNet.reset, HostReset.lean:834-859).**
After t subrounds the degree is up to 8^{2700^t}. The reset re-embeds every site into a
trivalent host built from the rotor, with resetPositions = 2(|R.Hardware| + …) seats per site
(509). It routes each core demand exactly (a single Q, no sum). The outputs are
Q.X ≤ resetWidth(c,w)·(σ + 2X + 2Z), with resetWidth = 40(c + 2(⌈log w⌉+1) + 1) + 1 (507),
degree 3, and mass += 2X.

**Beat.** One beat is t subrounds followed by one reset:
X ← 250(1 + c + log w)·ρ^t·X + … ≤ X/2 + C(Z+σ) (Elect.lean:556-570, `decrease`). Each beat
multiplies the copy count by P.b and doubles the cells. After J beats `Transfer.correct`
(Encoded.lean:488-491) gives X ≤ C·copies·(2^{−J}M + e).

**Where w^{−a} comes from.** J is chosen with 2^{BJ} ≤ w ≤ 2^{2BJ}, so 2^{−J} ≤ w^{−1/(2B)}
(`saving`, Plan.lean:59-72; `final_cost`, Compilation.lean:771-781). The copy count is
2^{RJ+nJ·(H+5)J}·b^J·z (Plan.lean:707-708). That is w^{O(log w)}, far below 2^{κw}.

**Terminal implementation.** This part I read at statement level only (`Transfer.build`,
Compilation.lean:658-697; `terminal` 276-294; `evaluate` 252-274). The final summand diagram
is described by short records and long names. One Allowed-table network evaluates "the
diagram that this description encodes", using sort-based screening and dictionary lookups, at
cost ≤ 10³⁵·T with T = (C+1)(2^{h−J}kM + 2^h k E) (Encoding.lean:19-27). Many uses of at most
2^{w/4} distinct labels of arity ≤ w/4 are batched into one lookup per label (`batch_labels`,
Compilation.lean:77). This is the Uhlig-style tabulation step: site interiors are paid through
2^{arity} table entries, not through their size. The sum over the ≤ 2^{KM} summands is a sum
over encoded states inside one network (`Transforms … start stop`, Encoded.lean:472).

**Hand check on a 3-regular expander with M vertices (I infer).** Nothing in the matching,
the six-site step, the reset or the terminal depends on separators. Matching pairs the
outgoing units of one site p across two cells, so it does the same thing on an expander as on
a path. The only graph inputs are the degree (≤ 3 → Δ = 8 after the gadget) and the loads. So
X falls by half per beat on every graph. The objection "Θ(b) boundary ⇒ no gain" would apply
to boundary-*routing*. It does not apply here, because the boundary bits are *re-encoded* by
an exact sum of restrictions whose terms carry fewer crossing bits. Per-summand flattening
rank does not contradict this: across a fixed exterior cut, Σ_i 2^{cross_i} must be ≥ the
true rank, and the two col choices are consistent with different cuts. I tried the single
wire, the two-copy merge and the 2- and 3-party groupings of the six sites with flattening and
quantum-functional spectral points. All satisfy the needed inequalities (my computation, not
in the Lean).

## 3. Sanity tests (Task 3)

(a) **Identity/copy network.** v ≤ e for M copy tables, and M ≥ v + e. The bound
K·d·(M w^{−a} + e) ≥ K·d·e is at least the trivial bound d·e (Wide.width). No absurdity. The
window M ≥ 2^w only pads. Counting: U^{⊗d} determines U, so we need s·log s ≳ M·log M, which
holds once d ≳ w^a. The construction's d ≥ z ≥ w^{1/2}-ish satisfies this. Not refuted.
(b) **Equality is exact.** `Expands` requires Σ_i q_i.eval = G.eval (Projection.lean:603).
`reset` gives Q.eval = G.eval. `Transfer.power` gives start.eval = power G.eval copies. The
output is `Wide … (power k d)`, which is tensor equality in F. It is not "on a subset", not
"up to a scalar" and not "frequently".
(c) **Uhlig.** Uhlig gets a factor r (≤ 2^{o(n/log n)} copies) only for near-maximal functions.
Here the claim is a w^{−a} amortised factor for *every* network, in a counting model with
free summation. Uhlig's mechanism is the terminal tabulation step. The new ingredient is the
coding identity, which shrinks boundaries. No known result forbids this, but nothing like it
is known for networks of size v ≫ e either.

## 4. Quantifiers (Task 4)

- descent: a is fixed by Compilation, then ε = a/16 for `frequent_tags`, then the frequently-
  true filter is combined with the eventually-true one (Encoded.lean:90-91). Valid.
- Inside the chain ¬Hard is used **once**, in `choose_rotor` (`frequent_tag`, Beat.lean:194-198).
  For ζ chosen after ρ and p (and so after the gadget), arbitrarily large y with cheap tag
  networks exist. This is correct use of ∃ᶠ, and only one y is used. The global w of
  Compilation is unrelated to y. It is "eventually", which is legitimate because the rotor
  is fixed. The widths at which tag networks are *needed at width w* arise only in `expand`
  for the Net half. Those come from `frequent_tags` at the same w as Descent's ∃ᶠ. Correct.
- Order: gadget P (constant b) → ρ → choose_rotor (t, y, c) → Recipe → Q, R, V, e, B → J
  eventually → w ∈ [2^{BJ}, 2^{2BJ}] → a = 1/(2B) (Compilation.lean:783-800). Correct as read.

## 5. Diagonal.Scheme.replay and Programmable/control (Task 5, about 300 words)

`scalar U ξ` (Replay.lean:47-48) is the closed network of 3r copies of U. Its tape has l
literal bits ξ_u, b broadcast bits z (shared) and N/4 link bits (`Links.view`). `substitute`
(Replay.lean, read) replaces every complete batch of d processors by G whenever
G.eval = power U d. Padding uses an input `pad` of weight 1. The literals ξ may be chosen
*after* G, and this is sound because G must equal U^{⊗d} on **all** inputs, programming
literals included: the tape is `a` with wd a ≤ N. So Resists lower-bounds networks for
U^{⊗d} *including its programming legs*, and the literal legs count in e = d·wd a. `unpinned`
and `Layout.eval` (Cuts.lean:546) insert an `Expansion` (Cuts.lean:478-490): an exact
decomposition of the identity on cube-routed blocks into Σ_s terms, each of which splits
across every coordinate cut with `cross s i` bits. Reports R are summaries of s that are
broadcast through z. `replay` (881-884) then gives scalar = Σ_R Σ_t ∏_i simulate_i(R, ξ_i,
view_i t). `branch_sum` gives 1 + (same sum), so 1 = 0 (`diagonal`).

What U must do (`Programs`): on z = code(R), output simulate_i, the local weight of worker
i's region of the B copies of G, given its literal and its N/4 link bits. On the unit code it
accepts iff its links are zero.

Accounting (I infer). G has ≤ C·N·d vertices per copy, with B ≈ 3r/d copies. 3r ≈ 3d₀²
workers each take one region of G across all B copies. That is ≈ C·N·d/(3r) vertices, so the
description is ≈ C·N·w/d₀ ≪ l = N/2048 once d₀ ≫ C·w, and the work is ≈ C·N ≤ N·w^k.
(NODE-HARD's "1/(3d₀) fraction" should read about 1/(3r).) The link budget N/4 per worker
does *not* close by plain routing for an expander G. A region's boundary across B copies is
up to 3CN bits ≫ N/4. It closes only through the `Expansion`, which comes from
`cube_packets`/`cube_site` (Spectral/Packets.lean:43-57, CubeGadget.lean:361): antipodal
hypercube routing coded with total edge use < n·2^n·b/L. That is the **same kind of new
spectral claim** as `six_site`. So the accounting closes *given* `cube_site`. Escalated
together with E3; this is not a separate refutation.

## 6. Children and status

| item | file:line | status |
|---|---|---|
| Wide, power, copies, Cheap, PowerSize | Wide.lean:14-58, 270-320; Labels.lean:135; Defs.lean:18 | read |
| Compilation, descent, cost, short_cost | Encoded.lean:17-113 | read |
| Allowed, SortTables, sorter, Service, expand, sort_service, frequent_tags | Dictionary.lean:108-191, 313-480 | read |
| compilation_of_encoded, final_cost, encoded | Compilation.lean:771-869 | read |
| Transfer, Encoded | Encoded.lean:464-510 | statement read |
| Transfer.funded / build / terminal / evaluate | Compilation.lean:252-294, 534-697 | read at top level; `Transforms`, `screen.run`, `controls_net`, `batch_labels` internals are statement only |
| sequence_recipe, encoded_of_rules, Recipe, saving | Elect.lean:548-578; Encoding.lean:855-891; Plan.lean:59-72, 688-708 | read |
| choose_rotor, frequent_tag, subround/reset reductions | Beat.lean:15-134, 183-260 | read |
| Rotor, of_tag | TetherHost.lean:328-387 | read |
| HostNet, X, mass, load, Reduction (+comp), Expands | Frame.lean:83-186; Projection.lean:588-603, 741-840 | read |
| Matching, subround (coverage 3/8) | Suffix.lean:232-420 | read |
| Gadget, side, cross_side, eval_contract, bound_survivors, wireRule | FieldLift.lean:220-276, 404-470; Projection.lean:340-400 | read; `bound_survivors` statement only |
| HostNet.reset / reset_exists / afterReset_spec | HostReset.lean:507-509, 834-859 | statement only |
| six_packets, six_site, six_gap, powered_gadget | Packets.lean:30-41; CubeGadget.lean:17-103; Spectrum/Gadget.lean:148-173 | read; six_gap read in full |
| unique_midpoint, busemann, **splits** | Transport.lean:685, 714-720, 776, 838-849 | **statement only: core** |
| strictComparison (Vergleichssatz) | Spectrum/Comparison.lean:215 | standard (Strassen) |
| Scheme, substitute, branch_sum, replay, diagonal; Layout, Expansion | Replay.lean:1-140, 760-887; Cuts.lean:400-560 | read; `virtual`, `physical_extra`, `cube_site` statement only |

**Where an error is most likely (judgement).**
1. **`six_gap` ⇐ Busemann convexity of every spectral distance** on 6-party EPR-graph
   tensors (`splits`, Transport.lean:776). This is a new universal constraint on the
   asymptotic spectrum. Restricted to the 6-site graph, it is exactly the statement that
   restriction-type network coding beats routing (< 4 wire units per demand pair). By
   Strassen duality it is equivalent to the existence of the packet. If it is false, both
   Descent and Resists (via `cube_site`) collapse. The ten-minute check: does `splits` hold
   for every monotone semiring hom, or only for the known (flattening, quantum) functionals?
2. The reset's X bound (`afterReset_spec`) and the subround's load/degree bookkeeping, where
   degree grows to D^{2700^t}. A slip here would change whether c ≪ ρ^{−t}.
3. The terminal evaluation of a *sum of differently laid-out* summands from encoded
   descriptions (Transforms/screen). This is the step where "exact with multiplicity one"
   must hold.

## 7. Oddities

1. **ESCALATE E3.** The saving rests on `six_gap`/Busemann (above). This is not a refutation.
2. `Compilation` is stated without hypotheses but is proved from ¬Hard. Its *Wide* consequence
   does not need tag networks (`sort_wide` uses Cheap only). One finite rotor at one width
   suffices. So Hard is in effect "no programmable permutation network with overhead y^{o(1)}
   at any large width". That is consistent with counting, which allows c = O(1).
3. Expands allows up to 2^{K·M} summands. It is harmless because the terms are realised by
   one network that sums over an encoded state, but only the statements of that were read.
4. In NODE-HARD §2.1 the fraction of G per processor should be about 1/(3r), not 1/(3d₀).
   The bits figure quoted there is right.
5. Junk values: `Nat.clog`, `rpow` at w ≥ 1, M ≥ 2^w. None seen. No Nat subtraction issue
   found (D.h − J is guarded by hJ : J ≤ D.h).

## 8. Coverage

Read: Diagram/Wide.lean:1-324; Diagonal/Bounds.lean; Processor/Labels.lean:120-150;
Shaving/Defs.lean:1-40; BatchDescent/Encoded.lean:1-140, 440-564; Dictionary.lean:1-200,
300-500 (declaration list throughout); Compilation.lean:189-300, 521-872;
Encoding.lean:1-80, 850-894; Plan.lean:55-75, 680-712; Restore/Elect.lean:540-580;
Packing/Beat.lean:1-260; TetherHost.lean:1-40, 300-420; FieldLift.lean:180-470;
Projection.lean:340-400, 580-841; Frame.lean:1-200; Suffix.lean:213-420 (section headers
throughout); HostReset.lean:500-520, 825-862 (section headers throughout);
Spectral/Packets.lean:1-59; CubeGadget.lean:1-135; Spectrum/Gadget.lean:145-175;
Transport.lean:700-720, 835-860; Diagonal/Replay.lean:1-140, 760-887; Diagonal/Cuts.lean:400-560.
Not opened: Transforms/Snapshot/Assignment/View internals; Stack/*, Trail/*, Exterior/*,
Phase/*, Beat/* under BatchDescent; HostReset bodies; Reservations, Delivery, Occupancy,
Budget, BadBases, RestoreCost, ResetLocation; Spectral/Transport `splits` body;
`cube_site` body; Processor/* (`control`, `programmable_of_control`).
