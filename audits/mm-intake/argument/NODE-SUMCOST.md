# NODE-SUMCOST: how the sum in the six-site identity is paid for

Paths are relative to `slice/OAI/LinearAlgebra/MatrixExponent/`. Nothing was compiled or run from the
slice. "Lean says" means the source text says it. "I infer" or "my computation" marks my own work.
This node starts from NODE-COMPILE §6 item 3 ("terminal evaluation of a sum of differently laid-out
summands").

**Verdict, in brief: CLOSES. No ESCALATE from the summation.** None of the three options (a), (b),
(c) is exactly what the Lean does. It combines them:

- **(c) per bundle.** The menu per matched pair has `copies·|shapes|` entries. This number is
  fixed before z. The C in Strassen's comparison theorem is independent of the power. The z-dependent
  multinomial count is converted into wire units, not into summands.
- **(a) at the HostNet level.** A reduction returns a family {q_i} with Σ q_i.eval = G.eval. The
  family's size is only *recorded* there, as at most 2^{K·M} members with M·z ≥ X + Z + σ.
- **(b) in the compiled network.** The selector is a hidden word inside ONE `Transforms` network and
  its width is charged. It is read by the *description-level* controller, never broadcast to payload
  wires. The payload is contracted only once, at the terminal, on the final summand's description.
- **Why it is cheap.** A bundle of width u = b·z holds the same wire in z·b parallel copies, so one
  O(1)-bit selector entry is shared by z copies. The selector costs O(1) bits per bundle per subround.
  The saving is z/8 bits per bundle per subround. With the Lean's parameters z ≥ 2^{(B−Q)J}/(32·b^J),
  and B is chosen *after* every control exponent.

---

## 1. Statement (what "paying for the sum" means in the Lean)

- **`Expands`** (Packing/Projection.lean:601-603): a finite family q : I → HostNet with
  |I| ≤ 2^n and Σ_i (q i).eval = G.eval, every q i satisfying P. The docstring at 574-578 says
  "the budget n bounds the selector length in bits".
- **`Reduction.run`** (Projection.lean:741-753): with G.X + (Z + σ) ≤ M·z, the output is
  `G.Expands (K * M)`. So the selector length is ≤ K·M ≤ K·(X+Z+σ)/z bits. That is O(1) bits per
  z-wide unit of payload (docstring 738-740: "selector length is bounded in units of the output
  width").
- **`Gadget`** (Packing/FieldLift.lean:404-412): the fields `b`, `copies` and `shapes` are fixed
  *before* `packet : ∀ z > 0, Packet …` and are indexed by `Fin copies × shapes`. The docstring
  says "Fixed independently of the subdivision width". `six_packets` (Spectral/Packets.lean:32-41)
  supplies it, and the file docstring (7-8) reads "The selector set is independent of the common
  bundle width z".
- **Snapshot-level sum** (Assembly/Select.lean):
  - `Snapshot` (172-176): a state type, `eval`, a port format and `encode`.
  - `Expands` (181-184): X.eval s = Σ_i c_i·Y.eval(q_i), and the kernel maps encodings
    accordingly.
  - `Transforms` (186-188): a `Kernel` of cost m that realises it.
  - `Kernel.sum_hidden` (309-321): summing a hidden format C costs **+4·C.width**.
  - `Transforms.of_selector` (352-361): cost m + 4·C.width.
  - `Transforms.finish` (252-259): the final contraction against the terminal weight, i.e. a sum
    over port values.
  - `Transforms.checked` (Assembly/SpanSupplies.lean:23-44): cost m + n + 4·C.width.
- **The selector word** (Assembly/History/Guard.lean:23-25, 115; Assembly/Template/Network.lean:89,
  504):
  - `Candidate = Branches.format m a ((h−a)+e) b` = one `addr b` field per slot
    `(B m × B a) × B (h−a+e)`. The slots are host × cell × edge-slot.
  - b = clog₂|Fin copies × shapes| (BatchDescent/Beat/HeaderCost.lean:21, 34).
  - Unused slots must be 0, and invalid words get weight 0 (Guard.lean:8-13, 27-40). So the hidden
    sum has multiplicity one.

## 2. Argument (end-to-end accounting, one subround then one beat)

**Where the z-dependence of the identity goes.** Spectrum/Gadget.lean:
- `powered_gadget` (148-175) gives D^{bz} ≤ C·Σ_{h∈H} Π W_i^{h_i z}. C comes from
  `strictComparison` at line 167, applied to x = D^b and y = Σ W_i^p, and it holds for **all** z
  with one C.
- The multinomial (Σ W_i^p)^z has k^z terms. `profile_bound` (78-144) does not turn these into
  summands:
  - It bounds k^z ≤ (Π W_i)^{kz} (125-135), using the connectivity ⟨2⟩ ≤ Π W.
  - It rounds into H with h_i ≥ k (86-87).
  - So the k^z "selector" is carried by extra **wire units** inside each term, within the budget
    Σh < d·b.

So the number of summands per matched pair is C·|H|, a constant. The prompt's "≈ C^z" premise does
not hold in the Lean.

**One subround** (FieldLift.lean:345, 426-466, 672-678, 816-848; Beat.lean:57-94).
- `Choice = m.items → Fin copies × shapes` gives one menu entry per matched item.
- `layout i = side (profile i)` is ONE Boolean, but it is a *function* of the selector i (FieldLift
  231-232, 433). It is not an extra summation.
- `choice_card` gives |I| ≤ (copies·|shapes|+1)^{|E|}. Beat.lean:81-87 turns this into 2^{K·M}
  using |E| ≤ M (from X = |E|·b·z ≤ M·z) and T₀ ≤ K.
- `eval_contract` (460-462) is the exact sum. `width_contract` / `bound_survivors` (464-503) bound
  each summand by 2X' + count·z ≤ 2X, which gives X' ≤ (1−1/(8b))·X + (Z+σ) (826).
- **Per bundle (my computation from these lines).**
  - Selector: b_sel = ⌈log₂(copies·|shapes|)⌉ bits, a constant.
  - Saving: z/8 wire bits (X = |E|·b·z falls by X/(8b)).
  - Net gain as soon as z > 8·b_sel. See numtest; the trivial 4^{bz} menu fails at every z.

**How the selector is charged in the single network** (BatchDescent/Beat/Rule.lean:347-414;
HeaderCost.lean:71, 93-98, 275-305, 591-595).
- The controller is `Transforms.checked` over the hidden `Candidate` word, with `scalar = 1`. It
  starts from `start`, which reads (code, selector) (HeaderCost 275-276) through `first`, and emits
  the next state's *description* through `second`.
- `totalCost` = firstCost (which contains 100·(format + Candidate).width) + secondCost
  + **4·Candidate.width** + sweepCost.
- `candidate_bound` (591-595): Candidate.width = |seats|·b_sel, where |seats| = 2^{m+a+n+e}
  = hosts × cells × 2^e.
- Every phase satisfies `Phase.Output.cost` (BatchDescent/Phase/ResetRate.lean:105-106):
  size ≤ 2^m·(100+w+short)^K + 2^{m+h}·short^K.
  - `short` (ResetRate.lean:49-56) contains 2^r, S.h, clog(1+S.U), 2^discount, P.load, S.d, 2^e,
    clog ℓ, count, ℓ and tag. P.load is in units of z (`Input.load`: u ≤ P.load·S.z, line 75), so
    **no factor z appears** in the control cost.
  - The module docstring (8-13) says "constants are independent of the number of hosts and blocks.
    Only the charge on long addresses can involve a polynomial of the global width w".
  - Encoded.lean:453 says "No payload passes through the control stages".
- **Answer to the broadcast question.** The selector is not routed to the M payload sites. It is
  read once per (host, cell, slot) record by description-level tables. The payload (z-wide bundles)
  is contracted only by the terminal:
  - `terminal` / `evaluate` (Compilation.lean:252-294) evaluate the final summand's diagram from
    its encoding, at cost 10^20·(port.width + 2^j(1+w)).
  - The port width is charged in `Transfer.cost` (Encoded.lean:477-478).
  - The overall network is ∘-composition plus `finish`, i.e. one contraction (Select.lean:223-259).
    The Snapshot `Expands` makes Σ over branches exact even when encodings collide (190-196).

**One beat on M sites, d copies (my reconstruction; constants from the cited lines).**
- **State.** hosts 2^m ≈ M sites, 2^h cells, bundles of u = b·z bits, d = copies = 2^h·b^J·z
  (`batch`, Plan.lean:708). The payload is X ≈ hosts·cells·Δ·u.
- **Before:** X.
- **Subrounds (t of them).**
  - Each subround gives X ← ρX + (Z+σ), with ρ = 1−1/(8b) (Beat.lean:15).
  - Each costs, in the compiled network, ≤ 2^m·(100+w+short)^K + 2^{m+h}·short^K. That includes
    the selector, 104·hosts·cells·2^e·b_sel bits.
  - It adds ≤ hosts·cells·2^e·b_sel hidden summation bits.
- **Reset.** `Expands.single` (Beat.lean:127): **no summands**. X ← 2·resetWidth·(…), where
  resetWidth = 40(c + 2(⌈log w⌉+1) + 1) + 1 (from NODE-COMPILE, HostReset.lean:507; not re-read).
- **After the beat.** X' ≤ 250(1+c+log w)ρ^t·X + C(Z+σ) ≤ X/2 + C(Z+σ) (from NODE-COMPILE,
  Elect.lean:556-570; not re-read).
  - Control and selector cost for the beat: O(t)·2^{m+h}·short^K + 2^m·(w+short)^K, with no z.
  - Per copy: ≈ hosts·short^K/(b^J·z) + hosts·(w+short)^K/(2^h·b^J·z).
- **Totals.** Over J beats the Lean bounds everything by shortBudget + longBudget
  (Encoded.lean:461-462, 477-478) and then by 10^35·allowance (Encoding.lean:19-27;
  Compilation.lean:771-781).
- **My check of the budgets per copy.** It uses z ≥ w/(32·2^{QJ}·b^J) and w ≥ 2^{BJ}
  (Encoded.lean:503-504).
  - shortBudget/copies ≤ 32M·2^{(e+Q−B)J}.
  - longBudget/copies ≤ 32M·2^{(c+Q−R)J} = 32M·2^{−(c+10)J}.
  - In `compilation_of_encoded` (Compilation.lean:783-792), e is fixed by `Encoded` (∃ e after
    Q, R, V; Encoded.lean:497-499). Then B = 100(1+P.b+V+e) ≥ 100(e+Q), so both exponents are
    < −1, the target (1/2)^J of `Transfer.correct` (Encoded.lean:489). The numtest table gives
    −2396…−14738 and −11…−30.
  - **Saving > overhead holds with the Lean's constants.**

**Why the trivial 4^{bz}-term decomposition does not give a false compression.**
- The `Gadget` type fixes the menu `Fin copies × shapes` before z, so a selector field has a
  constant width b_sel. A rank-one menu would need b_sel = 2bz bits per bundle, which is more than
  the z/8 bits it saves.
- The control cost charges 104·b_sel per seat with no division by z, so such a menu could not meet
  Output.cost. It would also not be a `Gadget`. Only an identity with a z-independent number of
  terms, which is exactly the content of `six_site` / Strassen with a constant C, compresses.

## 3. Children

| name | file:line | statement | role | weight |
|---|---|---|---|---|
| `powered_gadget`, `profile_bound` | Spectrum/Gadget.lean:148, 78 | D^{bz} ≤ C·Σ_{h∈H}ΠW^{hz}; C and H independent of z; multinomial paid in wires | z-independent menu | glue (read) |
| `six_packets`, `Gadget` | Spectral/Packets.lean:32; Packing/FieldLift.lean:404 | packet with menu Fin copies × shapes, ∀ z | interface | glue (read) |
| `Choice`, `layout`, `eval_contract`, `choice_card`, `subround` | FieldLift.lean:426-466, 672, 816 | per-item selector; layout is a function of it; exact sum; count ≤ T₀^{|E|} | HostNet family | core (read) |
| `Expands`, `Reduction` | Projection.lean:601, 741 | ≤ 2^{K·M} summands, M·z ≥ X+Z+σ | selector budget | glue (read) |
| `Reduction.subround` / `reset` | Packing/Beat.lean:57, 107 | T₀ ≤ 2^K; reset is `Expands.single` | counting | glue (read) |
| `Snapshot`, `Expands`, `Transforms`, `sum_hidden`, `of_selector`, `finish` | Assembly/Select.lean:172-259, 309-361 | hidden sum costs +4·width; exact branch sums | one-network summation | core (read) |
| `Transforms.checked` | Assembly/SpanSupplies.lean:23 | selector-validated controller | summation step | glue (read) |
| `Branches.format`/`selector` | Assembly/History/Guard.lean:23-40 | b-bit field per slot, unique representation | selector tape | glue (read) |
| `controller`, `assign` | BatchDescent/Beat/Rule.lean:376-414 | per-subround Transforms with hidden Candidate | where the sum is realised | core (read) |
| `totalCost`, `candidate_bound` | Beat/HeaderCost.lean:93-98, 591 | selector charged 104·seats·b_sel | charge | core (read) |
| `Phase.Output.cost`, `short` | Phase/ResetRate.lean:49-56, 105 | phase cost independent of z | per-beat bound | core (read) |
| `Transfer`, `Encoded` | Encoded.lean:461-509 | total size + ports ≤ short + long budgets | global charge | core (statement read) |
| `terminal`, `evaluate` | Compilation.lean:252-294 | evaluates final summand from its encoding | payload contraction | core (statement read; `screen.run`/`controls` internals not opened) |
| `final_cost`, `compilation_of_encoded`, `allowance` | Compilation.lean:771-856; Encoding.lean:19-27 | budgets ⇒ K·d·(M w^{−a}+e) | conversion | glue (read) |
| `Transfer.funded` / `build` / stage sums into the two budgets | Compilation.lean:534-697 | stage costs fit the budgets | bookkeeping | definition to unfold (not re-read) |

## 4. Oddities

1. **The prompt's premise of C^z summands does not hold in the Lean.** Strassen's C is uniform in
   the power (Gadget.lean:156-157, 167). The k^z multinomial is absorbed into wires
   (`profile_bound`).
2. **There is no global layout sum.** The "one global col per summand" is computed from the
   selector, `side` over all items (FieldLift.lean:231-232, 433), during the election stage. It adds
   no summation variable.
3. **The amortisation is over the bundle width z**, i.e. over the u = b^J·z copies stacked in one
   bundle. One menu entry serves all z copies. This is the "choice shared across copies" variant of
   (a). It is legitimate here because the identity is literally for the z-th tensor power.
4. **The control-cost exponent K in `Phase.Output.cost` is existential.** The proof closes only
   because B is chosen after e (Compilation.lean:788). The order of quantifiers is correct as read.
5. **Not re-read here:** the stage-to-budget summation (`Transfer.funded`, `build`) and the
   internals of `screen.run`. The closure above uses their statements. The truth of the identity
   itself remains with E4 (`six_site` / `busemann`, NODE-SPLITS). No small brute-force test of
   (c) was done. NODE-SPLITS already shows that the cut and rank conditions are satisfiable with a
   bounded number of terms. An exact small identity is equivalent, via Strassen, to the spectral gap.

## 5. Coverage

Read:
- Packing/Projection.lean:560-841;
- Packing/FieldLift.lean:206-505, 660-852;
- Packing/Beat.lean:1-182;
- Spectral/Packets.lean (full);
- Spectrum/Gadget.lean (full);
- Assembly/Select.lean:150-380;
- Assembly/SpanSupplies.lean:1-60;
- Assembly/History/Guard.lean:1-40, 100-130;
- Assembly/Template/Network.lean:80-95, 495-515;
- BatchDescent/Beat/Rule.lean:1-440;
- BatchDescent/Beat/HeaderCost.lean:1-310, 560-809;
- BatchDescent/Phase/ResetRate.lean:1-269;
- BatchDescent/Encoded.lean:278-300, 400-564;
- BatchDescent/Encoding.lean:1-45;
- BatchDescent/Plan.lean:50-80, 640-773;
- BatchDescent/Compilation.lean:240-330, 740-872;
- NODE-HARD, NODE-COMPILE, NODE-SPLITS, PROTOCOL.

Not opened:
- Packing/Suffix.lean, HostReset.lean, Diagonal/Broadcast.lean and Diagram/Wide.lean (their facts
  are taken from NODE-COMPILE);
- Restore/Elect.lean `decrease`; `Transfer.funded`/`build` bodies; `screen.run`;
- `Template.selection`, `start_net` and `trace_net` internals.

Script and output: `numtest/sumcost_numtest.{py,out}` (my computation; python3 -I).
