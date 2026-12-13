# openai/math — RH, GRH, ERH: metaprogramming, big numbers and kernel computation

Kernel-surface pass on the import closure of the RH / GRH / ERH headlines of
`github.com/openai/math` at `0a7d702` (1,081 project modules, ≈ 200k lines, Mathlib only),
companion to [`2026-12-14-openai-math-december-statements.md`](2026-12-14-openai-math-december-statements.md)
(statement rung) and [`2026-12-14-openai-math-erh-build.md`](2026-12-14-openai-math-erh-build.md)
(slice build, `[propext, Classical.choice, Quot.sound]`). Modelled on
[`2026-11-20-alpo-ge-riemann-hypothesis-kernel-surface.md`](2026-11-20-alpo-ge-riemann-hypothesis-kernel-surface.md).

**What did not run.** No `lake`, `lean`, `leanchecker` or external kernel was run by this pass
(a leanchecker job on the same slice was running on the machine and was left alone). Nothing was
elaborated, traced or re-elaborated; every statement about a tactic's output is from reading its
source. "The kernel must evaluate X" means the proof term the source constructs forces it. The
148 `diag_bound` goals that are implicit (`.mono (by diag_bound s)`) and all `scl` goals were
not recomputed: their exact grades and certificates exist only after elaboration (§6).
Auditor: one Claude-family agent, one pass; no independence between models.

Source: the slice at `…/scratchpad/erh/slice/OAI/…` (read-only). Paths below drop
`OAI/NumberTheory/`; `Diag/` = `Transcendence/Tensor/Diagonal/`, `Scl/` =
`Transcendence/Arith/Scl/`. Tools and outputs: `dec-intake/erh-kernel/`.

## Verdict

**No defect found at this scope; nothing to escalate.**

- The closure's metaprogramming is three tactic families plus two macros. None touches the
  environment: no `addDecl`, `addAndCompile`, `modifyEnv`, `evalExpr`/`evalDecl`,
  `ofReduceBool`/`ofReduceNat`, `native_decide`, `decide +kernel`, `implemented_by`, `unsafe`,
  `initialize` anywhere in the 1,081 files. Every tactic builds an ordinary proof term from
  theorems proved in the tree.
- **Two of the three assign the goal without an elaborator type check**, like `kexactB` in the
  RH artifact: `diag_bound` closes through `closeMainGoalUsing` and `scl` through its own
  `assign`, and both end in `MVarId.checkedAssign`, which in Lean v4.34.1 checks only metavariable
  scope and occurs (`Lean/Meta/ExprDefEq.lean:1175–1182`, `Lean/Elab/Tactic/ElabTerm.lean:83–93`
  of the toolchain source). The kernel is the only checker of those terms. A wrong elaborator
  computation gives an ill-typed term and a kernel error, not a false theorem; the slice built,
  so the kernel accepted all of them.
- Both rely on **kernel `Nat` literal arithmetic** (GMP path) through `Eq.refl true` certificates
  whose soundness theorems are proved in the tree: `diag_bound` for a lexicographic order on
  monomial "grades" (`BoundCore.lt_of_dom`), `scl` for Farkas certificates packed as one big
  natural number (Kronecker substitution, `Pack.decode` / `digits`). This is reflection in the
  small: the kernel evaluates a `Bool` checker, the correctness theorem is a kernel-checked
  `theorem`, and a GMP fault could only bite through these evaluations.
- **Every numeral of 10⁹⁵⁰ size is a symbolic index.** There is no numeral of ≥ 20 digits in
  the closure. The 10^k (k = 20 … 1400) occur as arguments of `s.B i = 2^(i·T)` for a free scale
  `T > 10⁵⁰⁰⁰`; the monomials are never evaluated (the evaluator `v` is behind an `opaque`). The
  kernel does compare the indices themselves (up to 10¹⁴⁰⁰, 4,651 bits) and evaluates
  `horizon = 10⁵⁰⁰⁰` (16,610 bits) inside `dom`.
- Recomputed in Python (own bignum): 34 checks, all true; 12 negative controls, all fire
  (one first-draft control did not fire and was repaired, recorded in §5). The tightest closed
  fact is `10²⁴·32³⁴ ≈ 1.5·10⁷⁵ ≤ 10¹⁰⁰` (margin 10²⁵); the others have margins of 10² or more
  in the exponent coefficient, and the 10⁹⁵⁰ ones ≈ 10⁴⁰.
- The large constants are slack in asymptotic budgets ("∃ T, ∀ scale with T ≤ s.T"), closed by
  an existence lemma (`Scale.exists_large`), not thresholds below which a finite computation
  is owed (§4).

## 1. Metaprogramming, by site

Sites (comment- and string-stripped code, `erh-kernel/sites.py`, list in
`out/tactic-sites.tsv`):

| tactic | defined | use sites | files |
|---|---|---|---|
| `diag_bound` | `Diag/Bound.lean:394–419` (+ `BoundCore.lean`) | 156 | 13, all in `Diag/` |
| `scl` direct | `Scl.lean:975–1001` | 71 | 15 (`ExtendedRiemannHypothesis/Clock/*`, `DigitSum`, `Resonance/*`) |
| `pulse_bound` → `scl -generic unfold […] only […]` | `ExtendedRiemannHypothesis/Resonance/Geometry/Tactic.lean:19–33` (`macro_rules`) | 80 | 18 (`Resonance/*`) |
| `generic_point` | `Transcendence/Shared/GenericPoint.lean:301–313` | 1 (`Resonance/Seed/Localize.lean:231`) | 1 |
| `event_here`, `it_suffices_eventually` | `GenericPoint.lean:318–336` | 0 outside the file | — |
| `compare_logs` (local macro) | `ExtendedRiemannHypothesis/Primes/Round/Numerics.lean:49–56` | 15, same file | 1 |

The task brief's counts (≈ 162 / 147 / 31) include comments and docstrings; the raw `grep -w`
gives 164 / 153 / 31. No other `syntax`, `elab`, `macro`, `macro_rules`, `elab_rules`, `simproc`,
`run_cmd`, `#eval` or attribute handler is in the closure (`dec-intake/scan/erh.txt`). Seven
files import `Lean` meta APIs: `Scl.lean`, `Scl/{AppKey,Cuts,Generate,Search}.lean`,
`Shared/GenericPoint.lean`, `Diag/Bound.lean` (plus `Scl/Simplex.lean` via `meta import Lean`).

### 1.1 `diag_bound s [hints] [lower hints]` — slack `Nat` growth comparisons

Read in full: `Diag/Bound.lean` (423 lines), `Diag/BoundCore.lean` (207), `Diag/Scale.lean` (112).

*What it proves.* Goals `x ≤ y` / `x < y` in `ℕ` over a scale `s : Scale` (`Scale.lean:35–42`:
`T`, `B i = 2^(i·T)`, `far ≥ horizon = 10⁵⁰⁰⁰`, `far < T`, `T^far < B 1`; `N = 2^(B 10⁶)`,
`:50`). It bounds `x` above and `y` below by single monomials `c·T^t·B(b)·N^n` (a "grade"
`⟨n,b,t,c⟩`) or, in log mode, by `2^(monomial)`, recursing through `+ * ^ - / max`, `Scale`
projections, hints and one-step delta/let/proj unfolding (`step?`, `Bound.lean:158–166`), then
compares the two grades.

*What term it builds.* `Nat.le_trans`/`Nat.lt_of_le_of_lt` chains (`:356–368`) of the BoundCore
lemmas `R_of_eq`, `R_trans`, `R_mul`, `R_pow`, `R_add`, `R_two`, `L_mul`, `L_pow`, `L_add`,
`v_lit`, `v_B`, `v_N`, `v_T`, `L_N`, `L_B`, `L_T`, `L_T_lo`, `L_lit_lo`, `L_lit_hi`, `L_lit_hi'`,
`le_of_zeros`, `two_lt`, `lt_of_dom`, plus `Nat.le_refl`, `Nat.le_of_lt`, `Nat.sub_le`,
`Nat.div_le_self`, `Nat.le_add_left/right`, `Nat.le_max_left/right`,
`Nat.max_le_of_le_of_le`, assembled with `mkAppN (mkConst …)` (`:42`). Raw literals are
`mkRawNatLit` (`:44`). Closed by `closeMainGoalUsing` (`:398`): **no `isDefEq` of the term's
type against the goal**.

*What the kernel must evaluate.*

| certificate | kernel work | operands |
|---|---|---|
| `lt_of_dom s a b (Eq.refl true)` (`Bound.lean:77`), `dom` at `BoundCore.lean:21–29` | `decide` of a ∧/∨ of `<`, `=`, `≤` on grade fields, through `Nat.decLt/decLe/decEq` → `Nat.ble`/`Nat.beq` | grade fields are the goal's literals: B-indices up to 10¹⁴⁰⁰ (4,651 bits); compared against `horizon`, which the kernel unfolds to `10^5000` and computes by `Nat.pow` (16,610 bits) |
| `L_lit_hi s c z (Eq.refl true)` / `L_lit_lo` (`Bound.lean:124–134`, `BoundCore.lean:187–195`) | `decide (c ≤ 2^z)`, `decide (2^z ≤ c)`: `Nat.pow 2 z`, `Nat.ble` | `z ≤ 5000`; `c` any closed literal the elaborator evaluated |
| `R_of_eq … (v_lit s c)` where the goal has a closed expression `x` | definitional unfolding `x ≡ c`: instances down to `Nat.add/mul/sub/div/pow`, `max`, then GMP | elaborator caps: operand bit-lengths summing to ≤ 200,000, exponent ≤ 6,000 (`num?`, `:191–214`) |
| `v_B s i` for `s.B (10^k)` | `10^k` (from the source) ≡ raw literal: `Nat.pow 10 k`, k ≤ 1,400 | 4,651 bits |
| `.step` unfoldings | delta of local `abbrev`/`def`s (`Q`, `depth`, `mesoSize`, `fuel`, …), `let`, projections | ordinary |

`v s g` is `(evalBundle s).val g` where `evalBundle` is an **`opaque`** subtype
(`BoundCore.lean:35–43`): the kernel cannot unfold a monomial such as `2^(10⁹⁵⁰·T)`, which is
the point of the design. `opaque` with a value is checked by the kernel and adds no axiom.

*Can it close a false goal?* No. The order theorem `lt_of_dom` (`BoundCore.lean:70–90`) is
proved from `Scale` fields alone; every other step is a lemma application. The elaborator's
search only chooses which lemmas to apply. Classification: **(b) kernel Nat literal arithmetic**
(`Nat.ble`, `Nat.beq`, `Nat.pow`, `Nat.mul`, `Nat.add`, `Nat.sub`, `Nat.div`) **+ (c) delta
unfolding**, with the goal-type check left entirely to the kernel.

`exponentiation.threshold` (16 sites, §2.2) is an **elaborator** setting: it lets `Meta.whnf`
evaluate `Nat.pow` with exponents up to the threshold (Lean's default refuses above 256). It
changes nothing the kernel does; the docstring at `Bound.lean:385–392` says so ("during
elaboration").

### 1.2 `scl` — log-linear programming with Farkas certificates

Read: `Scl.lean:1–330` (documentation, input reduction) and `:820–1004` (backend, `prove`,
`assign`, tactic); `Scl/Pack.lean` in full (583); `Scl/Rules.lean:1–550` and `:910–990`, with a
declaration outline of the rest; `Scl/Generate.lean:320–480` (literal handling, `visitK` at `:346–369`) and its theorem list
(`:573–603`); `Scl/Search.lean` and `Scl/Cuts.lean` at their theorem declarations
(`Search.lean:90–92, 417–438`, `Cuts.lean:627–631`) and every constant they reference.
**Not read line by line:** `Scl.lean:330–820`, `Rules.lean:550–910`, the search procedures of
`Search.lean` (917), `Cuts.lean` (797), `Simplex.lean` (289), `AppKey.lean` (122), the rest of
`Generate.lean`. These are meta-level search code; their output reaches the proof term only
through the constructors listed below, all of which were enumerated by grep of every
`` ``Name `` reference in the meta files and found to be `theorem`s of the tree or of Mathlib/core.

*What it decides* (`Scl.lean:152–170`): refutation of the negated goal over ℝ (ℕ/ℤ cast to ℝ),
with variables for quantities, their logs, logs of logs; products and powers become linear at
log level; sparse simplex finds a nonnegative combination that is contradictory; dynamic rules
(log growth, dominance) are added when a candidate model violates them; case splits;
`∀ᶠ` goals open a generic point (§1.3). Linear arithmetic over ℚ on a generated vocabulary, not
a normaliser.

*Soundness: proof-term construction plus small reflection.* `prove` (`Scl.lean:900–930`) wraps
everything in `Classical.byContradiction` and returns a `False` proof built from:
(i) applications of rule theorems (`Rules.log_rules`, `mul_rules`, `rpow_rules`, `Scale.*`,
`Asym.*`, `nat_*`, `int_*`, …; `Generate.lean:573–603`, `Search.lean:90–92, 417–438`,
`Cuts.lean:627–631`), and (ii) one **Farkas certificate** per linear step, `Pack.finish` /
`concludeLE` / `concludeLT` / `concludeZero` (`Pack.lean:316–338`) applied to
`Eq.refl true : check b c k = true`. The correctness theorem is `Pack.decode`
(`Pack.lean:154–168`, private) from `digits` (`:114–140`): integer coefficients of modulus
≤ b at powers of b+1 cannot cancel below the next power unless all vanish. Both are kernel-checked
theorems in the tree. The goal is assigned by `assign` (`Scl.lean:895–898`) via `checkedAssign`:
**no elaborator type check**, as the module says itself ("Constructs proof terms directly; … one
might get e.g. kernel errors", `Scl.lean:246–248`).

*What the kernel must evaluate.*

| certificate | Bool checked by `Eq.refl true` | kernel primitives | sizes |
|---|---|---|---|
| `Pack.check b c k` (`Pack.lean:151–152`) | `Nat.ble k.succ ((b+1)·c) && Nat.beq (k % c) 0` | `Nat.mul`, `Nat.add`, `Nat.sub` (scores `2c ± d`, `:179–180`), `Nat.ble`, `Nat.beq`, `Nat.mod` | `b = 2·mass`, `c = (b+1)^vars`, up to 1,024 variables (`Scl.lean:225–227`); certificates with `log2(mass)·vars·premises > 10⁸` are refused (`Rules.lean:960–963`) |
| `Scale.lift`, `scaleAbs`, `charge`, `chargeInv`, `Kdiv`, `Kproduct` (`Rules.lean:308–398`) | `1.ble n && 1.ble d` | `Nat.ble` | rationals from the input |
| `npowLit` (`Rules.lean:461–466`) | `Nat.ble 1 n` | `Nat.ble` | exponent ≤ 2¹⁰²⁴ (`Generate.lean:409–411`) |
| `Kpower`, `Kproduct` (`Rules.lean:366–375`) | `n.beq (u^k)`, `n.beq (u^k * v)` | `Nat.pow`, `Nat.mul`, `Nat.beq` | n ≤ 4,096 bits, u ∈ {2,3,5,7}, k ≤ 256 (`Generate.lean:346–369`) |
| `enclose` (`Rules.lean:377–386`) | `(1 <<< l).ble (n^d) && (n^d).ble (1 <<< u)` | `Nat.shiftLeft`, `Nat.pow`, `Nat.ble` | `d = min(256, 65536/(log2 n+1))`: n^d ≤ ≈ 65,536 bits (65,512 in our sample) |
| `npowTwo`/`rpowTwo` with `Eq.refl (2:ℝ)` (`Generate.lean:466–470`) | `x = 2` in ℝ by defeq | definitional unfolding of ℝ numerals | "may be a defeq cast form" (`Rules.lean:468`) |

Classification: **(b)** on the primitives above, **(c)** for user-requested `unfold`
(`Scl.lean:312–328` rewrites the goal before solving; the kernel must see the original and
reduced goal as defeq) and the ℝ numeral case. It cannot close a false goal: a wrong certificate
makes `check` reduce to `false` and the `Eq.refl true` ill-typed.

### 1.3 `generic_point` / `event_here` / `it_suffices_eventually`

Read: `GenericPoint.lean:60–340`. Builds `Internal.enter events (fun i marker => …)`
(`:114–116`), a `filter_upwards` over a balanced tree of `Event` metavariables
(`Event.merge`/`Event.empty`, `:101–107`), and fills slots with `Event.mk l p h` and
`here h i (proj …)` (`:265–275`). Its `assign` checks `isDefEqD (goal type) (type of val)` before
`checkedAssign` (`:169–177`). Classification **(a)**: nothing beyond ordinary type checking. One
use site in the closure; `scl` also calls `startGeneric` for `∀ᶠ` goals (`Scl.lean:915–921`).

### 1.4 Macros

`pulse_bound p …` expands to `scl -generic unfold [Params.*] only [Params bounds]`
(`Resonance/Geometry/Tactic.lean:19–33`); `compare_logs` is `rw [← log_le_log_iff …]; simp only
[log_*]; push_cast; linarith` (`Primes/Round/Numerics.lean:49–56`). Both (a) beyond what `scl`,
`simp`, `linarith` already do.

## 2. Big-number inventory

Scanner `erh-kernel/inventory.py` over comment-stripped code: **no numeral of ≥ 20 digits**;
220 lines carry a literal power with exponent ≥ 64 (`out/bignum.txt`).

### 2.1 Literal powers, by file group

| group | sites | what | tactic | kernel evaluates? |
|---|---|---|---|---|
| `Diag/Scale.lean:27–33` | 3 | `peak = 10¹⁰⁰⁰`, `gap = 10⁹⁰⁰`, `horizon = 10⁵⁰⁰⁰` | — | `horizon` yes, inside every `dom` (`Nat.pow 10 5000`); `peak`, `gap` only through indices like `recutIndex = peak − gap/2` (`PhaseBProfile.lean:434`) and `2·gap` (`MesoSpec.lean:72`), when a `diag_bound` leaf meets them |
| `Diag/` budgets: `s.B (10^k)`, k = 20 … 1400 (141 occurrences; e.g. `PhaseBProfile.lean:127–138` `fuel = B(10²⁰⁰)`, `block = B(10⁹⁵⁰)`, `packetLimit = B(10⁹⁶⁰)`; `SeparatorMeso.lean:63–64` `Q = B(10⁹⁰²)`, `depth = 10⁹⁰⁵·T`; `PhaseBSlabs.lean:219` `B(10¹⁴⁰⁰)`; `Host*`, `PhaseA*`, `PhaseBOutput`) | ~120 lines | bit, fuel, size and width budgets of the diagonal construction | `diag_bound` (156), a few `rfl`/`simp` rewrites | **indices only**: `Nat.pow 10 k` (≤ 4,651 bits) and their comparisons in `dom`; `B(…)` itself never |
| `Diag/` other literal exponents: `(M+b+2)^1000` (`DiskPanel.lean:185`), `2^(1000·…)` (`GrammarExpand.lean:233, 363, 484`), `(n+n+2)^1000` (`GrammarReset.lean:69, 260`), `1025^(4096·b)` (`SeparatorConstruction.lean:32, 71, 98`, `SeparatorProgress.lean:393`), `2^(12000·K·w)`, `2^(65·w)` | 12 | counting bounds with symbolic base or exponent | `simp`, `omega`, `Nat.pow_le_pow_*`, `diag_bound` | no (symbolic) |
| `PhaseA.lean:35` `p := 10^1300` | 1 | a prime-size parameter of phase A | — | only if unfolded; no closed comparison on it was found |
| `ExtendedRiemannHypothesis/Resonance/*` | ~40 | `p.B^k`, k ≤ 6000, for a real parameter `B ≥ 10⁴` (`Resonance/Params.lean:26–66`): `T = B¹²⁰`, `U = B¹³⁰`, `g = B⁻²⁰⁰`, `W = B⁵⁰⁰⁰`, `extent = B⁶⁰⁰⁰` | `pulse_bound`/`scl`, `field_simp`, `gcongr`, `linarith` | no (symbolic real powers) |
| `ExtendedRiemannHypothesis/Clock/*` | ~20 | `B^500 ≤ m`, `r = B⁴⁰⁰`, `η ≤ B⁴⁰²`, natural `B ≥ q ≥ 10⁶` (`Clock/Params.lean:15–30`) | `scl` | no |
| `ExtendedRiemannHypothesis/Reflection/Fan/*` | ~25 | `Q^160 … Q^497` error terms, `Q ≥ 1000` or `10⁴` | `field_simp`, `gcongr`, `linarith`, `decide` on exponents | no; `decide` only on `161 ≤ 184`-type exponent goals |
| `Primes/*`, `Comparison/*`, `DigitSum/*`, `Activation/*` | ~20 | `m^100`, `b^100`, `b^104` scales | `compare_logs`, `scl`, `exact_mod_cast` | no |
| `Transcendence/Schanuel/TensorPrice/Square.lean:250–282` | 3 | `2^(22n)`, `2^(400n)` | ring/`simp` | no |

### 2.2 `exponentiation.threshold`

16 code sites, all in `Diag/`, plus the docstring at `Bound.lean:387`: `6000` file-wide in
`HostCargo:33`, `HostCodec:21`, `HostPacket:40`, `HostSimulate:33`, `HostVerify:21`,
`PhaseA:33`, `PhaseALoom:400`, `PhaseALoomHost:45`, `PhaseASpeed:24`, `PhaseBOutput:34`,
`PhaseBProfile:43`, `PhaseBRows:32`, `PhaseBSlabs:17`, `SeparatorMeso:20`; `5000 in` at
`GrammarStep.lean:601` (theorem `below`, which unfolds `horizon` and proves `10³ ≤ horizon` by
`Nat.pow_le_pow_right` with two `decide`s on `0 < 10`, `3 ≤ 5000`); `1100 in` at
`DiskPanel.lean:184` (`card ≤ (M+b+2)^1000`, symbolic). Elaborator-only, see §1.1.

### 2.3 `decide`, `norm_num`, `rfl`, `omega` on big-number goals

331 `decide`-family lines in the closure (`out/decide-sites.tsv`); none is `native_decide`,
`decide +kernel` or `simp (config := {decide := true})`. Filtered for lines with ≥ 4-digit
numbers or powers: six, all small closed facts — `PhaseBSlabs.lean:240` (`100 ≤ 10000`, the side
condition of `HasCompression`, `GrammarSpec.lean:113–119`), `Binary.lean:111` (`161 ≤ 184`,
`161 ≤ 286` from `gcongr`), `Wall.lean:209` (`10 ≤ 210`), `GrammarExpand.lean:239`
(`0 < 1000`), `SeparatorGraded.lean:210` (default `k ≤ 4096`), `Resonance/Derived.lean:115` (a `mono` side condition between small multiplicities). No
`norm_num`/`omega` on a line carrying a power ≥ 64 with a literal base; the one `rfl` is
`Primes/Scale.lean:89` (`X = m²·b¹⁰⁰`, unfolding a definition).

## 3. Independent recomputation

`python3 -I dec-intake/erh-kernel/recompute.py <slice> --controls`, output in
`out/recompute-output.txt`. B i = 2^(i·T) with T a formal variable, T ≥ 10⁵⁰⁰⁰ + 2; inequalities
between `2^(…)` are checked through rigorous sufficient conditions on exponents (e.g.
1025 < 2¹¹).

| fact (source) | recomputed | margin |
|---|---|---|
| all 141 literal B-indices in `Diag/` < `horizon` (the `dom` guard) | true | largest 10¹⁴⁰⁰, 10³⁶⁰⁰ below |
| largest bare literal in `Diag/` (10⁶) ≤ `horizon` | true | |
| `recutIndex = peak − gap/2 > peak − gap > 0` (no truncated subtraction) | true | |
| `SeparatorMeso:55` `4096 ≤ B(10²⁴)` | true | |
| `:67` `2·B(2·10⁹⁰⁰) ≤ B(10⁹⁰²)` | true | coefficient ratio 10² |
| `:68` `4·B(10⁹⁰²) ≤ 2^(10⁹⁰⁵·T)` | true | 10³ |
| `:69` `1025^(4096·10⁹⁰⁵·T)·(4·B(10⁹⁰²)+1) ≤ B(10⁹⁵⁰)` | true | log₂ LHS / log₂ RHS ≤ 4.5·10⁻⁴¹ |
| `:71` `10²⁴·32³⁴ ≤ 10¹⁰⁰` — **closed**, compared by the kernel in `dom` | true | 1.4966·10⁷⁵ vs 10¹⁰⁰ (10²⁵) |
| `:73` `4·2^B(10²⁰)+1 ≤ 2^B(10²⁴)`; `:74` `1024·B(10⁹⁰²) ≤ 2^B(10²⁴)`; `:75` `4096·10⁹⁰⁵·T+1 ≤ B(10²⁴)` | true | log₂ LHS ≈ 19,600 vs 10²⁴·T |
| `Scale.exists_large` shape (`Scale.lean:56–69`), toy instance | true | |
| `L_lit_hi`: `c ≤ 2^(log2(c−1)+1)`; `L_lit_lo`: `2^min(log2 c,5000) ≤ c` | true on 3,023 values incl. 0, 1, 2ᵏ±1, 2⁵⁰⁰⁰−1 | |
| `lt_of_dom` on a toy scale (horizon 2, far 2, T 5, N = B far + 1) | true on all 16,384 grade pairs | |
| `Pack.check` on 400 random cancelling Farkas combinations (mirroring `Table.term`) | true 400/400; false on all 394 non-cancelling | |
| `digits` lemma, exhaustive b ≤ 4, ≤ 4 slots | true | |
| `Kpower`/`Kproduct`/`enclose` identities on 309 n up to 4,096 bits | true | n^d up to 65,512 bits |
| ERH-side bookkeeping: `Binary.lean:105–115` at Q = 10⁴, `Pad.lean:145–148, 201–203` at Q = 10³, `Support:58`, `Pulse:115` at B = 10⁴ | true | `Binary` needs Q ≥ 17; given Q ≥ 10⁴ |
| `Clock.Params` hypotheses satisfiable (q = B = 10⁶, m = B⁵⁰⁰ ≤ e^B) | true | log₂ B⁵⁰⁰ ≈ 9,966 vs B = 10⁶ |
| §2.3 closed `decide` goals | true | |

**Negative controls** (12, all fire): fuel index against 10⁷⁵; `mesoSize` index 10⁹⁰⁹; `Q` index
2·gap; `L_lit_hi` with z−1; `L_lit_lo` with z+1; `dom` without its `a.t < horizon` guard;
`digits` with m = b+1; `enclose` with lower bound `1<<<(l+1)`; `Binary` at Q = 16; B-indices
against 10¹³⁹⁹; `Clock` at B = 3000; `Pack.check` on `x₀ ≤ x₀ + x₁`.

## 4. What the numbers are for

The 10⁹⁵⁰-size constants live entirely in `Transcendence/Tensor/Diagonal`, which proves
`NoCrossing` (`PatchCrossing.lean:66–81`): there is no `CrossingRule`, i.e. no family of
≤ 2^(w/D) small-height tensor terms that reproduces the crossing (swap) tensor on width-`w`
labels to precision 2^(−A·w) for all large `w`. The proof is a diagonalization
(`Final.lean:21–52`): a crossing rule gives patches, patches give compression, compression gives
phase A (a host computation is approximated by a "soup") and phase B (the soup is shrunk by a
second cut, `PhaseBProfile.lean:12–32`, which cites *Exponential approximate stabilizer rank and
Pauli tests for product states*); together they contradict `HostDiagonal` at one scale. All
quantities are budgets `B(i) = 2^(i·T)` in one hierarchy (`peak = 10¹⁰⁰⁰`, `gap = 10⁹⁰⁰`,
`horizon = 10⁵⁰⁰⁰`; "The parameters have extreme slack", `Scale.lean:15`): `B(10²⁰⁰)` fuel,
`B(10⁹⁵⁰)` block size, `B(10⁹⁶⁰)` packets, `B(10¹⁴⁰⁰)` slab size, and so on. Every phase is
stated as "∃ T, ∀ s : Scale, T ≤ s.T → …" and the contradiction takes a scale from
`Scale.exists_large (max ta tb)` (`Final.lean:34–36`), which builds T = 2^(2u) for any u. So
the constants are **slack in asymptotic resource bounds**; there is no finite range below a
threshold to be checked by computation, and none is. `NoCrossing` enters the ERH route at
`ExtendedRiemannHypothesis/Price/TensorHeight.lean:37–54` ("Combine the diagonal estimates with
the geometric price bounds and transference. Cube amplification then provides the height
obstruction"); how the height obstruction is used in the ERH argument was not traced here.

On the ERH side proper the large exponents (`B⁶⁰⁰⁰`, `Q⁴⁹⁷`, `B⁵⁰⁰ ≤ m`, `m¹⁰⁰`) are powers of a
free large parameter (`Resonance.Params.B ≥ 10⁴`, `Clock.Params.B ≥ q ≥ 10⁶`, `Q ≥ 1000`),
used inside `∀ᶠ … in atTop` statements (e.g. `Primes/Round/Numerics.lean:127–146`); they are
scale separations of a Stepanov/pulse construction, proved symbolically by `scl`, `field_simp`,
`linarith`. Again no finite exceptional range appears. The one consistency question — whether
the parameter structures are inhabited — holds at the boundary values (§3).

## 5. Instrument notes

- Scanners strip comments and string literals crudely (`inventory_strip.py`); a token inside a
  quoted identifier could be missed. Counts were cross-checked against raw `grep -w`.
- First-draft control `dom` without the `t` guard **did not fire** because the toy N
  (2^(B 3)) dwarfed every toy monomial; with N = B(far)+1 the guard is load-bearing and the
  control fires. The genuine check passes with both N. Recorded, not dropped.
- The `Pack.check` port mirrors `Table.term` and `mkTable` (`Pack.lean:438–496`) for the
  contradiction mode only; the `concludeLE`/`concludeLT` target mode was not ported.
- The literal-B-index regex catches `s.B (10^k)` and `s.B n`; indices built from
  expressions (`base*32^n`, `2*gap`, `peak-gap`, `recutIndex`) were transcribed by hand.

## 6. Coverage ledger

| category | found | read | recomputed |
|---|---|---|---|
| tactic implementations (files) | 13 | 6 in full (`Bound`, `BoundCore`, `Scale`, `Pack`, `Tactic`, `Numerics`); `GenericPoint` 60–340; `Scl`, `Rules`, `Generate` in part; `Search`, `Cuts`, `Simplex`, `AppKey` at declarations and constant references only | — |
| `diag_bound` sites | 156 | 8 explicit goals (`SeparatorMeso:55–75`) + context of ~20 | 8 (as statements); 148 implicit not |
| `scl` / `pulse_bound` sites | 71 / 80 | names and hypothesis lists only | 0 (goals implicit; checked bookkeeping of 6 symbolic chains instead) |
| `generic_point` sites | 1 | 1 | n/a |
| literal powers ≥ 64 | 220 lines | grouped; all `Diag/` budget definitions read | every closed one |
| numerals ≥ 20 digits | 0 | — | — |
| `exponentiation.threshold` | 16 (+1 doc) | 16 | n/a |
| `decide` lines | 331 | 6 on big-number lines | 6 |
| kernel `Bool` certificate kinds | 9 (§1.1–1.2) | 9 with their correctness theorems | 9 as properties on samples, with controls |

**For an independent kernel first** (lesson 21: the clock is set by kernel decisions):
1. The 13 `diag_bound` files in `Diag/` (`PhaseBOutput` 35 sites, `PhaseBSlabs` 18,
   `HostSimulate` 17, `PhaseALoomHost` 17, …): unchecked-by-elaborator terms, and every `dom`
   evaluates `10⁵⁰⁰⁰`; a divergence in GMP `Nat.pow`/`Nat.ble` or in unfolding `HPow` to
   `Nat.pow` would show here first.
2. The 33 `scl`/`pulse_bound` files under `ExtendedRiemannHypothesis/{Clock,Resonance,DigitSum}`:
   `Pack.check` scores and `enclose` powers up to ~65k bits.
3. Next step that would close the gap this pass leaves: a `run_cmd` over the built `.olean`s
   (lesson 15) that walks the proof terms of those files, collects every
   `lt_of_dom`/`L_lit_*`/`Pack.finish|conclude*`/`Kpower|Kproduct|enclose` application with its
   literal arguments, and feeds them to `recompute.py`'s checkers. That needs the build, which
   this pass did not touch.

## 7. Reproduce

```bash
S=…/scratchpad/erh/slice; K=audits/dec-intake/erh-kernel
cd $S && find OAI -name '*.lean' | sort > $K/slice-files.txt
python3 -I $K/inventory.py $S $K/slice-files.txt $K/out      # bignum.txt, counts.txt
python3 -I $K/sites.py $S $K/slice-files.txt $K/out/tactic-sites.tsv
python3 -I $K/decide_sites.py $S $K/slice-files.txt $K/out/decide-sites.tsv
python3 -I $K/recompute.py $S --controls                      # 34 checks, 12 controls
```

## 8. Plain-language summary

The Lean proof of RH/GRH/ERH carries three home-made tactics and constants like 10⁹⁵⁰. Read
closely, none of the tactics can sneak a statement past Lean's kernel: each one writes an
ordinary proof out of lemmas that are themselves proved, and two of them skip the usual
front-end type check, which only means the kernel does all of the checking. Where the kernel is
asked to compute, it computes with whole numbers of at most a few tens of thousands of digits,
mostly to compare indices like 10⁹⁰² against 10⁹⁵⁰; every such comparison we could see in the
source we redid by an independent method, and all hold, most with enormous room. The huge
constants are not hidden finite checks: they are generous budgets in a "for all sufficiently
large scales" argument about tensor networks that the ERH proof uses, and the argument picks
its scale by an existence lemma. So this layer gives no reason to doubt the headline, and none
to confirm it: the mathematics was not read, the 148 implicit `diag_bound` goals and all `scl`
certificates were not re-derived, and no second kernel has checked the build.
