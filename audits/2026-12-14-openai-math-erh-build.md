# openai/math — RH, GRH and ERH (Dedekind zeta): slice build and axiom check

Status: **the closure of the three theorems built here with clean axioms and statements
identical to the challenge, 2026-12-14; no defect found at this rung.** What did not run: no
externally developed kernel; the comparator itself (its two checks were reproduced by hand);
the repository's `lakefile.lean`; any reading of the mathematics. `leanchecker` replayed all
1,081 modules and a kernel-surface pass was done (§4). The statement rung is in
[`2026-12-14-openai-math-december-statements.md`](2026-12-14-openai-math-december-statements.md).

Artifact: `github.com/openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`;
solution module `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`; challenge
`ComparatorChallenges/ExtendedRiemannHypothesis.lean` (a modified Formal Conjectures file)
and `.json` (three theorems, no definition holes, three standard axioms). Lean `v4.34.1`,
Mathlib `d13f23b` (upstream tag `v4.34.1`). Intake: `dec-intake/erh-build/`.

## 1. What is claimed

- `riemannHypothesis : RiemannHypothesis` (Mathlib's definition).
- `generalized_riemann_hypothesis`: for q ≠ 0, a primitive Dirichlet character χ mod q and
  s with `χ.LFunction s = 0` and s not a trivial zero, Re s = 1/2.
- `extended_riemann_hypothesis`: for every number field K and every Z holomorphic on ℂ∖{1}
  agreeing with Mathlib's Dedekind zeta series on Re s > 1, zeros of Z with 0 < Re s < 1
  have Re s = 1/2.

The challenge file was read in full by the auditor (115 lines over `import Mathlib`). The
first is the same Mathlib proposition proved by the unrelated alpo.ge artifact audited in
November, so two independent Lean developments now claim it.

## 2. Verdict by rung

| rung | result |
|---|---|
| statement | EXACT for all three (details in the statement report). `IsDedekindZeta` is satisfiable and unique on ℂ∖{1}; quantifying over it avoids Mathlib's junk value in the strip. |
| statement equality | the project constants reachable from the three theorem types (4: `ExtendedRiemannHypothesis`, its `_proof_1`, `IsDedekindZeta`, `GRH.trivialZeros`) dumped from both environments; identical after normalising hygienic binder names. |
| closure | 1,081 project modules, 199,784 lines; Mathlib and Lean core only; no module shared with the 9/4 closure. 631 modules under `NumberTheory/ExtendedRiemannHypothesis`, 377 under `NumberTheory/Transcendence`, 36 under `LinearAlgebra/SpectralBooks`. |
| trust surface | zero `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `run_cmd`, `#eval`, `initialize`, `IO.`. Three files define custom tactics: `generic_point` / `event_here` / `it_suffices_eventually` (`Transcendence/Shared/GenericPoint.lean`), `scl` (`Transcendence/Arith/Scl.lean`), `diag_bound` (`Transcendence/Tensor/Diagonal/Bound.lean`). Their entry points were read: each elaborates terms and assigns or closes the goal; none calls `addDecl`, `modifyEnv` or evaluates compiled code. Full read in the kernel-surface pass. |
| build | isolated project, minimal lakefile, Mathlib at the pinned commit: 10,007 jobs, 0 errors. SHA-256 of every file built in `dec-intake/erh-build/SLICE-SHA256.txt`. |
| axioms | `[propext, Classical.choice, Quot.sound]` for each of the three theorems. |

## 3. Kernel exposure, first look

Unlike the 9/4 closure this one contains large explicit powers (10^200 … 10^960 in
`Transcendence/Tensor/Diagonal/PhaseBProfile.lean`, `SeparatorMeso.lean`), 17
`set_option exponentiation.threshold`, 162 uses of `diag_bound`, 147 of `scl`, 31 of
`generic_point`. No source literal exceeds 11 digits and there is no `decide +kernel`.
Whether the kernel evaluates arithmetic at these sizes, and independent recomputation of the
numeric facts, are the subject of the kernel-surface pass.

## 4. Results appended after this report was first written

- **`leanchecker`.** All 1,081 project modules replayed in 28 batches of 40 with
  `LEAN_NUM_THREADS=1`; every batch exit 0, 139–154 s each
  (`dec-intake/erh-build/LEANCHECKER.txt`). It shares Lean's kernel, so this checks the
  stored environment, not the kernel. Mathlib's modules were not replayed.
- **Kernel-surface pass**
  ([`2026-12-14-openai-math-erh-kernel-surface.md`](2026-12-14-openai-math-erh-kernel-surface.md)).
  No defect. No file touches the environment. `diag_bound` (156 sites) and `scl` (151 sites
  including a macro) assign goals through `checkedAssign`, which in this Lean version does
  not type-check, so the kernel is the only checker at those sites; both emit reflective
  certificates closed by `Eq.refl true` that make the kernel evaluate natural-number
  arithmetic on operands up to 10^5000 (16,610 bits) and powers up to about 65,000 bits,
  with the checkers' correctness theorems proved in the tree. The 10^k constants are slack
  indices in an existential-scale diagonal argument; no finite range is computed. 34 closed
  numeric facts recomputed in Python, all true; 12 negative controls fire. Not re-derived:
  148 implicit `diag_bound` goals and all `scl` certificates, which exist only after
  elaboration.

## 5. Plain-language summary

The Lean file states the Riemann hypothesis, GRH for primitive Dirichlet characters and the
extended Riemann hypothesis for Dedekind zeta functions correctly, and the 1,081 modules they
depend on compile from source against upstream Mathlib with only the three standard axioms.
As with the 9/4 audit this shows there is no source-level trick; it does not show the
mathematics is right, and no independent kernel has checked it here. This proof, unlike the
9/4 one, uses custom tactics and very large constants, which is where a checker fault would
most plausibly matter.
