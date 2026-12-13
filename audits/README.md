# Audits

Reports from running this agent at real, published artifacts.

Plain-language overviews: [`SUMMARY-openai-NavierStokesAndEuler.md`](SUMMARY-openai-NavierStokesAndEuler.md),
[`SUMMARY-qinz1yang-differential-geometry.md`](SUMMARY-qinz1yang-differential-geometry.md),
[`SUMMARY-RBarish-FourColorTheorem-Lean4.md`](SUMMARY-RBarish-FourColorTheorem-Lean4.md)
[`SUMMARY-openai-ten-proofs-GapCVP.md`](SUMMARY-openai-ten-proofs-GapCVP.md)
and [`SUMMARY-openai-math-MatrixMultiplication-9-4.md`](SUMMARY-openai-math-MatrixMultiplication-9-4.md).

They are kept in the repo for one reason: **a verdict whose method is not
reproducible is an opinion.** Each report states the commit it audited, which
rungs actually ran, what it did not cover, and how to re-run the mechanical
half. Disagreeing with one should be a matter of re-running it, not of trusting
the auditor.

| date | artifact | verdict | escalations |
|---|---|---|---|
| 2026-09-15 | [openai/NavierStokesAndEuler](2026-09-15-openai-NavierStokesAndEuler.md) | no defect found | 3, for expert review |
| 2026-09-16 | [openai/NavierStokesAndEuler — kernel trust](2026-09-16-openai-NavierStokesAndEuler-kernel-trust.md) | no defect found | kernel-exposure surface classified; closing-`rfl` defeq goals unbounded |
| 2026-09-18 | [openai/NavierStokesAndEuler — final](2026-09-18-openai-NavierStokesAndEuler-FINAL.md) | no defect found | E-A4 closed clean by compile; coverage stated in tiers |
| 2026-09-28 | [qinz1yang/differential-geometry — Poincaré](2026-09-28-qinz1yang-differential-geometry.md) | no defect found; con-leche accepts 50 theorems incl. most of the README list; headline `#print axioms` not run (memory-bound closure) | route read to the analytic core; 4 unsupplied predicates, all off route |
| 2026-09-20 | [openai/NavierStokesAndEuler — paper alignment](2026-09-20-openai-NavierStokesAndEuler-paper-alignment.md) | no load-bearing weakening; headline EXACT | 4 open checks, none a defect; docstrings cite a draft numbering |
| 2026-09-30 | [RBarish-UTokyo/FourColorTheorem-Lean4 — metaprogramming](2026-09-30-RBarish-FourColorTheorem-Lean4-metaprogramming.md) | no defect; headline EXACT vs Gonthier's `realplane.v` (ℝ specialisation declared); engine's "nothing here is trusted" holds by reading and by kernel controls; 2 of 633 certificates accepted by leanchecker, con-leche, con-ron, nanoda | route walk not done |
| 2026-10-04 | [anthropics/formal-math — percolation, θ(p_c) = 0](2026-10-04-anthropics-formal-math-percolation.md) | no defect at scope; headline PAIRED, EXACT; trust surface empty; not built | route walk and no-supplier pass not done |
| 2026-10-04 | [nasqret/semibase-order6 — finite bases of order-six semigroups](2026-10-04-nasqret-semibase-order6.md) | no defect at scope; headline BARE, EXACT; `Derives` is exactly equational logic; catalogue recomputed (15,973 tables, pairwise inequivalent); trust surface one tactic macro; not built (220 GB) | axiom rung, checkers and route walk not done |
| 2026-10-04 | [openai/ten-proofs — GapCVP, n^{1/400}-hardness of CVP](2026-10-04-openai-ten-proofs-GapCVP.md) | no defect; statement EXACT (three deviations, all stronger); Cook–Levin, gap core and transfers EXACT; no-supplier clean; built here: 3 axioms, comparator "okay", export accepted by leanchecker, con-leche, con-ron, nanoda; `IsNP` inhabited by an elaborated control | comparator pass covers scaffolding only (`definition_names` holes — shown by a mutated-factor challenge that still passes); hole bodies matched at elaborated-term level; the artifact itself never exhibits a language in NP |
| 2026-10-07 | [openai/math — corpus look (405 challenges)](2026-10-07-openai-math-corpus-look.md) | no defect at scope; four statements PAIRED, EXACT (DimensionTenPair, LaughlinGap, FourRowPermanent, PlaneColoring), each a stated subset of its paper; trust surface empty across 25.9 M lines (one harmless `axiom` in a challenge file); con-leche never tried by the authors (nanoda off in 402/405 configs, review "unchecked"); built and replayed here: con-leche and con-ron accept all four headlines incl. 634-digit `decide +kernel` literals; leanchecker and nanoda accept three | 401 statements unread; the nine definition-hole configs diffed at the elaborated level (eight closed, DefocusingNLS textual only); 227/405 challenges absent from the yaml's `main_results`; LaughlinGap's 2,297 kernel decisions exceed a 101-min leanchecker budget |
| 2026-10-08 | [openai/math — result 107, ω ≤ 9/4 over ℂ](2026-10-08-openai-math-MatrixMultiplication-9-4.md) | no defect; headline PAIRED, EXACT; six-reader reconstruction of the paper's argument, every construction executed in Lean, nine numeric reproductions incl. negative controls; authors' comparator config passes (full statement check, no holes); route built here (129 modules, 16 min): 3 axioms; export (49,693 decls) accepted by leanchecker, con-leche, con-ron, nanoda; Brouwer from a patched external package, scanned clean | one model family; companion theorems unread; algorithm non-constructive as in the paper |
| 2026-11-20 | [alpo.ge `lean.tar.gz` — claimed RH and GRH for Dirichlet L-functions](2026-11-20-alpo-ge-riemann-hypothesis.md) | **ESCALATE**: neither confirmed nor refuted; headline not built (175,187 files, all in the import closure; ≥ 12 CPU-days); statement BARE, EXACT (Mathlib's `RiemannHypothesis`); no `sorry`/`axiom`/`native_decide` in 17.4 M lines; Mathlib pin is an upstream tag; 174-module random compile sample all built | full build, `#print axioms`, independent kernels, route walk and any reading of the mathematics not done; three custom elaborators and 85,862 `rfl`-closed theorems for the kernels first |
| 2026-11-20 | [alpo.ge `lean.tar.gz` — metaprogramming, big integers, kernel computation](2026-11-20-alpo-ge-riemann-hypothesis-kernel-surface.md) | no defect at scope; custom elaborators (`kexactB`, `kcopy`, `cpt_copy_thms`) read and cannot add an unchecked declaration; every located kernel-evaluated fact recomputed in Python: 414 modular-power steps, primes to 186 digits, five Chebyshev-type loops to 131,072, three ladders, an 878-prime table; eleven negative controls fire | ~240 sites pass terms to the kernel with no elaborator defeq check — first for an independent kernel; E4 (free certificate constructor in the resolution-of-singularities development) closed by trace; small finite `decide +kernel` goals and one gcd table not recomputed |
| 2026-11-20 | [alpo.ge `lean.tar.gz` — reconstruction of the mathematical argument](rh-intake/argument/SUMMARY.md) | no defect found in 27 explainer nodes and 2 reviews; mechanism identified (Legendre-type divisibility of Taylor derivatives of CM theta functions at inert primes vs Fock-space Cauchy bounds and Chowla–Selberg, compared through Bost's slope inequality along ≈ √x theta lifts); normalisations match on both sides; magnitude accounting closes exactly at x^{1/2+O(ε)}; nothing compiled | rests on unread in-tree theorems beyond the known literature: exponentially precise limit multiplicity and Bessel-period near-orthogonality on U(k+r, r+1), a per-edge rank bound, a Selmer bound via U(3) congruences; sixteen inter-node corrections recorded |
| 2026-11-28 | [alpo.ge `lean.tar.gz` — final status](2026-11-28-alpo-ge-riemann-hypothesis-final-status.md) | **no defect found; not confirmed by this audit.** External report (not re-verified here) of a full compile, clean `#print axioms` and acceptance by nanoda, the default kernel, con-leche and con-ron for the archive with our SHA-256; argument reconstructed from the live path in 108 nodes over 17 rounds, two cold reviews (one adversarial), six numerical experiments with controls; about 50 inter-node corrections; 2 escalations raised and closed by trace | reconstruction unreviewed by a mathematician and by a second model family; what truly carries the √x barrier not established; geometric inputs under the covolume, content bodies under near-orthogonality and the count, and in-tree proofs of classical theorems taken at their statements |
| 2026-12-13 | [openai/math — matrix multiplication exponent ω = 9/4](2026-12-13-openai-math-matrix-multiplication-exponent.md) | **no defect found**; statement EXACT and identical to the challenge after binder normalisation; the headline's 592-module closure (258k lines, Mathlib only) has no `sorry`/`axiom`/`native_decide`/metaprogramming, built here in an isolated project with `[propext, Classical.choice, Quot.sound]` and replayed by `leanchecker` (592/592 modules); both new load-bearing results read to a mechanism and tested numerically against known spectral points, upper bounds and cut constraints with no contradiction | no external kernel ran (1.2 GB export produced); comparator not run; about 90% of proof bodies unread; the claim (ω = 9/4 and a superlinear lower bound in a model containing Boolean circuits) is far beyond the literature and unreviewed; the Lean headline is stronger than any manuscript |
| 2026-12-14 | [openai/math — flat diagonal law, shared bit = mean width](2026-12-14-openai-math-spectral-flat-law.md) | no defect found at statement scope; headline BARE, matches README and the paper's Thm 5.3 (Lean more general); 179-module closure (27k lines, Mathlib only) has no `sorry`/`axiom`/`native_decide`/metaprogramming by source scan; `meanWidth` = standard normalised mean width (hand + Monte Carlo, negative controls); CAT(0) and joint-convexity hypotheses discharged by proved in-tree theorems; mean width satisfies every assumed price law; 159 modules not covered by the 9/4 audit | **not built**: no `#print axioms`, no checker; non-vacuity for charts larger than a point rests on unaudited flat-existence chains (`matrix_spectral_plane`, 7,242 modules; `prime_flats`, 18,768 modules); paper Thms 1.1/1.2 not in this closure |
| 2026-12-14 | [openai/math — December 11–12 results (ERH/RH, abc, Schanuel, p-adic Schanuel, odd zeta, Leopoldt, Gross–Kuz'min, Vojta, Zilber–Pink): statement rung](2026-12-14-openai-math-december-statements.md) | **statement rung and source scan only; nothing built, no axioms printed, no kernel ran.** EXACT: RH (Mathlib's `RiemannHypothesis`), GRH, ERH (quantified over continuations because Mathlib's `dedekindZeta` is junk 0 in the strip; a continuation is constructed in the solution environment), classical abc, Schanuel, p-adic Schanuel, π and odd ζ over Q̄, Leopoldt; Gross–Kuz'min EXACT by reading; "explicit" abc constant is a 5-fold tower, vacuous for every computable triple; all comparator configs have empty `definition_names`; every closure Mathlib-only, zero overlap with the 9/4 closure, zero `sorry`/`axiom`/`native_decide` | Vojta, strong Bombieri–Lang, Zilber–Pink UNDECIDED (hundreds of lines of in-file AG / Shimura definitions; non-vacuity of `GeneralType`/`Mixed` not shown); Mumford–Tate has no Lean statement; `CONTENTS.md` claims a uniform curve bound and Tarski decidability that the Lean scope notes disclaim; build the ERH closure (1,081 modules, 200k lines) first |
| 2026-12-14 | [openai/math — RH, GRH and ERH (Dedekind zeta): slice build](2026-12-14-openai-math-erh-build.md) | **no defect at this rung**: three statements EXACT and identical to the challenge; closure of 1,081 modules (200k lines, Mathlib only) built in an isolated project, 0 errors, `[propext, Classical.choice, Quot.sound]`, replayed by `leanchecker` (1,081/1,081) | no external kernel; mathematics unread; two custom tactics skip the elaborator's type check and make the kernel evaluate arithmetic up to 10^5000 (see the kernel-surface row) |
| 2026-12-14 | [openai/math — RH, GRH, ERH: metaprogramming and kernel computation](2026-12-14-openai-math-erh-kernel-surface.md) | **no defect at this scope; source reading and recomputation only, nothing built or checked by this pass.** `diag_bound` (156 sites), `scl` (71 + 80 via `pulse_bound`), `generic_point` (1) build ordinary proof terms from in-tree theorems; none touches the environment; `diag_bound` and `scl` assign goals via `checkedAssign` with no elaborator type check (kernel is the only check, as `kexactB`); both use kernel `Nat` literal certificates (`dom` grade order evaluating 10^5000, Kronecker-packed Farkas `Pack.check`, `enclose` up to ~65k bits) whose correctness theorems are proved; no numeral ≥ 20 digits; every 10^950-size constant is a symbolic index of `B i = 2^(i·T)`, slack in an "∃ T, ∀ large scale" diagonal argument closed by `Scale.exists_large`; 34 recomputations true (tightest 10^24·32^34 ≤ 10^100), 12 negative controls fire | 148 implicit `diag_bound` goals and all `scl` certificates not re-derived (need an `.olean` proof-term walk); `Scl/Search`, `Cuts`, `Simplex`, `AppKey` read at declarations only; independent kernel on the 13 `Diagonal` files first |

## How to read one

Four rules the reports follow, each of which exists because the opposite is a
way to mislead with a true sentence:

1. **An escalation is not an accusation.** It marks a place a human expert
   should look. Several become non-findings once traced — E3 in the
   NavierStokes report did, and the trace is recorded rather than the flag
   quietly dropped.
2. **A clean mechanical rung is a beginning, not a verdict.** No hole and no
   trust surface says nothing about whether the theorem proved is the theorem
   intended. That is the coherence rung's question, and on a bare claim no
   checker can answer it at all.
3. **What did not run is stated as prominently as what did.** An audit that
   hides its own gaps is worth less than one that does not. If Comparator was
   not run, the report says so at the top, not in a footnote.
4. **The auditor's family is recorded.** An auditor reading an artifact from
   its own model family is not an independent test.

## Reproducing the mechanical rung

Every script is stdlib-only, reads source (no Lean toolchain), streams files,
prints progress to stderr, and states both of its error directions in its
docstring. In playbook order (§5):

```bash
R=/path/to/lean-project
SEED=Some.headline_theorem          # repeat --seed for several headlines

# 1. manifest, trust surface, and every metaprogramming site LISTED
#    (run_cmd, macro, elab, syntax, notation, set_option, attribute, #eval,
#    implicit-use attributes on defs) with file:line and three lines of text
python3 audits/scan_repo.py $R --md SCAN.md
python3 audits/scan_kernel_risk.py $R

# 2. the dependency cone from the headline (name-level; see its docstring)
python3 audits/cone.py $R --seed $SEED -o CONE.csv
#    ... and the route a reader walks: in-cone declarations by BFS depth
python3 audits/cone.py route --cone CONE.csv -o ROUTE.md

# 3. no-supplier over the route. Under a "missing results are named, not
#    sorry-ed" convention, add --convention named-hypothesis: it also lists
#    Prop-valued defs and classes, and predicates supplied only CONDITIONALLY
#    (by a theorem that assumes another unsupplied predicate), with the chain
python3 audits/nosupplier.py $R --cone CONE.csv --convention named-hypothesis \
    -o NOSUPPLIER.csv                  # also writes NOSUPPLIER.md

# 4. dead code: which declarations assume an unsupplied predicate (directly,
#    or because every consumer does). Takes NOSUPPLIER.csv's no_supplier and
#    conditional rows, so confirm those by reading first
python3 audits/cone.py $R --seed $SEED --unsupplied NOSUPPLIER.csv -o CONE.csv

# 5. classify citations (a paper-alignment table, a worker's file:line list):
#    route / dead / orphan / above_seed / wrapper / unknown, with consumer counts
python3 audits/cone.py join CONE.csv CITATIONS.csv -o JOINED.csv

# 6. the coverage ledger, in tiers, from the worker reports
python3 audits/ledger.py CONE.csv reports/ -o LEDGER.md
```

`CITATIONS.csv` needs `file` and `line` columns; every other column passes
through. A worker report declares what it read line by line with a line of its
own, `READ-LINE-BY-LINE: path/to/File.lean` (optionally `:START-END`); anything
else it cites only counts as "named" or "cited", never as read. `ledger.py`
lists declarations that do not resolve rather than dropping them.

`scan_repo.py` alone runs the manifest scan (`sorry`, `admit`, `axiom`
declarations) and trust-surface scan (`native_decide`, `addDecl`, raw `Expr`
work, `macro`/`elab`, hash-for-equality), both over comment-stripped source —
because the comments were written by whoever submitted the artifact, and are
evidence about the author rather than about the proof.

A CONE.csv written before 2026-09-28 has only the first six columns; `route`
and `join` refuse it and say to re-run `cone.py`. The instruments are tested
against a synthetic project with a known answer for every tool
(`tests/test_audit_tools.py`).

The coherence rung is not reproducible by a script: it is agents reading. Each
report quotes what the auditors actually said, so the reasoning can be judged
even where the run cannot be repeated byte for byte.

## The statement rung for a bare claim (`statement.py`)

For a BARE claim (no independently authored challenge, so no Comparator),
PLAYBOOK §1.1 makes the statement check the whole first job. `statement.py`
does not answer "is this the theorem that was claimed?" — nothing mechanical
can — it puts what the answer depends on in one file:

```bash
python3 audits/statement.py PROJECT MODULE THEOREM \
    [--mathlib DIR] [--toolchain-src DIR] \
    [--reference REF.md] [--no-lean] -o STATEMENT.md
```

- the theorem's source, each binder (hypothesis or instance argument) on its
  own row, the conclusion, and the `namespace`/`open`/`variable`/`universe`/
  `set_option`s in scope — including the lakefile's project-wide
  `leanOptions`, which no file shows;
- every constant and notation in the signature resolved **by source** (the
  project, `.lake/packages/*` or a Mathlib checkout given with `--mathlib`,
  then the toolchain's `Init`), with docstring, binders, `extends`, fields
  or body — one level down, each with a `root:path:line`;
- forgetful instances out of the assumed classes (`SimplyConnectedSpace ⟹
  PathConnectedSpace ⟹ ConnectedSpace`), by source grep, two steps;
- the Lean rung — `#check`, `#print`, `#print axioms`, and `#print` of each
  resolved constant — only when the module's `.olean` exists; otherwise the
  dossier says it did not run and why. The tool never builds the project.

`--reference REF.md` is a file the auditor writes **before** reading the
Lean: the claim in words, one clause per list item, conclusion under a
`## Conclusion` heading. The tool pairs each clause with the Lean clause it
overlaps most (camel-case splitting, notation expansion, a small synonym
table) and lists what matched nothing on either side. The pairs are
pointers; the unmatched lists are the output. Worked example:
[`dg-intake/`](dg-intake/) — `REFERENCE-poincare.md` and the dossier
`STATEMENT.md` for differential-geometry's `poincare_conjecture`.

## con-leche as a checker tier (`safeverifyagent.checkers.ConLeche`)

[con-leche](https://github.com/leanprover/con-leche) is an external checker
written in Lean with its own term representation, proven in Lean not to
accept a proof of `False` in `--verified` mode. It reads a `lean4export`
NDJSON stream, so it shares nothing with Lean's C++ kernel or with nanoda.

```python
from safeverifyagent.checkers import ConLeche
cl = ConLeche.discover()          # $CON_LECHE (binary or repo), PATH, ~/.local/bin
nd = cl.export(project_dir, "Mod", decls=["Mod.headline"])   # $LEAN4EXPORT
v = cl.check(nd, verified=True, jobs=8)
v.outcome, v.tier, v.mode, v.axioms
```

The verdict comes from the parsed verdict line (which names its mode),
cross-checked against the exit code: 0 accept, 1 reject, 2 `declined` (a
statement about the checker, not a vote), 3 error, and an out-of-memory
panic — also exit 1 — is an error, not a reject. `--trusted` runs are tier
`high-trusted`: outside the proven theorem, and `Finding` refuses to file
them `formal`. `axioms` lists the axiom records the stream declares; export
one theorem's cone (`decls=`) so that list means what `#print axioms` means.
Build `lean4export` at the project's toolchain (the commit whose
`lean-toolchain` matches). Scope of the theorem: `DESIGN.md` §3.
