# Exact stationary analysis of the M/G/k queue by a positive series with uniform error bounds

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/MGk-Exact-Stationary-Analysis.pdf) · [LaTeX](paper/MGk-Exact-Stationary-Analysis.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

A first-come, first-served queue has $k\geq1$ identical servers and Poisson arrivals at rate $\lambda>0$. The service times are independent, identically distributed and independent of arrivals. Their common law is nonnegative with finite mean. The load satisfies $\lambda\mathbb E[S]<k$.

The stationary law of the ordered workloads and the full schedule is a sum of nonnegative measures. Histories of at most $m$ arrivals from an empty system determine a lower measure $\nu_m$. Its missing mass $R_m=1-\nu_m(\mathcal X)$ tends to zero. A single stopping rule works for every measurable event $H$.

$$
\nu_m(H)\leq\pi(H)\leq\nu_m(H)+R_m.
$$

Taking the entire state space gives equality in the upper bound. The proof uses the difference between the load and the finite-step expected number of busy servers to bound the error in the empty-state probability.

## Formal results

[Comparator](comparator.json) checks 7 declarations in the `MGkQueue` namespace. The four lemmas in `MGkQueue.lean` establish the properties of the transition used in the three principal statements in `Solution.lean`.

| Preprint | Lean declaration | Result |
| --- | --- | --- |
| Section 2 | [`kw_meas`](MGkQueue.lean) | The update of the ordered workloads is measurable. |
| Section 2 | [`state_idle`](MGkQueue.lean) | Zero workloads characterize the empty state, including the job schedule. |
| Section 2 | [`schedule_valid`](MGkQueue.lean) | The update preserves the first-come, first-served schedule constraints. |
| Section 2 | [`schedule_meas`](MGkQueue.lean) | The schedule update is measurable. |
| Theorems 1 and 3, Lemma 2, Section 6 | [`stationary_series`](Solution.lean) | The concrete queue has a unique stationary probability. The positive series gives a uniform event bound, response tails and a time-occupation identity. Little’s law holds in the extended nonnegative reals. A finite second moment gives convergent bounds on the mean wait. |
| Theorem 3 | [`moment_identity`](Solution.lean) | The mean least workload times spare capacity, plus mean workload spread, equals half the second service moment on the normalized clock. The equality allows infinity. |
| Section 7 | [`one_server_mean`](Solution.lean) | With one server and a finite second moment the formula reduces to the Pollaczek–Khinchine mean wait. |

The stationary law requires only a finite first moment and strict stability. A finite second moment is used for the convergent mean-wait bounds and the one-server formula. The series uses finite-dimensional integrals against the input law. The error bound controls truncation. Numerical integration error and a universal running-time bound are outside the formalization.

## Background and proof files

The workload update follows [Kiefer and Wolfowitz](https://doi.org/10.1090/S0002-9947-1955-0066587-3). Earlier approaches include [regenerative approximations](https://doi.org/10.2307/1426474) and [Breuer’s operator-geometric analysis](https://www.kent.ac.uk/smsas/personal/lb209/files/mgc1.pdf). The missing mass of the finite approximation bounds the error for every measurable event.

The original formalization used Lean 4.24.0. The Lean 4.36.0 versions of [MGkQueue.lean](MGkQueue.lean) and [Examples.lean](Examples.lean) adapt finite sums, measurability arguments and tactics to the newer Mathlib. The parameter `K` in the main theorem is the number of servers. Internally `State j` has `j + 1` servers. Workload clocks use mean interarrival times. The bounds on waiting times use the original units.

## Reproducing the checks

Use Git, Elan and a 64-bit Linux system with Bubblewrap for Comparator. The first command downloads the dependencies and compiled cache. The [toolchain](lean-toolchain) selects Lean 4.36.0 and the [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies.

```sh
lake exe cache get Mathlib.Probability.Distributions.Exponential \
  Mathlib.Probability.Kernel.Composition.MeasureComp \
  Mathlib.Probability.Kernel.Composition.IntegralCompProd \
  Mathlib.MeasureTheory.Integral.Layercake Mathlib.Data.Fin.Tuple.Sort \
  Mathlib.Analysis.Normed.Group.Tannery Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Measurability Mathlib.Tactic.Ring \
  Mathlib.Tactic.NormNum Mathlib.Tactic.GCongr
lake build
lake env lean Verify.lean
lake env lean CheckSubmission.lean
lake comparator --config comparator.json
```

[Verify.lean](Verify.lean) checks 20 declarations in the proof development. [CheckSubmission.lean](CheckSubmission.lean) prints the [compared statements and their axiom dependencies](Statements.txt). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Every proof hole in `Challenge.lean` marks a target listed in `comparator.json`. The solution imports the proofs independently of the challenge.

Comparator accepted all selected statements locally. Lean, Con-Ron and NanoDa accepted the exported proofs. Bubblewrap could not mount its temporary filesystem, so the local comparison ran without its nested sandbox. The [Palomar preflight](.github/workflows/preflight.yml) runs separately on GitHub Actions for the selected commit.

## Authorship and review

AI tools assisted with research, programming and writing. The main AI contribution to the proof came from GPT-6.2 Astra. OpenAI Codex (GPT-6) ported the Lean files, prepared the comparison, checked the statements against the preprint and ran the local tests. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Versions

[v1](https://zenodo.org/records/24968774) · 8 Dec 2026  |  [v2](https://zenodo.org/records/25646905) · 26 Dec 2026
