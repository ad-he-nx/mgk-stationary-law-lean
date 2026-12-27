# Stationary waiting times in the M/G/k queue

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/MGk-Waiting-Time.pdf) · [LaTeX](paper/MGk-Waiting-Time.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Theorem index](Theorems.md) · [Palomar metadata](formalization.yaml)

Let $W$ be the time from arrival to the start of service in a stationary first-come, first-served queue. There are $k\geq 2$ identical servers. Arrivals follow a Poisson process of rate $\lambda>0$, and the independent service times have a common nonnegative law with $\lambda\mathbb E S<k$. Service times of zero are allowed.

Both $\Pr(W>t)$ and $\mathbb E W$ have series with nonnegative rational terms. Each term uses finitely many observations of the arrival rate and the service distribution function. Only the probability series requires observations of the threshold. With the service mean also available, one finite table bounds the tail to any prescribed accuracy for **all** $t\geq0$, including the probability that a customer has to wait.

## When is the mean finite?

Write $Y=\lambda S$, $a=\mathbb E Y$, $r=k-\lfloor a\rfloor$ and $d(x)=\mathbb E[(Y-x)^+]$. For $b>0$ put $M(b)=\mathbb E[Y\min(Y/b,1)]$.

| Load | Criterion for a finite mean wait |
|---|---|
| $a=0$ | The wait is zero almost surely. |
| Noninteger $a$ | $\int_0^\infty d(x)^r\,dx<\infty$ |
| Positive integer $a$ | $\int_0^\infty d(b/M(b))^r\,db<\infty$ |

The series for the mean remains valid when the expectation is infinite.

## Formal results

[Comparator](comparator.json) checks six declarations in the namespace `WaitingTime`. The [statement file](Challenge.lean) imports only Mathlib. The proofs in [Solution.lean](Solution.lean) use the v3 library, with the two main results collected in [WaitingTime.lean](WaitingTime.lean).

| Preprint | Declaration | Conclusion |
|---|---|---|
| §2 | `stationary_realization` | A stationary FCFS queue exists under the support and load assumptions. |
| Theorem 1 | `finite_mean_iff` | The integral test characterizes finiteness of the mean, including at integer loads. |
| Theorem 1 | `uniform_tails_and_mean` | The same decreasing error bound works for every customer and threshold. The running maxima of the right sums yield the extended mean. |
| Theorem 2 | `rational_series` | Nonnegative rational coefficients give the two series. A finite list of service distribution queries suffices through each index. |
| Theorem 2 | `uniform_table` | One rational table bounds every strict tail, uniformly across stationary realizations. |
| §12.1 | `deterministic_two_servers` | For two servers, unit arrival rate and service time $1/2$, the probability of delay and the mean wait lie in the stated decimal intervals. |

The comparison uses valid rational enclosures at each precision. The [library](Theorems.md) also allows an initial period when enclosures are unavailable. The library gives the grid recursion and the algorithms for evaluating the coefficients and constructing a table.

The proof of necessity uses stationary balance. The alternative argument with a two-sided Poisson past, the halting construction in §10.4 and the finite Poisson recursion in §12 are outside the comparison. The [rational calculation](paper/verify_poisson.py) checks the finite recursion separately. The [Lean proof of the decimal bounds](DecimalCheck.lean) uses the scalar root in §12.1.

## Verification

The source archive uses Lean and Mathlib 4.24.0. This repository ports the 179 library modules to Lean 4.36.0 and [the pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The PDF and LaTeX source are unchanged.

Run the following commands from the repository root with Git, elan, Bubblewrap and Python 3 installed.

```bash
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake env lean VerifyWaitingTime.lean
lake comparator --config comparator.json
python3 paper/verify_poisson.py
```

[CheckSubmission.lean](CheckSubmission.lean) prints the [six statements and their axiom dependencies](Statements.txt). [VerifyWaitingTime.lean](VerifyWaitingTime.lean) lists the underlying results. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Palomar preflight](.github/workflows/preflight.yml) runs separately for each selected commit.

## Authorship and review

AI tools assisted with research, formalization, programming and writing. GPT-6.3 Astra made the main AI contribution to the proof. OpenAI Codex (GPT-6) prepared the Lean 4.36.0 port and the Palomar comparison. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE) applies to the original material.

## Versions

| Date | Zenodo | Contents |
|---|---|---|
| 8 Dec 2026 | [v1](https://zenodo.org/records/24968774) | Stationary law and error bound. |
| 26 Dec 2026 | [v2](https://zenodo.org/records/25646905) | Positive series for the stationary law with uniform error bounds. |
| 26 Dec 2026 | [v3](https://zenodo.org/records/25670060) | Stationary waiting times, rational series and the criterion for a finite mean. |
