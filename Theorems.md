# Guide to the Lean proofs

## The two theorems

Both statements are in [WaitingTime.lean](WaitingTime.lean), in the namespace `MGkQueue`. The [verification file](VerifyWaitingTime.lean) lists the statements and their axiom dependencies.

**Theorem 1** is `stationary_wait_and_mean`. The input consists of the server count, arrival rate and service probability law with the support and load hypotheses. The extended integral in [ArrivalProcess.lean](ArrivalProcess.lean) ensures that stability implies a finite first moment. For each customer the theorem uses one random variable, start time minus arrival epoch. It gives the uniform tail estimate, the nonnegative series for its extended expectation and the equivalence in (1). `TailTable.bounds` gives both inequalities, `TailTable.tends` gives convergence and `Certified.decreasing` gives monotonicity of the error.

**Theorem 2** is `rational_series_and_uniform_table`. The theorem takes interval observations of the service distribution and the arrival rate. The threshold is used only for the probability series. The first moment is an additional argument in the conclusion concerning the finite table. The order of quantifiers makes the table independent of the customer, the time queried and the particular stationary realization. The underlying coefficient functions and the finite record are in [WaitingSeries.lean](WaitingSeries.lean) and [SeriesQueries.lean](SeriesQueries.lean).

A numerical name supplies rational intervals. Every available interval encloses its target. The intervals are eventually available and both endpoints converge. [ServicePresentation.lean](ServicePresentation.lean) gives mathematical representatives for arbitrary real inputs. Effective calculation requires access to the observations. No decision procedure for the finiteness of the waiting mean is assumed.

## Notation and indexing

| Preprint | Lean |
| --- | --- |
| Number of servers k | `K` in the public statements. The internal argument `K-1` indexes a system with `(K-1)+1` servers. |
| Arrival rate λ, service law G, load a | `A.rate`, `A.G`, `A.offered` for `A = Data.ofStable hp hn hs` |
| Normalized service Y and d(x) | `A.input` uses service time multiplied by the rate. `A.input.tail x` is the expectation of the excess over x. |
| History length n ≥ 1 | Lean stage `j = n-1`. The gap mesh is `1/n²`, the service mesh is half of this and the service cutoff is `n²`. |
| Lₙ(λt), strict tail at physical time t | `A.tailApprox K j t` and `A.strictTail K t`. The first includes the conversion to normalized units. |
| Error in (27) | `TailOnly.error A.input.tail (K-1) q h j`. `TailOnly.average` uses d(0) through d(n−1). |
| Sₙ/λ and Pₙ/λ | `A.meanStage K j` and `running (A.meanStage K) n`. The positive factor `1/λ` commutes with the running maximum. `increase (A.meanStage K) j` is the difference of consecutive maxima in physical time. |
| I in (1) | `A.input.testIntegral K`. This uses `tailPower` at noninteger load, `criticalPower` at positive integer load and zero at load zero. |
| Pair (n,p) in §8.3 | `Nat.unpair i = (n-1,p)`. The increment at index `i` is `tailCoefficient K g r time i` or `meanCoefficient K g r i`. Here `r` is the name of the rate. |

## Checking the arguments

The following entries identify results to inspect in [VerifyWaitingTime.lean](VerifyWaitingTime.lean) and the corresponding proof files.

| Sections | Results and files |
| --- | --- |
| 2 | `stationary_arrival_resolution` in [ArrivalProcess](ArrivalProcess.lean) gives Poisson counts, independent services, ordered starts and the first available server. [ArbitraryEvaluation](ArbitraryEvaluation.lean) proves `Arbitrary.same_laws`. [ArbitraryTrace](ArbitraryTrace.lean) proves `Arbitrary.same_traces` with independence of the input stream from the initial vector. |
| 2.1, 3 | `Model.tv_explicit`, `Model.grid_general`, `Data.meanStage_eq` and `Model.diagonal_limit`. See [HistoryRate](HistoryRate.lean), [ScheduledGrid](ScheduledGrid.lean), [Evaluation](Evaluation.lean), [DiscreteMean](DiscreteMean.lean) and [TailOnly](TailOnly.lean). The error bound used for Theorem 1 is (27). Section 3 also gives a bound in terms of M. |
| 4–7 | `Data.mean_criterion` in [MeanCriterion](MeanCriterion.lean). For sufficiency see [RankUpper](RankUpper.lean) and [ShiftLimit](ShiftLimit.lean). For necessity see [RankLower](RankLower.lean), [TransferBalance](TransferBalance.lean) and [CriticalNecessary](CriticalNecessary.lean). The formal lower bound uses the common denominator k+a in place of i+a, as allowed in §9.1. |
| 8 | [CDFLimitStages](CDFLimitStages.lean) proves that clipping leaves the grid unchanged. `RationalGrid.Queries.record_spec` recovers the coefficients through a chosen index from a finite record. See [UniformTail](UniformTail.lean) and [WaitRepresentation](WaitRepresentation.lean) for the finite table. |
| 9 | `RationalGrid.finite_name_reductions` and `RationalGrid.extended_name_reductions` in [Recovery](Recovery.lean) and [ExtendedMean](ExtendedMean.lean) transfer enclosures between the mean and I. The latter uses J(∞) = 1. Both require the rate, d, k and the load class. |
| 10.1–10.3 | [Information](Information.lean), [CDFLimit](CDFLimit.lean), [PrefixDecision](PrefixDecision.lean) and [Robustness](Robustness.lean) treat finite observations, the bounded support criterion and uniform perturbations. |
| 11–13 | `RationalGrid.First.series` in [FirstBounds](FirstBounds.lean), `DemoBound.fifteen_places` in [DecimalCheck](DecimalCheck.lean) and `Heavy.three_rates` in [HeavyMean](HeavyMean.lean). |

The Lean proof uses stationary balance in §7. The alternative necessity argument with a two-sided Poisson past, the halting construction in §10.4 and the finite Poisson recursion in §12 are supplementary written arguments. [verify_poisson.py](paper/verify_poisson.py) checks the finite recursion with rational arithmetic. The Lean proof of the decimal bounds uses the scalar root in §12.1.
