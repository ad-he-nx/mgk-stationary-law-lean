module

public import WaitingTime

/-! Inspect the stationary waiting-time theorem, its fields and the logical dependencies
of the main public results. Run with lake env lean VerifyWaitingTime.lean. -/

open MGkQueue
#check stationary_wait_and_mean
#check rational_series_and_uniform_table
#print axioms stationary_wait_and_mean
#print axioms rational_series_and_uniform_table
#check stationary_customer_series
#check waiting_time_series
#check tailCoefficient
#check meanCoefficient
#check RationalGrid.Queries.record_spec
#check RationalGrid.First.series
#check stationary_waiting_time
#print StationaryWaitingTime
#print DistributionSeries
#print CertifiedAlgorithms
#print UniformEvaluation
#print MeanReductions
#check stationary_wait_representation
#print Arbitrary.Queue.Stationary
#print Arbitrary.Step
#print Arbitrary.Queue.FreshStream
#print Arbitrary.Answers
#print RationalGrid.ServiceInput.Describes
#print RationalGrid.Envelope.Covers
#check certified_customer_wait
#print CustomerAnswers
#print RationalGrid.Solves
#print RationalGrid.MeanAnswer
#check stationary_arrival_resolution
#print ArrivalResolution
#print Resolution
#print Evaluation
#check RationalGrid.finite_name_reductions
#check Information.uniform_alternatives
#check DemoBound.fifteen_places

-- Waiting-time formulas and the arrival process
#print axioms stationary_customer_series
#print axioms waiting_time_series
#print axioms coefficients_nonnegative
#print axioms RationalGrid.observation_series
#print axioms RationalGrid.Queries.coefficients_eq
#print axioms RationalGrid.Queries.through_valid
#print axioms RationalGrid.Queries.record_spec
#print axioms RationalGrid.First.bound_spec
#print axioms RationalGrid.First.meanBound_spec
#print axioms RationalGrid.First.first_terms
#print axioms RationalGrid.First.series
#print axioms stationary_waiting_time
#print axioms stationary_wait_representation
#print axioms certified_algorithms
#print axioms distribution_series
#print axioms Arbitrary.universality
#print axioms Arbitrary.Labelled.fixed_labels
#print axioms Arbitrary.paths_agree
#print axioms Arbitrary.same_laws
#print axioms Arbitrary.same_traces
#print axioms Arbitrary.Queue.Stationary.strictly_stationary
#print axioms Arbitrary.Queue.Stationary.future_law
#print axioms Arbitrary.Queue.Stationary.fresh_stream_iff
#print axioms certified_customer_wait
#print axioms customer_answers
#print axioms RationalGrid.Cap.solves
#print axioms stationary_arrival_resolution
#print axioms full_resolution
#print axioms fcfs_evaluation
#print axioms Data.firstMoment
#print axioms Arrivals.poisson_count
#print axioms Arrivals.poisson_increments
#print axioms Arrivals.kernel_given_past
#print axioms Arrivals.nonexplosion
#print axioms Arrivals.inputs_joint
#print axioms Arrivals.strictly_stationary
#print axioms Arrivals.first_free
#print axioms Arrivals.stored_job
#print axioms Arrivals.starts_ordered
#print axioms Arrivals.empty_limit

-- The history estimate and the two representations
#print axioms Model.tv_explicit
#print axioms Model.grid_general
#print axioms Model.diagonal_limit
#print axioms Input.historyError_limit
#print axioms Grid.lower_spec
#print axioms Data.meanStage_eq
#print axioms TailOnly.stage_from_samples
#print axioms evaluation_from_rounded_samples
#print axioms Evaluation.diverges_iff

-- Finiteness and two-sided bounds
#print axioms Data.mean_criterion
#print axioms Data.zero_offered
#print axioms Model.critical_shift
#print axioms Model.meanWait_iff_tailPower
#print axioms Model.meanWait_iff_criticalPower
#print axioms Data.meanUpper_limit
#print axioms Data.certified_stopping
#print axioms Data.certifiedWidth_infinite
#print axioms Data.test_stopping

-- Rational evaluation and recovery
#print axioms RationalGrid.probability_spec
#print axioms RationalGrid.fromPhysical_spec
#print axioms RationalGrid.meanAnswer
#print axioms RationalGrid.numerical
#print axioms RationalGrid.Frontier.mergedTail_eq
#print axioms RationalGrid.Frontier.build_bound
#print axioms RationalGrid.probabilityName_certified
#print axioms RationalGrid.Mean.finite_mean
#print axioms RationalGrid.recoverIntegral_spec
#print axioms RationalGrid.finite_name_reductions
#print axioms RationalGrid.boundedServiceMean_certified
#print axioms RationalGrid.meanFromSecond_certified
#print axioms RationalGrid.controlledMean_spec
#print axioms Atomic.mean?_spec
#print axioms Atomic.probability?_spec
#print axioms Atomic.mean?_ok
#print axioms Atomic.probability?_ok

-- Concrete distributions and limits on information
#print axioms Heavy.pareto_mean
#print axioms Heavy.three_rates
#print axioms Heavy.critical_diverges
#print axioms Heavy.critical_finite
#print axioms Information.no_finite_upper
#print axioms Information.decides_iff_bounded
#print axioms Information.finite_precision
#print axioms Information.uniform_alternatives
#print axioms DemoBound.md2
#print axioms DemoBound.md2_stationary_wait
#print axioms DemoBound.deterministic_certified
#print axioms DemoBound.fifteen_places

-- Rational service data, uniform finite records and both directions at infinity
#print axioms RationalGrid.ServiceInput.exists_for
#print axioms RationalGrid.fromCDF_spec
#print axioms RationalGrid.CDFOnly.delay_series
#print axioms RationalGrid.CDFOnly.capped_series
#print axioms RationalGrid.CDFOnly.mean_series
#print axioms Data.strictTail_rate
#print axioms RationalGrid.uniform_tail
#print axioms RationalGrid.Envelope.Covers.atRational_spec
#print axioms RationalGrid.Envelope.Covers.atName_spec
#print axioms Atomic.envelope?_spec
#print axioms RationalGrid.Extended.scale_strictMono
#print axioms RationalGrid.extended_name_reductions
#print axioms RationalGrid.Extended.enclose_mean
#print axioms RationalGrid.TestSeries.lower_spec

-- What can be certified from CDF observations
#print axioms Information.no_cdf_certificate
#print axioms Information.cdf_controls_iff_bounded
#print axioms Information.exact_cdf_upper
#print axioms Information.interval_cdf_upper
#print axioms Information.exact_cdf_cap_upper
#print axioms Information.interval_cdf_cap_upper
#print axioms Information.exact_cdf_mean_upper
#print axioms Information.interval_cdf_mean_upper
