# Appendix F

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

12 named statements · 90 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Proposition F.1](#proposition-f1) · [Proposition F.2](#proposition-f2) · [Corollary F.3](#corollary-f3) · [Proposition F.4](#proposition-f4) · [Lemma F.5](#lemma-f5) · [Proposition F.6](#proposition-f6) · [Corollary F.7](#corollary-f7) · [Lemma F.8](#lemma-f8) · [Lemma F.9](#lemma-f9) · [Proposition F.10](#proposition-f10) · [Theorem F.11](#theorem-f11) · [Lemma F.12](#lemma-f12)

## Setup.F

Context · PDF 105–106 · TeX 6034–6056

Unrestricted common scores use sensitivity one. Their closure and all strict-ranking payoffs are evaluated with fixed incidence means, with menu-wise maxima as upper bound.

- [`CQL.commonScoreClosure`](../../CQL/Welfare/Benchmark.lean#L61)
- [`CQL.logitProfile`](../../CQL/Core/Assessment.lean#L36)
- [`CQL.welfare`](../../CQL/Welfare/Benchmark.lean#L25)
- [`CQL.menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L60)
- [`CQL.rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L78)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.welfare_le_menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L87)

## Proposition F.1

**The informed coarse benchmark** · `F.1`

PDF 106 · TeX 6058–6087 · Proof 6088–6138

One common ranking mixture represents each closure policy. Ranking attainment, generic unique purity and the efficiency equivalence follow on the fixed support.

- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)
- [`CQL.exists_rankingMixture_of_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L53)
- [`CQL.RankingMixture.welfare_eq`](../../CQL/Welfare/RankingOracle.lean#L85)
- [`CQL.RankingMixture.welfare_le_coarse`](../../CQL/Welfare/RankingOracle.lean#L110)
- [`CQL.generically_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L189)
- [`CQL.exists_open_dense_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L167)
- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)

### F.1.ranking-maximum

Obligation · PDF 106 · TeX 6060–6069 · Proof 6088–6138

A maximizing strict ranking attains the closure maximum with the original implementation fixed.

- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)

### F.1.mixture

Obligation · PDF 106 · TeX 6070–6071 · Proof 6088–6138

The mixture weights are shared across all supported menus. Welfare is their linear average, so further randomization cannot exceed the ranking maximum.

- [`CQL.exists_rankingMixture_of_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L53)
- [`CQL.RankingMixture.welfare_eq`](../../CQL/Welfare/RankingOracle.lean#L85)
- [`CQL.RankingMixture.welfare_le_coarse`](../../CQL/Welfare/RankingOracle.lean#L110)

### F.1.generic-uniqueness

Obligation · PDF 106 · TeX 6072–6073 · Proof 6088–6138

An open dense set of full relative measure in joint reduced parameters gives a unique pure optimal induced policy.

- [`CQL.generically_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L189)
- [`CQL.exists_open_dense_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L167)

### F.1.efficiency

Obligation · PDF 106 · TeX 6075–6086 · Proof 6088–6138

Under unique menu winners the coarse maximum equals menu-wise welfare iff the winner-over-loser graph has no directed cycle.

- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)

## Extra.F.rank

Argument step · PDF 106–107 · TeX 6088–6138

Independent exponential clocks induce one menu-independent order with all logit marginals and almost surely no ties. Closure mixtures and ranking attainment hold. Generic uniqueness and purity concern the induced policy on fixed support. The graph equivalence assumes unique payoff winners.

- [`CQL.RankingClocks.probability`](../../CQL/RankingClocks/Race.lean#L19)
- [`CQL.RankingClocks.marginal`](../../CQL/RankingClocks/Race.lean#L26)
- [`CQL.RankingClocks.independent`](../../CQL/RankingClocks/Race.lean#L33)
- [`CQL.RankingClocks.win_integral`](../../CQL/RankingClocks/Resample.lean#L75)
- [`CQL.RankingClocks.win_density`](../../CQL/RankingClocks/Survival.lean#L32)
- [`CQL.RankingClocks.race_integral`](../../CQL/RankingClocks/Survival.lean#L46)
- [`CQL.RankingClocks.logit_wins`](../../CQL/RankingClocks/Race.lean#L39)
- [`CQL.RankingClocks.no_ties`](../../CQL/RankingClocks/Race.lean#L58)
- [`CQL.RankingClocks.strict`](../../CQL/RankingClocks/Ordering.lean#L53)
- [`CQL.RankingClocks.measurable_event`](../../CQL/RankingClocks/Ordering.lean#L62)
- [`CQL.RankingClocks.order_winner`](../../CQL/RankingClocks/Ordering.lean#L73)
- [`CQL.RankingClocks.event`](../../CQL/RankingClocks/Lottery.lean#L16)
- [`CQL.RankingClocks.total`](../../CQL/RankingClocks/Lottery.lean#L33)
- [`CQL.RankingClocks.clock_mixture`](../../CQL/RankingClocks/Lottery.lean#L37)
- [`CQL.RankingClocks.draw_before_menu`](../../CQL/RankingClocks/Lottery.lean#L62)
- [`CQL.RankingClocks.checked_coefficient`](../../CQL/RankingClocks/Hyperplanes.lean#L21)
- [`CQL.RankingClocks.fixed_mass`](../../CQL/RankingClocks/Hyperplanes.lean#L38)
- [`CQL.exists_rankingMixture_of_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L53)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.RankingMixture.welfare_eq`](../../CQL/Welfare/RankingOracle.lean#L85)
- [`CQL.RankingMixture.welfare_le_coarse`](../../CQL/Welfare/RankingOracle.lean#L110)
- [`CQL.RankingMixture.welfare_eq_coarse_iff`](../../CQL/Welfare/OracleEquality.lean#L36)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)
- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.isClosed_selectorTie`](../../CQL/Welfare/GenericRanking.lean#L46)
- [`CQL.parameterNull_selectorTie`](../../CQL/Welfare/GenericRanking.lean#L85)
- [`CQL.exists_open_dense_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L167)
- [`CQL.generically_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L189)
- [`CQL.welfare_le_menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L87)
- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)

## Extra.F.welfare

Support · PDF 107 · TeX 6140–6164

For every fixed supported implementation, physical informed welfare dominates menu welfare, which dominates the common-score optimum. The two nonnegative losses add to the full shortfall for every closure profile, including with consistently reduced menu-dependent means.

- [`CQL.RankingClocks.physical_bound`](../../CQL/RankingClocks/Physical.lean#L27)
- [`CQL.RankingClocks.class_bound`](../../CQL/RankingClocks/Physical.lean#L36)
- [`CQL.RankingClocks.informed_bound`](../../CQL/RankingClocks/Physical.lean#L49)
- [`CQL.RankingClocks.fixed_means`](../../CQL/RankingClocks/Physical.lean#L60)
- [`CQL.RankingClocks.ranking_bound`](../../CQL/RankingClocks/Application.lean#L15)
- [`CQL.RankingClocks.full_decomposition`](../../CQL/RankingClocks/Application.lean#L31)
- [`CQL.RankingClocks.menu_decomposition`](../../CQL/RankingClocks/Application.lean#L41)
- [`CQL.ObjectiveModel.sum_supported_fibers`](../../CQL/Core/ObjectiveReduction.lean#L133)
- [`CQL.welfare_le_menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L87)

## Extra.F.statistic

Support · PDF 107 · TeX 6170–6176

The three displays use historical x, the logit profile at v, and N observed rewards. The finite correction for N &gt; 0 retains both χH and the weighted initial scores.

- [`CQL.welfareStatistic`](../../CQL/Welfare/Statistic.lean#L22)
- [`CQL.expectedWelfare`](../../CQL/Welfare/Statistic.lean#L26)
- [`CQL.expectedWelfare_eq_sum_propensity_mul_assessment`](../../CQL/Welfare/StatisticFlow.lean#L30)
- [`CQL.realizedWelfare`](../../CQL/Welfare/Statistic.lean#L31)
- [`CQL.realizedWelfare_prior_correction`](../../CQL/Welfare/Accounting.lean#L50)
- [`CQL.Probability.ObjectiveSampling.welfareAccounting`](../../CQL/Welfare/Accounting.lean#L107)

## Proposition F.2

**Realized welfare and the length of a cycle** · `F.2`

PDF 107–108 · TeX 6178–6197 · Proof 6199–6260

A common physical event gives H(L) as the exact closed cluster interval, the singleton criterion, its maximum and equality case, and both loss bounds for every positive period, realizing orbit and cluster value.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.Probability.ObjectiveSampling.welfareAccounting_and_accumulation`](../../CQL/Welfare/Accumulation.lean#L161)

### F.2.cluster-interval

Obligation · PDF 107 · TeX 6180–6184 · Proof 6199–6260

Every realized subsequential limit lies in H(L) and every joint limit maps to one. The closed interval endpoints are the attained liminf and limsup of the same observations.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)
- [`CQL.WelfareAccumulation.projection`](../../CQL/Welfare/Accumulation.lean#L87)
- [`CQL.WelfareAccumulation.interval`](../../CQL/Welfare/Accumulation.lean#L88)
- [`CQL.WelfareAccumulation.minimum`](../../CQL/Welfare/Accumulation.lean#L89)
- [`CQL.WelfareAccumulation.maximum`](../../CQL/Welfare/Accumulation.lean#L90)

### F.2.item1

Printed part · PDF 107 · TeX 6183–6185 · Proof 6199–6260

On one event the exact image interval reduces to a singleton iff current expected payoff is constant on the realized joint limit set.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.singleton`](../../CQL/Welfare/WithoutConvergence.lean#L36)

### F.2.constancy

Obligation · PDF 107 · TeX 6184–6185 · Proof 6199–6260

For each c, H(L) = {c} iff W = c on L. Two-sided derivatives at both invariant extrema transfer the same constant in either direction.

- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.singleton`](../../CQL/Welfare/WithoutConvergence.lean#L36)
- [`CQL.welfareStatistic_image_eq_singleton_iff`](../../CQL/Welfare/StatisticFlow.lean#L133)
- [`CQL.welfareStatistic_const_iff`](../../CQL/Welfare/StatisticFlow.lean#L116)

### F.2.item2

Printed part · PDF 108 · TeX 6186–6187 · Proof 6199–6260

The maximum is attained on L and at most the common-score benchmark, with equality equivalent to all strict rankings tying.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.WelfareAccumulation.maximum`](../../CQL/Welfare/Accumulation.lean#L90)
- [`CQL.welfareStatistic_max_oracle`](../../CQL/Welfare/OracleEquality.lean#L107)

### F.2.oracle-equality

Obligation · PDF 108 · TeX 6186–6187 · Proof 6199–6260

All rankings tie iff max H(L) equals the oracle. In the tie case W and H both equal the benchmark throughout L, including at β = 0.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.welfareStatistic_max_oracle`](../../CQL/Welfare/OracleEquality.lean#L107)
- [`CQL.welfareStatistic_eq_coarse_of_rankings_eq`](../../CQL/Welfare/OracleEquality.lean#L131)
- [`CQL.expectedWelfare_eq_coarse_iff`](../../CQL/Welfare/OracleEquality.lean#L83)

### F.2.oracle-bound

Obligation · PDF 108 · TeX 6186 · Proof 6199–6260

At an attained H maximum, W realizes that same value. Its ranking mixture bounds it by the coarse oracle even on a nonperiodic limit set.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.welfareStatistic_max_mem_expectedWelfare`](../../CQL/Welfare/StatisticFlow.lean#L106)
- [`CQL.expectedWelfare_le_coarse`](../../CQL/Welfare/OracleEquality.lean#L73)

### F.2.item3

Printed part · PDF 108 · TeX 6188–6195 · Proof 6199–6260

Every positive learning-time period and joint solution with range L can be chosen after the path. Both inequalities hold for every scalar cluster value using the orbit mean of W.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.WelfareAccumulation.periodic_bounds`](../../CQL/Welfare/PeriodicOrbit.lean#L83)
- [`CQL.WelfareAccumulation.periodic_bounds_of_return`](../../CQL/Welfare/PeriodicOrbit.lean#L97)
- [`CQL.orbitMeanWelfare`](../../CQL/Welfare/PeriodicOrbit.lean#L61)

### F.2.periodic-lower

Obligation · PDF 108 · TeX 6188–6195 · Proof 6199–6260

For every realized phase loss the lower coefficient is T/(exp T − 1) times the oracle deficit relative to the ordinary one-turn mean. This includes a zero mean deficit.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.WelfareAccumulation.periodic_bounds`](../../CQL/Welfare/PeriodicOrbit.lean#L83)
- [`CQL.periodic_loss_bounds`](../../CQL/Welfare/PeriodicLoss.lean#L62)

### F.2.periodic-upper

Obligation · PDF 108 · TeX 6188–6195 · Proof 6199–6260

The upper coefficient is T/(1 − exp(−T)) on the same event for all covered learning-time orbits and all cluster values. No least-period assumption is imposed.

- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.WelfareAccumulation.periodic_bounds`](../../CQL/Welfare/PeriodicOrbit.lean#L83)
- [`CQL.periodic_loss_bounds`](../../CQL/Welfare/PeriodicLoss.lean#L62)

## Extra.F.accounting

Support · PDF 108 · TeX 6200–6208

For any active prefix including N = 0, (N + χ)H equals the retained initial weighted sum plus all N realized rewards. Almost surely all prefixes qualify. For N &gt; 0, N times the residual equals χH minus the initial weighted sum.

- [`CQL.welfareStatistic_accounting`](../../CQL/Welfare/Accounting.lean#L36)
- [`CQL.Probability.sum_recordedTotal`](../../CQL/Welfare/Accounting.lean#L76)
- [`CQL.Probability.retained_welfareStatistic_accounting`](../../CQL/Welfare/Accounting.lean#L91)
- [`CQL.Probability.ObjectiveSampling.welfareAccounting`](../../CQL/Welfare/Accounting.lean#L107)
- [`CQL.realizedWelfare_prior_correction`](../../CQL/Welfare/Accounting.lean#L50)

## Extra.F.interval

Support · PDF 108 · TeX 6209–6214

Compact containment removes the prior term and gives joint subsubsequences for scalar limits. Continuity supplies the converse, connectedness fills the interval and scalar bounds identify the attained endpoints.

- [`CQL.Probability.ObjectiveSampling.compact_joint_path`](../../CQL/Probability/HarmonicInterpolation.lean#L82)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.tendsto_realizedWelfare_sub`](../../CQL/Welfare/Accounting.lean#L57)
- [`CQL.subsequentialLimits_eq_image_of_tendsto_sub`](../../CQL/Welfare/Accumulation.lean#L43)
- [`CQL.WelfareAccumulation.of_compact_path`](../../CQL/Welfare/Accumulation.lean#L98)
- [`CQL.Probability.ObjectiveSampling.welfareAccounting_and_accumulation`](../../CQL/Welfare/Accumulation.lean#L161)

## Extra.F.derivative

Support · PDF 108 · TeX 6216–6225

Along the joint field each product xₛvₛ has derivative Λₛgₛ − xₛvₛ. Summation gives H′ = W − H with within-set and full-time formulations.

- [`CQL.IsJointTrajectoryOn.hasDerivWithinAt_frequency_mul_value`](../../CQL/Welfare/StatisticFlow.lean#L47)
- [`CQL.IsJointTrajectoryOn.hasDerivWithinAt_welfareStatistic`](../../CQL/Welfare/StatisticFlow.lean#L59)
- [`CQL.IsJointTrajectoryOn.hasDerivAt_welfareStatistic`](../../CQL/Welfare/StatisticFlow.lean#L67)
- [`CQL.expectedWelfare_eq_sum_propensity_mul_assessment`](../../CQL/Welfare/StatisticFlow.lean#L30)

## Extra.F.history

Support · PDF 108 · TeX 6226–6235

Each point of L admits a complete trajectory in L. On every such trajectory H(t) equals the integral of exp(−u) W(t−u) over u ≥ 0, with absolute integrability at all times. The endpoint u = 0 is null.

- [`CQL.exists_complete_joint_trajectory`](../../CQL/Dynamics/CompleteJointTrajectory.lean#L28)
- [`CQL.relaxation_history`](../../CQL/Welfare/History.lean#L27)
- [`CQL.IsJointTrajectoryOn.welfare_history`](../../CQL/Welfare/History.lean#L70)
- [`CQL.exists_complete_welfare_history`](../../CQL/Welfare/History.lean#L83)
- [`CQL.Probability.ObjectiveSampling.realized_welfare_history`](../../CQL/Welfare/RealizedLimits.lean#L74)

## Extra.F.strict

Support · PDF 108 · TeX 6237–6246

Every strict ranking receives positive weight even at β = 0. Unequal payoffs force both attained maxima strictly below the benchmark. A tie yields equality everywhere on L.

- [`CQL.expectedWelfare_plackettLuce`](../../CQL/Welfare/OracleEquality.lean#L65)
- [`CQL.plackettLuceWeight_pos`](../../CQL/Welfare/PlackettLuce.lean#L266)
- [`CQL.plackettLuce_marginal`](../../CQL/Welfare/PlackettLuce.lean#L275)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.expectedWelfare_eq_coarse_iff`](../../CQL/Welfare/OracleEquality.lean#L83)
- [`CQL.welfareStatistic_strict_oracle`](../../CQL/Welfare/OracleEquality.lean#L117)
- [`CQL.welfareStatistic_eq_coarse_of_rankings_eq`](../../CQL/Welfare/OracleEquality.lean#L131)

## Extra.F.period

Support · PDF 108 · TeX 6248–6259

Integrating over the preceding turn gives the exact normalized exponential deficit. Period translation gives the unweighted integral and both coefficients. One return with full turn coverage also suffices.

- [`CQL.IsJointTrajectoryOn.periodic_deficit`](../../CQL/Welfare/PeriodicOrbit.lean#L71)
- [`CQL.periodic_deficit_integral`](../../CQL/Welfare/PeriodicLoss.lean#L49)
- [`CQL.periodic_loss_eq`](../../CQL/Welfare/PeriodicLoss.lean#L28)
- [`CQL.periodic_loss_bounds`](../../CQL/Welfare/PeriodicLoss.lean#L62)
- [`CQL.exists_complete_joint_period`](../../CQL/Welfare/PeriodicOrbit.lean#L40)
- [`CQL.WelfareAccumulation.periodic_bounds_of_return`](../../CQL/Welfare/PeriodicOrbit.lean#L97)
- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)

## Extra.F.clock

Support · PDF 108 · TeX 6262–6263

For every fixed T &gt; 0 the difference from the floor of N exp(−T) tends to T with increments 1/(χ + j + 1) and the actual retained prior mass.

- [`CQL.learningClock_sub_log_bounds`](../../CQL/Welfare/Clock.lean#L35)
- [`CQL.tendsto_learningClock_sub_floor`](../../CQL/Welfare/Clock.lean#L91)
- [`CQL.Probability.retainedMesh_recent_share`](../../CQL/Welfare/RealizedLimits.lean#L28)

## Extra.F.share

Support · PDF 108 · TeX 6264–6266

Counting dates k &lt; N by the true clock difference, with either strict or inclusive cutoff T, gives limiting share 1 − exp(−T). Periods and orbits in the welfare bounds can depend on the path.

- [`CQL.tendsto_learningClock_share_le`](../../CQL/Welfare/Clock.lean#L158)
- [`CQL.tendsto_learningClock_share_lt`](../../CQL/Welfare/Clock.lean#L165)
- [`CQL.Probability.retainedMesh_recent_share`](../../CQL/Welfare/RealizedLimits.lean#L28)
- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)

## Extra.F.benchmarks

Support · PDF 108–109 · TeX 6271–6278

Fixed rankings implement A,C,C and B,C,C respectively. On one open neighborhood their payoffs are au+bz+ct and av+bz+ct with positive difference ad. At θ₊ these are 19/75 and 7/12.

- [`CQL.Cycling.Robust.strict_policy`](../../CQL/Welfare/RobustBenchmarks.lean#L41)
- [`CQL.Cycling.Robust.Θ.welfare_policy`](../../CQL/Welfare/RobustBenchmarks.lean#L58)
- [`CQL.Cycling.Robust.Θ.coarse_eq`](../../CQL/Welfare/RobustBenchmarks.lean#L83)
- [`CQL.Cycling.Robust.Θ.gap`](../../CQL/Welfare/RobustBenchmarks.lean#L92)
- [`CQL.Cycling.Robust.Θ.isOpen_good`](../../CQL/Welfare/RobustBenchmarks.lean#L109)
- [`CQL.Cycling.Robust.Θ.good_plus`](../../CQL/Welfare/RobustBenchmarks.lean#L119)
- [`CQL.Cycling.Robust.Θ.plus_values`](../../CQL/Welfare/RobustBenchmarks.lean#L130)

## Corollary F.3

**Welfare along the cycle** · `F.3`

PDF 109 · TeX 6280–6294 · Proof 6296–6353

One neighborhood of θ₊ and common finite positive threshold give the full strict order of the realized liminf, unique SVE welfare, realized limsup, avoid-B welfare and coarse oracle for each fixed specification and prior, almost surely.

- [`CQL.Cycling.Robust.uniform_welfare_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L74)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)
- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.EquilibriumNonconvergence.exclusion`](../../CQL/Welfare/CompactCrossNonconvergence.lean#L68)
- [`CQL.Cycling.Robust.welfare_order_of_exclusion`](../../CQL/Welfare/CompactCrossPhysical.lean#L113)
- [`CQL.Cycling.Robust.chain_limit_order`](../../CQL/Welfare/CompactCross.lean#L79)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)

### F.3.uniform-range

Obligation · PDF 109 · TeX 6282–6285 · Proof 6296–6353

The relative open neighborhood and one finite inclusive threshold precede the tree, sensitivity, physical realization, law, sampling space and prior. All comparisons hold together almost surely for each such fixed choice.

- [`CQL.Cycling.Robust.uniform_welfare_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L74)
- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.uniform_equilibrium_nonconvergence`](../../CQL/Probability/EscapeNonconvergence.lean#L58)
- [`CQL.Cycling.Robust.uniform_order_of_nonconvergence`](../../CQL/Welfare/CompactCrossNonconvergence.lean#L79)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)

### F.3.below-equilibrium

Obligation · PDF 109 · TeX 6287–6288 · Proof 6296–6353

In that range the realized arithmetic liminf is strictly below expected logit welfare at the unique SVE almost surely, by the lower contact on the equilibrium-free compact joint limit set.

- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.chain_straddle`](../../CQL/Welfare/CompactCross.lean#L46)
- [`CQL.Cycling.Robust.chain_limit_order`](../../CQL/Welfare/CompactCross.lean#L79)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)

### F.3.above-equilibrium

Obligation · PDF 109 · TeX 6288–6289 · Proof 6296–6353

On the same full-measure event the realized arithmetic limsup is strictly above expected logit welfare at the unique SVE by the upper contact on that set.

- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.chain_straddle`](../../CQL/Welfare/CompactCross.lean#L46)
- [`CQL.Cycling.Robust.chain_limit_order`](../../CQL/Welfare/CompactCross.lean#L79)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)

### F.3.avoid-b

Obligation · PDF 109 · TeX 6289–6290 · Proof 6296–6353

Uniformly on one relative neighborhood, for each finite β ≥ 0 and all admissible physical processes and priors, the realized limsup is almost surely strictly below the tree-specific avoiding payoff au+bz+ct.

- [`CQL.Cycling.Robust.uniform_ceiling`](../../CQL/Welfare/RobustPhysical.lean#L96)
- [`CQL.Cycling.Robust.ceiling_of_good`](../../CQL/Welfare/RobustPhysical.lean#L91)
- [`CQL.Cycling.Robust.limit_ceiling`](../../CQL/Welfare/RobustPhysical.lean#L44)
- [`CQL.Cycling.Robust.Θ.welfare_avoid`](../../CQL/Welfare/RobustBenchmarks.lean#L66)

### F.3.oracle

Obligation · PDF 109 · TeX 6290–6291 · Proof 6296–6353

On one relative neighborhood the payoff from avoiding B is strictly below the actual common-score optimum av+bz+ct. The claim holds under arbitrary relabelings of the retained classes.

- [`CQL.Cycling.Robust.Θ.avoid_lt_coarse`](../../CQL/Welfare/RobustBenchmarks.lean#L97)
- [`CQL.Cycling.Robust.Θ.coarse_eq`](../../CQL/Welfare/RobustBenchmarks.lean#L83)
- [`CQL.Cycling.Robust.Θ.welfare_avoid`](../../CQL/Welfare/RobustBenchmarks.lean#L66)
- [`CQL.TableRelabel.coarse_eq`](../../CQL/Welfare/RelabeledOrbits.lean#L65)
- [`CQL.Cycling.Robust.uniform_ceiling`](../../CQL/Welfare/RobustPhysical.lean#L96)

## Extra.F.affine

Support · PDF 109 · TeX 6297–6307

Equation (F.5) holds on the affine plane and on every compact set of complete joint orbits. It uses q = x\_A/a and r = (x\_C−c)/b. Current responses instead evaluate instantaneous expected welfare.

- [`CQL.Cycling.Robust.Θ.H_weighted`](../../CQL/Welfare/RobustCeiling.lean#L38)
- [`CQL.Cycling.Robust.Θ.H_affine`](../../CQL/Welfare/RobustCeiling.lean#L32)
- [`CQL.Cycling.Robust.Θ.weighted_project`](../../CQL/Examples/RobustPlane.lean#L163)
- [`CQL.Cycling.Robust.Θ.welfare_eq`](../../CQL/Welfare/RobustCeiling.lean#L43)
- [`CQL.Cycling.Robust.Θ.expected_eq`](../../CQL/Welfare/RobustCeiling.lean#L48)

## Extra.F.enclosure

Support · PDF 109 · TeX 6309–6318

For a supplied nonconstant joint periodic orbit, the projected simple closed curve encloses the unique equilibrium in a bounded complementary component contained in the open square. The affine statistic takes both strict sides under the local payoff ordering. No orbit selection is asserted.

- [`CQL.periodic_solution_regular`](../../CQL/Math/PlanarPeriod.lean#L25)
- [`CQL.periodic_planar_homotopy_zero`](../../CQL/Math/PlanarLift.lean#L101)
- [`CQL.Cycling.Robust.bounded_interior`](../../CQL/Welfare/RobustEnclosure.lean#L116)
- [`CQL.Cycling.Robust.projected_enclosure`](../../CQL/Welfare/RobustEnclosure.lean#L141)
- [`CQL.periodic_planar_affine_straddle`](../../CQL/Math/PlanarSeparation.lean#L104)
- [`CQL.Cycling.Robust.Θ.periodic_straddle`](../../CQL/Welfare/RobustOrbit.lean#L60)
- [`CQL.Cycling.Robust.limit_order`](../../CQL/Welfare/RobustPhysical.lean#L56)

## Extra.F.robust

Support · PDF 109 · TeX 6320–6352

Strict margins persist jointly on an open neighborhood. The complete-trajectory maximum argument gives the physical ceiling at every finite sensitivity independently of any periodicity claim. The central comparisons are exact.

- [`CQL.Cycling.Robust.Θ.isOpen_good`](../../CQL/Welfare/RobustBenchmarks.lean#L109)
- [`CQL.Cycling.Robust.Θ.good_plus`](../../CQL/Welfare/RobustBenchmarks.lean#L119)
- [`CQL.Cycling.Robust.Θ.plus_checks`](../../CQL/Welfare/RobustBenchmarks.lean#L123)
- [`CQL.Cycling.Robust.Θ.B_lower`](../../CQL/Welfare/RobustCeiling.lean#L59)
- [`CQL.Cycling.Robust.Θ.C_lt_B`](../../CQL/Welfare/RobustCeiling.lean#L69)
- [`CQL.Cycling.Robust.Θ.current_B_majority`](../../CQL/Welfare/RobustCeiling.lean#L77)
- [`CQL.Cycling.Robust.Θ.drift_ceiling`](../../CQL/Welfare/RobustCeiling.lean#L87)
- [`CQL.Cycling.Robust.Θ.max_lt_avoid`](../../CQL/Welfare/RobustCeiling.lean#L106)
- [`CQL.Cycling.Robust.uniform_ceiling`](../../CQL/Welfare/RobustPhysical.lean#L96)
- [`CQL.Cycling.Robust.plus_gap`](../../CQL/Welfare/RobustComparison.lean#L84)

## Setup.F.feasible

Context · PDF 109–110 · TeX 6355–6372

Unique payoff winners direct edges to every other available class. The graph and closed own-payoff box enter the exact reachability criterion.

- [`CQL.UniqueBest`](../../CQL/Welfare/EfficientGraph.lean#L23)
- [`CQL.EfficientEdge`](../../CQL/Welfare/EfficientGraph.lean#L27)
- [`CQL.payoffBox`](../../CQL/Core/Assessment.lean#L152)
- [`CQL.exists_strictScore_mem_payoffBox_iff`](../../CQL/Welfare/FeasibleScores.lean#L118)

## Proposition F.4

**Score feasibility** · `F.4`

PDF 110 · TeX 6374–6383 · Proof 6384–6411

A single strictly efficient score vector in the closed own-payoff box exists exactly under acyclicity and strict endpoint separation on all nontrivial directed paths.

- [`CQL.exists_strictScore_mem_payoffBox_iff`](../../CQL/Welfare/FeasibleScores.lean#L118)

### F.4.necessity

Obligation · PDF 110 · TeX 6376–6382 · Proof 6384–6411

Strict comparisons force acyclicity and u\_s&gt;ℓ\_t for each positive-length path from s to t, including nonadjacent endpoints.

- [`CQL.exists_strictScore_mem_payoffBox_iff`](../../CQL/Welfare/FeasibleScores.lean#L118)

### F.4.sufficiency

Obligation · PDF 110 · TeX 6376–6382 · Proof 6384–6411

Acyclicity and all the strict endpoint inequalities suffice simultaneously for the full box, including degenerate own-payoff intervals.

- [`CQL.exists_strictScore_mem_payoffBox_iff`](../../CQL/Welfare/FeasibleScores.lean#L118)

## Extra.F.score

Example · PDF 110 · TeX 6413–6422

The two efficient edges admit separate whole-box witnesses. Their path requires a strict endpoint order excluded by the actual payoff intervals at b = 2/5.

- [`CQL.ScoreBoundaries.low_best`](../../CQL/ScoreBoundaries/Endpoints.lean#L41)
- [`CQL.ScoreBoundaries.edges`](../../CQL/ScoreBoundaries/Endpoints.lean#L20)
- [`CQL.ScoreBoundaries.efficient_iff`](../../CQL/ScoreBoundaries/Endpoints.lean#L30)
- [`CQL.ScoreBoundaries.low_box`](../../CQL/ScoreBoundaries/Endpoints.lean#L51)
- [`CQL.ScoreBoundaries.separate_comparisons`](../../CQL/ScoreBoundaries/Endpoints.lean#L55)
- [`CQL.ScoreBoundaries.separated`](../../CQL/ScoreBoundaries/Robust.lean#L33)
- [`CQL.ScoreBoundaries.no_joint_comparison`](../../CQL/ScoreBoundaries/Endpoints.lean#L63)

## Setup.F.path

Context · PDF 110 · TeX 6424–6432

The common rule is measurable, \[0,1\]-valued, monotone in its first argument, antitone in its second and swap-complementary. No continuity is required.

- [`CQL.CommonMonotoneBinaryRule`](../../CQL/Welfare/BinaryRule.lean#L22)
- [`CQL.CommonMonotoneBinaryRule.one_le_path_sum`](../../CQL/Welfare/PathBounds.lean#L45)

## Lemma F.5

**Errors along a path** · `F.5`

PDF 110–111 · TeX 6434–6442 · Proof 6443–6460

A common measurable complementary monotone rule gives total reverse error at least one for d≥2 and weakly reversed endpoints.

- [`CQL.CommonMonotoneBinaryRule.one_le_path_sum`](../../CQL/Welfare/PathBounds.lean#L45)
- [`CQL.CommonMonotoneBinaryRule.prob_le_two_edges`](../../CQL/Welfare/PathBounds.lean#L22)

### F.5.reverse-errors

Obligation · PDF 110–111 · TeX 6436–6441 · Proof 6443–6460

The path sum uses successor as the first argument of Q. Equal endpoint scores and repeated scores are allowed.

- [`CQL.CommonMonotoneBinaryRule.one_le_path_sum`](../../CQL/Welfare/PathBounds.lean#L45)

## Proposition F.6

**A path-based welfare bound** · `F.6`

PDF 111 · TeX 6462–6484 · Proof 6485–6511

With unique menu winners and an acyclic graph the loss is at least the minimum positive weighted runner-up gap for either policy clause.

- [`CQL.EfficientPath.cost_pos`](../../CQL/Welfare/PathBounds.lean#L197)
- [`CQL.EfficientPath.welfare_logit_le_coarseWelfare_sub_cost`](../../CQL/Welfare/PathBounds.lean#L233)
- [`CQL.EfficientPath.welfare_binary_le_coarseWelfare_sub_cost`](../../CQL/Welfare/PathBounds.lean#L242)
- [`CQL.EfficientPath.cost_isLeast`](../../CQL/Welfare/PathBounds.lean#L190)
- [`CQL.EfficientPath.menu_injective`](../../CQL/Welfare/PathBounds.lean#L119)

### F.6.logit

Obligation · PDF 111 · TeX 6464–6480 · Proof 6485–6511

One finite logit sensitivity β≥0 and v\_start≤v\_end suffice on the witnessed path of length at least two. The cost uses the best other class in each witness.

- [`CQL.EfficientPath.cost_pos`](../../CQL/Welfare/PathBounds.lean#L197)
- [`CQL.EfficientPath.welfare_logit_le_coarseWelfare_sub_cost`](../../CQL/Welfare/PathBounds.lean#L233)
- [`CQL.EfficientPath.cost_isLeast`](../../CQL/Welfare/PathBounds.lean#L190)
- [`CQL.EfficientPath.binaryLogit_le_failure`](../../CQL/Welfare/PathBounds.lean#L142)

### F.6.binary

Obligation · PDF 111 · TeX 6481–6483 · Proof 6485–6511

For binary witnesses the same cost applies to any common monotone binary rule with arbitrary feasible choices on all other rows.

- [`CQL.EfficientPath.welfare_binary_le_coarseWelfare_sub_cost`](../../CQL/Welfare/PathBounds.lean#L242)
- [`CQL.EfficientPath.cost_pos`](../../CQL/Welfare/PathBounds.lean#L197)
- [`CQL.EfficientPath.cost_isLeast`](../../CQL/Welfare/PathBounds.lean#L190)

## Extra.F.online

Context · PDF 111–112 · TeX 6524–6535

The pre-menu filtration, independent supported menu law, actual conditional choices, signed reward means and uniform second moments yield conditional welfare.

- [`CQL.OnlineWelfare.Process`](../../CQL/Welfare/OnlineSetting.lean#L38)
- [`CQL.OnlineWelfare.Process.choiceAvailable`](../../CQL/Welfare/OnlineObservations.lean#L29)
- [`CQL.OnlineWelfare.Process.conditionalReward`](../../CQL/Welfare/OnlineReward.lean#L70)
- [`CQL.OnlineWelfare.Process.bounds_of_eventual_welfare`](../../CQL/Welfare/OnlineReward.lean#L120)

## Corollary F.7

**A persistent loss under endpoint calibration** · `F.7`

PDF 112 · TeX 6537–6558 · Proof 6559–6574

Strict endpoint separation and asymptotic interval calibration imply both almost-sure limsup bounds for adaptive finite logit or common binary witness rules.

- [`CQL.OnlineWelfare.path_bounds`](../../CQL/Welfare/OnlinePath.lean#L28)
- [`CQL.OnlineWelfare.Process.conditionalReward`](../../CQL/Welfare/OnlineReward.lean#L70)

### F.7.conditional

Obligation · PDF 112 · TeX 6539–6553 · Proof 6559–6574

Almost surely the conditional expected reward has limsup at most W\_coarse−c. Only the two endpoints require interval calibration.

- [`CQL.OnlineWelfare.path_bounds`](../../CQL/Welfare/OnlinePath.lean#L28)
- [`CQL.OnlineWelfare.Process.conditionalReward`](../../CQL/Welfare/OnlineReward.lean#L70)

### F.7.realized

Obligation · PDF 112 · TeX 6547–6557 · Proof 6559–6574

Under the conditional reward and second-moment hypotheses the actual chronological Cesàro rewards obey the same almost-sure limsup bound.

- [`CQL.OnlineWelfare.path_bounds`](../../CQL/Welfare/OnlinePath.lean#L28)
- [`CQL.OnlineWelfare.Process.bounds_of_eventual_welfare`](../../CQL/Welfare/OnlineReward.lean#L120)

## Extra.F.calibration

Support · PDF 112 · TeX 6576–6593

For deterministic rewards, nonnegative own-observation weights with eventually positive denominator and vanishing prior share imply endpoint calibration. Strict separation and positive cost persist locally.

- [`CQL.OnlineWelfare.OwnWeights.deterministic_intervalCalibrated`](../../CQL/Welfare/OnlineBounds.lean#L27)
- [`CQL.OnlineWelfare.path_bounds_of_weights`](../../CQL/Welfare/OnlineBounds.lean#L38)
- [`CQL.OnlineWelfare.path_bounds_nearby`](../../CQL/Welfare/OnlinePath.lean#L87)

## Extra.F.boundary

Counterexample · PDF 112 · TeX 6595–6604

At touching endpoints no efficient score lies in the box. One realized online logit process with the prescribed scores and sensitivity k² has interval calibration and both welfare limits equal to the oracle almost surely, refuting every positive persistent gap at equality.

- [`CQL.ScoreCompletion.extra_boundary`](../../CQL/ScoreCompletion/Equality.lean#L97)

## Lemma F.8

**Singleton payoffs do not change the oracle's ranking** · `F.8`

PDF 113 · TeX 6608–6616 · Proof 6617–6621

Any signed singleton shifts add the same mass-weighted amount to every fixed policy and to the oracle. Ranking optimizers and policy gaps persist.

- [`CQL.welfare_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L59)
- [`CQL.coarseWelfare_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L65)
- [`CQL.isMaximizingRanking_singletonShift_iff`](../../CQL/Welfare/SingletonShifts.lean#L95)
- [`CQL.gap_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L101)

### F.8.fixed-policy

Obligation · PDF 113 · TeX 6610–6613 · Proof 6617–6621

At fixed policy the welfare shift is the signed sum of singleton masses times their shifts. Missing singletons contribute zero.

- [`CQL.welfare_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L59)

### F.8.ranking-optima

Obligation · PDF 113 · TeX 6613–6615 · Proof 6617–6621

The closure maximum changes by the same amount and each ranking is optimal before the shift iff it is optimal afterwards, including ties.

- [`CQL.coarseWelfare_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L65)
- [`CQL.isMaximizingRanking_singletonShift_iff`](../../CQL/Welfare/SingletonShifts.lean#L95)

### F.8.gaps

Obligation · PDF 113 · TeX 6615 · Proof 6617–6621

Subtracting the common shift preserves every fixed policy’s welfare shortfall. No invariance of the learned policy is assumed.

- [`CQL.gap_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L101)

## Extra.F.wines

Example · PDF 113 · TeX 6623–6646

Equation (F.13) for every feasible profile, including deterministic rankings, and every real shift. Along the specified branches the fixed-sensitivity long-run losses tend to 1/3 and 1/9, respectively, as sensitivity increases.

- [`CQL.Wine.welfare_comparison`](../../CQL/Wine/Application.lean#L121)
- [`CQL.Wine.equilibriumLoss_eq`](../../CQL/Wine/Welfare.lean#L85)
- [`CQL.Wine.oracle`](../../CQL/Wine/Welfare.lean#L68)
- [`CQL.Wine.singleton_shift`](../../CQL/Wine/Welfare.lean#L49)
- [`CQL.Wine.low_choice_limits`](../../CQL/Wine/Low.lean#L120)
- [`CQL.Wine.high_gap_zero`](../../CQL/Wine/Calculus.lean#L126)
- [`CQL.Wine.high_mixed_means`](../../CQL/Wine/Calculus.lean#L122)
- [`CQL.Wine.high_limits`](../../CQL/Wine/High.lean#L109)
- [`CQL.Wine.outcome_of_convergence`](../../CQL/Wine/Physical.lean#L59)
- [`CQL.Wine.low_selection`](../../CQL/Wine/Physical.lean#L95)
- [`CQL.Wine.high_selection`](../../CQL/Wine/Physical.lean#L101)

## Extra.F.family

Context · PDF 113 · TeX 6648–6658

Every 0&lt;p&lt;1 and h&gt;a&gt;b&gt;ℓ gives the four physical deterministic alternatives with the required masses and homogeneous A and B rewards. The online ceiling uses just their calibration.

- [`CQL.ConflictingMenus.Family`](../../CQL/Welfare/ConflictingMenus.lean#L29)
- [`CQL.ConflictingMenus.Family.rewardLaw`](../../CQL/Welfare/ObjectiveExample.lean#L76)
- [`CQL.ConflictingMenus.Family.reduced_mass_eq`](../../CQL/Welfare/ObjectiveExample.lean#L169)
- [`CQL.ConflictingMenus.Family.reduced_payoff_eq`](../../CQL/Welfare/ObjectiveExample.lean#L183)
- [`CQL.ConflictingMenus.Family.physical_means`](../../CQL/Welfare/ObjectiveExample.lean#L100)
- [`CQL.ConflictingMenus.Family.objective_mean`](../../CQL/Welfare/ObjectiveExample.lean#L96)
- [`CQL.OnlineWelfare.homogeneous_A`](../../CQL/Welfare/OnlineObservations.lean#L85)
- [`CQL.OnlineWelfare.homogeneous_B`](../../CQL/Welfare/OnlineObservations.lean#L91)
- [`CQL.OnlineWelfare.family_bounds`](../../CQL/Welfare/OnlineBounds.lean#L52)

## Lemma F.9

**Realization by objective alternatives** · `F.9`

PDF 113 · TeX 6660–6668 · Proof 6669–6677

The two menus arise from four deterministic physical alternatives. For 0&lt;p&lt;1 and h&gt;a&gt;b&gt;ℓ the ranking B&gt;C&gt;A attains both benchmarks.

- [`CQL.ConflictingMenus.Family.reduced_mass_eq`](../../CQL/Welfare/ObjectiveExample.lean#L169)
- [`CQL.ConflictingMenus.Family.reduced_support_iff`](../../CQL/Welfare/ObjectiveExample.lean#L175)
- [`CQL.ConflictingMenus.Family.reduced_payoff_eq`](../../CQL/Welfare/ObjectiveExample.lean#L183)
- [`CQL.ConflictingMenus.Family.fullWelfare_eq`](../../CQL/Welfare/ObjectiveExample.lean#L207)
- [`CQL.ConflictingMenus.Family.coarseWelfare_eq`](../../CQL/Welfare/ConflictingMenus.lean#L202)
- [`CQL.ConflictingMenus.Family.oracle_attains`](../../CQL/Welfare/ConflictingMenus.lean#L212)
- [`CQL.ConflictingMenus.Family.objective_mean`](../../CQL/Welfare/ObjectiveExample.lean#L96)
- [`CQL.ConflictingMenus.Family.physical_means`](../../CQL/Welfare/ObjectiveExample.lean#L100)
- [`CQL.ConflictingMenus.Family.objective_welfare_eq`](../../CQL/Welfare/ObjectiveExample.lean#L110)
- [`CQL.ConflictingMenus.oracle_strict`](../../CQL/Welfare/ConflictingMenus.lean#L188)

### F.9.realization

Obligation · PDF 113 · TeX 6662–6663 · Proof 6669–6677

For every within-class kernel the four Dirac rewards, two physical menus, masses and active incidence means give exactly the AC, BC tree.

- [`CQL.ConflictingMenus.Family.reduced_mass_eq`](../../CQL/Welfare/ObjectiveExample.lean#L169)
- [`CQL.ConflictingMenus.Family.reduced_support_iff`](../../CQL/Welfare/ObjectiveExample.lean#L175)
- [`CQL.ConflictingMenus.Family.reduced_payoff_eq`](../../CQL/Welfare/ObjectiveExample.lean#L183)
- [`CQL.ConflictingMenus.Family.objective_mean`](../../CQL/Welfare/ObjectiveExample.lean#L96)
- [`CQL.ConflictingMenus.Family.physical_means`](../../CQL/Welfare/ObjectiveExample.lean#L100)
- [`CQL.ConflictingMenus.Family.objective_welfare_eq`](../../CQL/Welfare/ObjectiveExample.lean#L110)

### F.9.values

Obligation · PDF 113 · TeX 6663–6666 · Proof 6669–6677

The physical maximum and the common-score maximum are both ph+(1−p)b.

- [`CQL.ConflictingMenus.Family.fullWelfare_eq`](../../CQL/Welfare/ObjectiveExample.lean#L207)
- [`CQL.ConflictingMenus.Family.coarseWelfare_eq`](../../CQL/Welfare/ConflictingMenus.lean#L202)
- [`CQL.ConflictingMenus.Family.full_eq_coarse`](../../CQL/Welfare/ObjectiveExample.lean#L213)

### F.9.attainment

Obligation · PDF 113 · TeX 6667 · Proof 6669–6677

Scores (0,2,1) induce the strict order B&gt;C&gt;A, selecting C in AC and B in BC to attain the oracle.

- [`CQL.ConflictingMenus.Family.oracle_attains`](../../CQL/Welfare/ConflictingMenus.lean#L212)
- [`CQL.ConflictingMenus.oracle_strict`](../../CQL/Welfare/ConflictingMenus.lean#L188)

## Proposition F.10

**Welfare bound under the calibrated ordering** · `F.10`

PDF 114 · TeX 6679–6695 · Proof 6696–6715

With A ranked weakly above B, the common binary ceiling has the printed positive gap and is sharp in the high-sensitivity logit limit.

- [`CQL.ConflictingMenus.Family.binary_welfare_le`](../../CQL/Welfare/BinaryRule.lean#L119)
- [`CQL.ConflictingMenus.Family.coarse_gap`](../../CQL/Welfare/BinaryRule.lean#L140)
- [`CQL.ConflictingMenus.Family.sharpness`](../../CQL/Welfare/Sharpness.lean#L106)

### F.10.ceiling

Obligation · PDF 114 · TeX 6681–6687 · Proof 6696–6715

For every common monotone binary rule and unrestricted C score, v\_A≥v\_B bounds welfare by max{pa+(1−p)b,ph+(1−p)ℓ}.

- [`CQL.ConflictingMenus.Family.binary_welfare_le`](../../CQL/Welfare/BinaryRule.lean#L119)

### F.10.gap

Obligation · PDF 114 · TeX 6688–6691 · Proof 6696–6715

Subtracting the ceiling from the oracle gives min{p(h−a),(1−p)(b−ℓ)}&gt;0 throughout the open family.

- [`CQL.ConflictingMenus.Family.coarse_gap`](../../CQL/Welfare/BinaryRule.lean#L140)
- [`CQL.ConflictingMenus.Family.coarseWelfare_eq`](../../CQL/Welfare/ConflictingMenus.lean#L202)

### F.10.sharpness

Obligation · PDF 114 · TeX 6692–6694 · Proof 6696–6715

A single vector in the own-payoff box with A=a and B=b reaches the ceiling along logit sensitivities tending to infinity.

- [`CQL.ConflictingMenus.Family.sharpness`](../../CQL/Welfare/Sharpness.lean#L106)
- [`CQL.ConflictingMenus.Family.mem_payoffBox_iff`](../../CQL/Welfare/Sharpness.lean#L52)

## Setup.F.online

Context · PDF 114 · TeX 6717–6724

The pre-menu filtration fixes the scores and rule before the independent current menu, including adaptive finite sensitivities via the logit-to-common-rule theorem.

- [`CQL.OnlineWelfare.Process`](../../CQL/Welfare/OnlineSetting.lean#L38)
- [`CQL.OnlineWelfare.Process.UsesCommonBinary`](../../CQL/Welfare/OnlineSetting.lean#L103)
- [`CQL.OnlineWelfare.Process.UsesLogit`](../../CQL/Welfare/OnlineSetting.lean#L86)
- [`CQL.OnlineWelfare.Process.UsesLogit.commonBinary`](../../CQL/Welfare/OnlineObservations.lean#L69)
- [`CQL.OnlineWelfare.Process.conditionalReward`](../../CQL/Welfare/OnlineReward.lean#L70)

## Theorem F.11

**The long-run aggregation bound** · `F.11`

PDF 114 · TeX 6726–6757 · Proof 6758–6782

Endpoint convergence suffices for the conditional and realized bounds. The stated nonnegative history-dependent aggregation rules imply this convergence.

- [`CQL.OnlineWelfare.family_bounds`](../../CQL/Welfare/OnlineBounds.lean#L52)
- [`CQL.OnlineWelfare.family_bounds_of_weights`](../../CQL/Welfare/OnlineBounds.lean#L72)

### F.11.conditional

Obligation · PDF 114 · TeX 6728–6733 · Proof 6758–6782

Almost-sure limits A→a and B→b force the upper bound on the conditional limsup. Neither C nor the common rule needs a limit.

- [`CQL.OnlineWelfare.family_bounds`](../../CQL/Welfare/OnlineBounds.lean#L52)
- [`CQL.OnlineWelfare.Process.conditionalReward`](../../CQL/Welfare/OnlineReward.lean#L70)

### F.11.realized

Obligation · PDF 114 · TeX 6734–6737 · Proof 6758–6782

The same event bounds the realized Cesàro limsup by the two-endpoint ceiling for the actual reward process.

- [`CQL.OnlineWelfare.family_bounds`](../../CQL/Welfare/OnlineBounds.lean#L52)
- [`CQL.OnlineWelfare.Process.bounds_of_eventual_welfare`](../../CQL/Welfare/OnlineReward.lean#L120)

### F.11.aggregation

Obligation · PDF 114 · TeX 6738–6756 · Proof 6758–6782

Only A and B require eventually positive denominators and vanishing prior shares. Weights can be recomputed from all past observations, with no bound away from zero.

- [`CQL.OnlineWelfare.family_bounds_of_weights`](../../CQL/Welfare/OnlineBounds.lean#L72)
- [`CQL.OnlineWelfare.OwnWeights.calibratedAt`](../../CQL/Welfare/OnlineWeights.lean#L38)
- [`CQL.OnlineWelfare.OwnWeights.constant_score_eq`](../../CQL/Welfare/OnlineWeights.lean#L26)

## Extra.F.numeric

Example · PDF 115 · TeX 6784–6798

At p=1/2, h=1, ℓ=0, a=3/5 and b=2/5 the oracle is 7/10, the ceiling 1/2 and the gap 1/5. The positive-loss formula applies throughout 0&lt;p&lt;1, h&gt;a&gt;b&gt;ℓ.

- [`CQL.OnlineWelfare.family_bounds`](../../CQL/Welfare/OnlineBounds.lean#L52)
- [`CQL.OnlineWelfare.family_bounds_of_weights`](../../CQL/Welfare/OnlineBounds.lean#L72)
- [`CQL.ConflictingMenus.illustration_values`](../../CQL/Welfare/Sharpness.lean#L131)
- [`CQL.OnlineWelfare.illustration_bounds`](../../CQL/Welfare/OnlineImpossibility.lean#L88)
- [`CQL.ConflictingMenus.Family.coarse_gap`](../../CQL/Welfare/BinaryRule.lean#L140)

## Setup.F.example

Context · PDF 115 · TeX 6800–6806

The two equal-mass menus have separate representatives of C with point rewards 1 and 0. A has reward 3/5. Both B values are realized with arbitrary fixed feasible implementation and the mixed table does not require b &lt; 3/5.

- [`CQL.ConflictingMenus.illustration`](../../CQL/Welfare/Sharpness.lean#L119)
- [`CQL.ConflictingMenus.Family.objective`](../../CQL/Welfare/ObjectiveExample.lean#L86)
- [`CQL.ConflictingMenus.Illustration.laws`](../../CQL/Welfare/IllustrationPhysical.lean#L24)
- [`CQL.ConflictingMenus.Illustration.relabel`](../../CQL/Welfare/IllustrationPhysical.lean#L38)
- [`CQL.ConflictingMenus.Mixed.mass`](../../CQL/Welfare/MixedIllustration.lean#L36)
- [`CQL.ConflictingMenus.Mixed.objective`](../../CQL/Welfare/MixedPhysical.lean#L34)
- [`CQL.ConflictingMenus.Mixed.laws`](../../CQL/Welfare/MixedPhysical.lean#L30)
- [`CQL.ConflictingMenus.Mixed.physical_means`](../../CQL/Welfare/MixedPhysical.lean#L45)
- [`CQL.ConflictingMenus.Mixed.relabel`](../../CQL/Welfare/MixedPhysical.lean#L80)

## Lemma F.12

**Global convergence with a persistent welfare loss** · `F.12`

PDF 115 · TeX 6803–6822 · Proof 6823–6886

For each of the two allowed payoffs and each finite β ≥ 0 the unique SVE has both stability properties in both systems. Physical joint learning and realized welfare converge almost surely from every prior. Then the equilibrium choices, values and welfare have the two stated limits and oracle comparisons.

- [`CQL.ConflictingMenus.Illustration.equilibrium`](../../CQL/Welfare/IllustrationEquilibrium.lean#L136)
- [`CQL.ConflictingMenus.Illustration.stability`](../../CQL/Welfare/IllustrationStability.lean#L17)
- [`CQL.ConflictingMenus.Illustration.learning`](../../CQL/Welfare/IllustrationPhysical.lean#L54)
- [`CQL.ConflictingMenus.Illustration.limiting_policy`](../../CQL/Welfare/IllustrationLimit.lean#L68)
- [`CQL.ConflictingMenus.Mixed.equilibrium`](../../CQL/Welfare/MixedIllustration.lean#L158)
- [`CQL.ConflictingMenus.Mixed.stability`](../../CQL/Welfare/MixedIllustration.lean#L171)
- [`CQL.ConflictingMenus.Mixed.learning`](../../CQL/Welfare/MixedPhysical.lean#L98)
- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)

### F.12.low-unique

Obligation · PDF 115 · TeX 6805–6808 · Proof 6823–6886

At b = 2/5 every SVE is the same (3/5, 2/5, cβ) and its logit profile, including c₀ = 1/2.

- [`CQL.ConflictingMenus.Illustration.equilibrium`](../../CQL/Welfare/IllustrationEquilibrium.lean#L136)
- [`CQL.ConflictingMenus.Illustration.sve_iff`](../../CQL/Welfare/IllustrationEquilibrium.lean#L115)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)

### F.12.mixed-unique

Obligation · PDF 115 · TeX 6805–6808 · Proof 6823–6886

At b = 2/3 every finite β ≥ 0 has exactly one SVE (3/5, 2/3, cβ) with the corresponding logit profile.

- [`CQL.ConflictingMenus.Mixed.equilibrium`](../../CQL/Welfare/MixedIllustration.lean#L158)
- [`CQL.ConflictingMenus.Mixed.sve_iff`](../../CQL/Welfare/MixedIllustration.lean#L136)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)

### F.12.low-stability

Obligation · PDF 115 · TeX 6808–6810 · Proof 6823–6886

At b = 2/5 the normalized equilibrium and joint equilibrium are globally asymptotically and locally exponentially stable for all finite valuations and interior joint frequencies.

- [`CQL.ConflictingMenus.Illustration.stability`](../../CQL/Welfare/IllustrationStability.lean#L17)
- [`CQL.IsSVE.oneClass_stability`](../../CQL/Dynamics/OneClassStability.lean#L98)

### F.12.mixed-stability

Obligation · PDF 115 · TeX 6808–6810 · Proof 6823–6886

At b = 2/3 both nonlinear systems have global asymptotic and local exponential stability on their full domains, including valuation and frequency perturbations in the joint system.

- [`CQL.ConflictingMenus.Mixed.stability`](../../CQL/Welfare/MixedIllustration.lean#L171)
- [`CQL.IsSVE.oneClass_stability`](../../CQL/Dynamics/OneClassStability.lean#L98)

### F.12.low-learning

Obligation · PDF 115 · TeX 6810–6813 · Proof 6823–6886

At b = 2/5, every physical harmonic process with arbitrary finite initial scores and positive real prior counts converges almost surely to the stated valuation and propensity pair at each fixed β.

- [`CQL.ConflictingMenus.Illustration.learning`](../../CQL/Welfare/IllustrationPhysical.lean#L54)
- [`CQL.ConflictingMenus.Illustration.moments`](../../CQL/Welfare/IllustrationPhysical.lean#L32)
- [`CQL.ConflictingMenus.Illustration.relabel`](../../CQL/Welfare/IllustrationPhysical.lean#L38)
- [`CQL.Probability.ObjectiveSampling.converges_of_relabeled_stability`](../../CQL/Probability/RelabeledLearning.lean#L19)

### F.12.mixed-learning

Obligation · PDF 115 · TeX 6810–6813 · Proof 6823–6886

At b = 2/3, the same joint assertion holds for every admissible physical process and prior, with one shared visit count for C and its two deterministic returns.

- [`CQL.ConflictingMenus.Mixed.learning`](../../CQL/Welfare/MixedPhysical.lean#L98)
- [`CQL.ConflictingMenus.Mixed.moments`](../../CQL/Welfare/MixedPhysical.lean#L39)
- [`CQL.ConflictingMenus.Mixed.relabel`](../../CQL/Welfare/MixedPhysical.lean#L80)
- [`CQL.Probability.ObjectiveSampling.converges_of_relabeled_stability`](../../CQL/Probability/RelabeledLearning.lean#L19)

### F.12.item1

Printed part · PDF 115 · TeX 6815–6817 · Proof 6823–6886

The same equilibrium family gives the C valuation and both menu limits, welfare 2/3 and coarse value 5/6 after fixed-sensitivity learning.

- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)
- [`CQL.ConflictingMenus.Mixed.learning`](../../CQL/Welfare/MixedPhysical.lean#L98)
- [`CQL.ConflictingMenus.Mixed.coarseWelfare_eq`](../../CQL/Welfare/MixedLimits.lean#L107)

### F.12.mixed-limits

Obligation · PDF 115 · TeX 6815–6816 · Proof 6823–6886

For every equilibrium family cβ tends to 2/3 and the C probabilities in AC and BC tend to 1 and 1/2 respectively. The second probability follows from finite consistency.

- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)
- [`CQL.ConflictingMenus.Mixed.root_tendsto`](../../CQL/Welfare/MixedLimits.lean#L34)
- [`CQL.ConflictingMenus.Mixed.first_tendsto`](../../CQL/Welfare/MixedLimits.lean#L44)
- [`CQL.ConflictingMenus.Mixed.second_eq`](../../CQL/Welfare/MixedLimits.lean#L57)
- [`CQL.ConflictingMenus.Mixed.second_tendsto`](../../CQL/Welfare/MixedLimits.lean#L74)

### F.12.mixed-welfare

Obligation · PDF 115 · TeX 6817 · Proof 6823–6886

Realized average welfare has the equilibrium value almost surely in the long run at fixed β. That value tends to 2/3, while B above C above A attains the coarse optimum 5/6.

- [`CQL.ConflictingMenus.Mixed.learning`](../../CQL/Welfare/MixedPhysical.lean#L98)
- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)
- [`CQL.ConflictingMenus.Mixed.welfare_le`](../../CQL/Welfare/MixedLimits.lean#L99)
- [`CQL.ConflictingMenus.Mixed.welfare_oracleSelector`](../../CQL/Welfare/MixedLimits.lean#L103)
- [`CQL.ConflictingMenus.Mixed.coarseWelfare_eq`](../../CQL/Welfare/MixedLimits.lean#L107)

### F.12.item2

Printed part · PDF 115 · TeX 6818–6820 · Proof 6823–6886

At b = 2/5, C has limiting score zero. A and B win the two menus. Long-run welfare tends to 1/2 and coarse welfare is 7/10.

- [`CQL.ConflictingMenus.Illustration.limiting_policy`](../../CQL/Welfare/IllustrationLimit.lean#L68)
- [`CQL.ConflictingMenus.Illustration.learning`](../../CQL/Welfare/IllustrationPhysical.lean#L54)
- [`CQL.ConflictingMenus.illustration_oracle_policy`](../../CQL/Welfare/Sharpness.lean#L137)

### F.12.low-limits

Obligation · PDF 115 · TeX 6818–6819 · Proof 6823–6886

The full valuation and logit profile tend to (3/5, 2/5, 0) and the strict selector of A in AC and B in BC.

- [`CQL.ConflictingMenus.Illustration.limiting_policy`](../../CQL/Welfare/IllustrationLimit.lean#L68)
- [`CQL.ConflictingMenus.Illustration.root_tendsto_zero`](../../CQL/Welfare/IllustrationLimit.lean#L50)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)

### F.12.low-welfare

Obligation · PDF 115 · TeX 6819–6820 · Proof 6823–6886

The actual calendar mean converges almost surely at fixed β. Its equilibrium limit tends to 1/2 against the attainable coarse optimum 7/10.

- [`CQL.ConflictingMenus.Illustration.learning`](../../CQL/Welfare/IllustrationPhysical.lean#L54)
- [`CQL.ConflictingMenus.Illustration.limiting_policy`](../../CQL/Welfare/IllustrationLimit.lean#L68)
- [`CQL.ConflictingMenus.illustration_oracle_policy`](../../CQL/Welfare/Sharpness.lean#L137)
- [`CQL.ConflictingMenus.illustration_values`](../../CQL/Welfare/Sharpness.lean#L131)

## Extra.F.scalar

Argument step · PDF 115–116 · TeX 6823–6885

Both scalar reductions, the negative scalar drift slope at the unique root, and the large-sensitivity limits hold. The low proof uses a monotone cleared residual and direct bounds. Stability uses a direct nonlinear estimate. This certifies the registered argument by equivalent routes.

- [`CQL.ConflictingMenus.Illustration.assessment_C`](../../CQL/Welfare/IllustrationEquilibrium.lean#L37)
- [`CQL.ConflictingMenus.Illustration.sve_iff`](../../CQL/Welfare/IllustrationEquilibrium.lean#L115)
- [`CQL.ConflictingMenus.Illustration.deriv_target_lt_one`](../../CQL/Welfare/IllustrationEquilibrium.lean#L83)
- [`CQL.ConflictingMenus.Illustration.limiting_policy`](../../CQL/Welfare/IllustrationLimit.lean#L68)
- [`CQL.ConflictingMenus.Mixed.assessment_C`](../../CQL/Welfare/MixedIllustration.lean#L73)
- [`CQL.ConflictingMenus.Mixed.sve_iff`](../../CQL/Welfare/MixedIllustration.lean#L136)
- [`CQL.ConflictingMenus.Mixed.derivative`](../../CQL/Welfare/MixedIllustration.lean#L93)
- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)
- [`CQL.Probability.ObjectiveSampling.relabeled_reward_limit`](../../CQL/Welfare/RelabeledLimits.lean#L28)

## Extra.F.reweight

Support · PDF 116 · TeX 6888–6896

Actual finite-prefix estimator with harmonic fallback and empirical menu means weighted 5/8 and 3/8. The induced fixed-sensitivity experiment has persistent sampling, score and policy convergence, and the realized welfare limit. The subsequent sensitivity limit recovers the oracle and its value 5/6.

- [`CQL.ScoreBoundaries.estimate_past`](../../CQL/ScoreBoundaries/Recovery.lean#L42)
- [`CQL.ScoreBoundaries.withinMenu_eq`](../../CQL/ScoreBoundaries/Recovery.lean#L65)
- [`CQL.ScoreBoundaries.estimate_ready`](../../CQL/ScoreBoundaries/Recovery.lean#L77)
- [`CQL.ScoreBoundaries.estimate_bound`](../../CQL/ScoreBoundaries/Recovery.lean#L84)
- [`CQL.ScoreBoundaries.conditional_pair`](../../CQL/ScoreBoundaries/Sampling.lean#L44)
- [`CQL.ScoreBoundaries.lower_bound`](../../CQL/ScoreBoundaries/Estimates.lean#L32)
- [`CQL.ScoreBoundaries.persistent`](../../CQL/ScoreBoundaries/Estimates.lean#L64)
- [`CQL.ScoreBoundaries.exists_process`](../../CQL/ScoreBoundaries/Realization.lean#L31)
- [`CQL.ScoreBoundaries.Reweights.bounded`](../../CQL/ScoreBoundaries/Choice.lean#L31)
- [`CQL.ScoreBoundaries.Reweights.samples`](../../CQL/ScoreBoundaries/Choice.lean#L37)
- [`CQL.ScoreBoundaries.Reweights.scores`](../../CQL/ScoreBoundaries/Choice.lean#L42)
- [`CQL.ScoreBoundaries.Reweights.choice`](../../CQL/ScoreBoundaries/Choice.lean#L82)
- [`CQL.ScoreBoundaries.Reweights.realized`](../../CQL/ScoreBoundaries/Choice.lean#L90)
- [`CQL.ScoreBoundaries.reweighted_experiment`](../../CQL/ScoreBoundaries/Application.lean#L62)
- [`CQL.ConflictingMenus.Mixed.weighted_policy`](../../CQL/Welfare/MixedRanking.lean#L46)
