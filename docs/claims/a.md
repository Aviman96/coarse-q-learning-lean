# Appendix A

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

11 named statements · 70 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Lemma A.1](#lemma-a1) · [Lemma A.2](#lemma-a2) · [Lemma A.3](#lemma-a3) · [Proposition A.4](#proposition-a4) · [Proposition A.5](#proposition-a5) · [Corollary A.6](#corollary-a6) · [Proposition A.7](#proposition-a7) · [Proposition A.8](#proposition-a8) · [Proposition A.9](#proposition-a9) · [Proposition A.10](#proposition-a10) · [Proposition A.11](#proposition-a11)

## Setup.A

Context · PDF 51 · TeX 1992–2010

On the retained class space, availability and selection probability are positive. R is the unconditional reward contribution and g is R divided by selection probability, as in lines 2000–2004. The common gain uses total positive prior mass plus k plus one. Positive normalized frequencies constitute the relative simplex interior.

- [`CQL.StandingModel.reduction`](../../CQL/StandingModel/Application.lean#L19)
- [`CQL.StandingModel.reduced`](../../CQL/StandingModel/Visits.lean#L19)
- [`CQL.StandingModel.interior_iff`](../../CQL/StandingModel/Simplex.lean#L43)
- [`CQL.StandingModel.experiment`](../../CQL/StandingModel/Visits.lean#L28)

## Lemma A.1

**Reduction to class menus** · `A.1`

PDF 51 · TeX 2012–2028 · Proof 2029–2047

Fixed supported implementation preserves masses, assessment and both mean fields on active labels, including uniform selection.

- [`CQL.ObjectiveModel.reduced_mass0_original`](../../CQL/Core/ObjectiveReduction.lean#L165)
- [`CQL.ObjectiveModel.reduced_incidence_mean`](../../CQL/Core/ObjectiveReduction.lean#L171)
- [`CQL.ObjectiveModel.conditioned_reward_mean`](../../CQL/Core/Reduction.lean#L59)
- [`CQL.ObjectiveModel.propensity_reduce`](../../CQL/Core/Reduction.lean#L124)
- [`CQL.ObjectiveModel.rewardMass_reduce`](../../CQL/Core/Reduction.lean#L142)
- [`CQL.ObjectiveModel.assessment_reduce`](../../CQL/Core/Reduction.lean#L161)
- [`CQL.ObjectiveModel.normalizedDrift_reduce`](../../CQL/Core/Reduction.lean#L168)
- [`CQL.ObjectiveModel.jointDrift_reduce`](../../CQL/Core/Reduction.lean#L174)
- [`CQL.uniformKernel_weight`](../../CQL/Core/ObjectiveMenu.lean#L69)
- [`CQL.physicalMean_uniform`](../../CQL/Core/ObjectiveMenu.lean#L74)

### A.1.reduced-means

Obligation · PDF 51 · TeX 2014–2025 · Proof 2029–2047

The supported incidence mean uses the fixed implementation kernel and the original physical masses divided by their fiber mass.

- [`CQL.ObjectiveModel.reduced_mass0_original`](../../CQL/Core/ObjectiveReduction.lean#L165)
- [`CQL.ObjectiveModel.reduced_incidence_mean`](../../CQL/Core/ObjectiveReduction.lean#L171)
- [`CQL.ObjectiveModel.conditioned_reward_mean`](../../CQL/Core/Reduction.lean#L59)

### A.1.drifts

Obligation · PDF 51 · TeX 2025–2026 · Proof 2029–2047

Reduction preserves the conditional payoff, the normalized drift and both components of the joint drift at every positive simplex frequency.

- [`CQL.ObjectiveModel.assessment_reduce`](../../CQL/Core/Reduction.lean#L161)
- [`CQL.ObjectiveModel.normalizedDrift_reduce`](../../CQL/Core/Reduction.lean#L168)
- [`CQL.ObjectiveModel.jointDrift_reduce`](../../CQL/Core/Reduction.lean#L174)

### A.1.masses

Obligation · PDF 51 · TeX 2025 · Proof 2029–2047

On retained classes the propensity and unconditional reward contribution equal their physical counterparts.

- [`CQL.ObjectiveModel.propensity_reduce`](../../CQL/Core/Reduction.lean#L124)
- [`CQL.ObjectiveModel.rewardMass_reduce`](../../CQL/Core/Reduction.lean#L142)

### A.1.uniform-kernel

Obligation · PDF 51 · TeX 2026–2027 · Proof 2029–2047

Each available representative has inverse-count weight in the uniform kernel, giving the arithmetic mean.

- [`CQL.uniformKernel_weight`](../../CQL/Core/ObjectiveMenu.lean#L69)
- [`CQL.physicalMean_uniform`](../../CQL/Core/ObjectiveMenu.lean#L74)

## Extra.A.law

Support · PDF 51 · TeX 2029–2047

The observed history follows the reduced conditional mixture law. Matching reduced processes have the same finite-prefix and entire sequence laws.

- [`CQL.Probability.ObjectiveSampling.reducedSampling`](../../CQL/Probability/ObservedProcess.lean#L56)
- [`CQL.Probability.ObjectiveSampling.observedStepLaw`](../../CQL/Probability/ObjectiveTransition.lean#L132)
- [`CQL.Probability.ObjectiveSampling.observedHistoryLaw`](../../CQL/Probability/ObservedHistory.lean#L91)
- [`CQL.Probability.ObjectiveSampling.observedConditionalMoments`](../../CQL/Probability/ObservedMoments.lean#L42)
- [`CQL.Probability.mixture_incidence_mean`](../../CQL/Probability/ObjectiveReward.lean#L108)

## Lemma A.2

**Well-posedness, boundedness, and positive frequencies** · `A.2`

PDF 51–52 · TeX 2050–2068 · Proof 2069–2088

Both mean fields have unique global forward solutions, coordinate bounds and a common equilibrium. Joint frequencies have a positive pathwise lower bound.

- [`CQL.exists_unique_joint_forward`](../../CQL/Dynamics/ForwardExistence.lean#L38)
- [`CQL.exists_unique_normalized_forward`](../../CQL/Dynamics/ForwardExistence.lean#L25)
- [`CQL.IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L94)
- [`CQL.IsJointTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L103)
- [`CQL.IsJointTrajectoryOn.frequency_sInf_pos`](../../CQL/Dynamics/FrequencyFilter.lean#L128)
- [`CQL.sveSet_subset_payoffBox`](../../CQL/Equilibrium/Elementary.lean#L51)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)
- [`CQL.normalizedDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L118)
- [`CQL.exists_joint_normalized_equilibrium`](../../CQL/Equilibrium/Existence.lean#L38)

### A.2.joint-forward

Obligation · PDF 51 · TeX 2052–2059 · Proof 2069–2088

From each finite valuation and interior simplex frequency a joint trajectory exists and is unique on all nonnegative times.

- [`CQL.exists_unique_joint_forward`](../../CQL/Dynamics/ForwardExistence.lean#L38)

### A.2.normalized-forward

Obligation · PDF 51 · TeX 2052–2059 · Proof 2069–2088

From every finite valuation the normalized solution exists and is unique on the forward half-line.

- [`CQL.exists_unique_normalized_forward`](../../CQL/Dynamics/ForwardExistence.lean#L25)

### A.2.trapping

Obligation · PDF 51 · TeX 2060–2064 · Proof 2069–2088

Both flows stay coordinatewise between the initial values and the extrema of the supported class payoffs on every forward interval.

- [`CQL.IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L94)
- [`CQL.IsJointTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L103)

### A.2.payoff-box

Obligation · PDF 52 · TeX 2065–2066 · Proof 2069–2088

Every stationary valuation of either field lies in the closed payoff box even with singleton coordinate intervals.

- [`CQL.sveSet_subset_payoffBox`](../../CQL/Equilibrium/Elementary.lean#L51)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)
- [`CQL.normalizedDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L118)

### A.2.positive-infimum

Obligation · PDF 52 · TeX 2065 · Proof 2069–2088

Each joint forward trajectory has strictly positive frequency infimum for every retained class.

- [`CQL.IsJointTrajectoryOn.frequency_sInf_pos`](../../CQL/Dynamics/FrequencyFilter.lean#L128)

### A.2.existence

Obligation · PDF 52 · TeX 2066–2067 · Proof 2069–2088

The approved Brouwer proof gives a common stationary valuation in the payoff box with joint frequency equal to its propensity.

- [`CQL.exists_joint_normalized_equilibrium`](../../CQL/Equilibrium/Existence.lean#L38)

## Extra.A.steady

Support · PDF 52 · TeX 2069–2102

Compact trapping and the frequency filter give the positive bound. The equilibrium graph and smooth change to sufficient statistics hold for the two actual fields.

- [`CQL.exists_unique_joint_forward`](../../CQL/Dynamics/ForwardExistence.lean#L38)
- [`CQL.exists_unique_normalized_forward`](../../CQL/Dynamics/ForwardExistence.lean#L25)
- [`CQL.IsNormalizedTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L94)
- [`CQL.IsJointTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L103)
- [`CQL.IsJointTrajectoryOn.frequency_sInf_pos`](../../CQL/Dynamics/FrequencyFilter.lean#L128)
- [`CQL.sveSet_subset_payoffBox`](../../CQL/Equilibrium/Elementary.lean#L51)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)
- [`CQL.normalizedDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L118)
- [`CQL.exists_joint_normalized_equilibrium`](../../CQL/Equilibrium/Existence.lean#L38)
- [`CQL.sufficientDrift_at_weightedValuation`](../../CQL/Core/Dynamics.lean#L102)
- [`CQL.jointFrequency_integral_eq`](../../CQL/Dynamics/FrequencyFilter.lean#L111)
- [`CQL.IsJointTrajectoryOn.frequency_lower_bounds`](../../CQL/Dynamics/FrequencyFilter.lean#L119)
- [`CQL.isJointTrajectoryOn_iff_toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L128)
- [`CQL.contDiff_jointToSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L47)
- [`CQL.contDiffOn_sufficientToJoint`](../../CQL/Dynamics/SufficientCoordinates.lean#L51)

## Extra.A.info

Context · PDF 52 · TeX 2104–2114

Conditioning after implementation and before reward gives the chosen alternative mean and the uniform conditional second-moment bound. The nested pre-menu history determines the visit denominators.

- [`CQL.Probability.ObjectiveSampling.selectedRewardMoments`](../../CQL/Probability/SelectedRewardMoments.lean#L72)
- [`CQL.Probability.ObjectiveSampling.adaptiveMoments`](../../CQL/Probability/ObjectiveVisitLaw.lean#L38)
- [`CQL.Probability.ObjectiveSampling.observedCount_measurable`](../../CQL/Probability/ObjectiveVisitLaw.lean#L30)
- [`CQL.Probability.valueAtHistory_past`](../../CQL/Probability/ObjectiveSampling.lean#L114)
- [`CQL.Probability.measurable_valueAtHistory`](../../CQL/Probability/ObservedKernels.lean#L116)
- [`CQL.Probability.observedInfo_le_beforeMenu`](../../CQL/Probability/ObservedInformation.lean#L40)
- [`CQL.Probability.beforeMenu_le_beforeReward`](../../CQL/Probability/ObservedInformation.lean#L49)
- [`CQL.Probability.beforeReward_le_beforeMenu_succ`](../../CQL/Probability/ObservedInformation.lean#L64)

## Lemma A.3

**A visit-count martingale law** · `A.3`

PDF 52 · TeX 2115–2129 · Proof 2130–2151

On one probability-one event for every label the centered visit series converges and the normalized sum tends to zero whenever visits diverge.

- [`CQL.Probability.ObjectiveSampling.visitLaw`](../../CQL/Probability/ObjectiveVisitLaw.lean#L68)

### A.3.visit-series

Obligation · PDF 52 · TeX 2117–2124 · Proof 2130–2151

The chronological series centers the selected reward at its physical arm mean and divides by prior plus previous visits plus one.

- [`CQL.Probability.ObjectiveSampling.visitLaw`](../../CQL/Probability/ObjectiveVisitLaw.lean#L68)

### A.3.visit-law

Obligation · PDF 52 · TeX 2124–2128 · Proof 2130–2151

On infinite visits the cumulative centered reward through dates before k divided by prior plus visits tends to zero almost surely.

- [`CQL.Probability.ObjectiveSampling.visitLaw`](../../CQL/Probability/ObjectiveVisitLaw.lean#L68)

## Proposition A.4

**Boundedness and infinite sampling** · `A.4`

PDF 53 · TeX 2153–2164 · Proof 2165–2198

At fixed finite sensitivity and finite second moments, unprojected values are bounded, the limiting minimum frequency is positive, and every retained class has infinitely many visits and the two gain sums almost surely.

- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.ObjectiveSampling.valuationsBounded`](../../CQL/Probability/ValuationBounds.lean#L85)
- [`CQL.Probability.effectiveGain_sums`](../../CQL/Probability/SamplingBounds.lean#L59)

### A.4.bounded-values

Obligation · PDF 53 · TeX 2155–2161 · Proof 2165–2198

For arbitrary positive real prior counts the raw and retained valuation paths are bounded almost surely without truncating rewards.

- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.ObjectiveSampling.valuationsBounded`](../../CQL/Probability/ValuationBounds.lean#L85)

### A.4.positive-frequencies

Obligation · PDF 53 · TeX 2155–2161 · Proof 2165–2198

At fixed finite sensitivity the minimum over active classes of the prior-adjusted frequencies has strictly positive liminf almost surely.

- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)

### A.4.effective-gains

Obligation · PDF 53 · TeX 2162–2163 · Proof 2165–2198

Each chronological effective gain sum diverges and its squares are summable almost surely, with skipped dates contributing zero.

- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.effectiveGain_sums`](../../CQL/Probability/SamplingBounds.lean#L59)

### A.4.infinite-visits

Obligation · PDF 53 · TeX 2162 · Proof 2165–2198

Every positive-availability class has diverging prior-excluded visit counts on the same full-measure event.

- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)

## Extra.A.average

Support · PDF 53 · TeX 2165–2178

For any realized history, prior-weighted initial valuation plus selected rewards divided by the current count including the prior gives the exact valuation.

- [`CQL.learningValuation_eq_sampleAverage`](../../CQL/Core/HarmonicIdentities.lean#L91)
- [`CQL.learningValuation_mul_weight`](../../CQL/Core/HarmonicIdentities.lean#L74)

## Extra.A.freq_law

Support · PDF 53 · TeX 2178–2194

The pre-menu compensated count divided by calendar time tends to zero almost surely. The pathwise logit bound then gives positive limiting frequencies.

- [`CQL.Probability.ObjectiveSampling.indicator_condExp`](../../CQL/Probability/FrequencyLaw.lean#L108)
- [`CQL.Probability.ObjectiveSampling.frequencyLaw`](../../CQL/Probability/FrequencyLaw.lean#L133)
- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.physicalPropensity_lower`](../../CQL/Probability/SamplingBounds.lean#L40)

## Extra.A.tail

Support · PDF 53 · TeX 2200–2202

A single squared-reward tail cutoff works across the finite family of stationary reward laws and all dates.

- [`CQL.Probability.RewardMoments.primitiveSquareTails`](../../CQL/Probability/RewardSquareTails.lean#L19)
- [`CQL.Probability.ObjectiveSampling.uniformIntegrable_potential_sq`](../../CQL/Probability/RewardSquareTails.lean#L46)

## Proposition A.5

**Asymptotic pseudo-trajectory** · `A.5`

PDF 54 · TeX 2206–2218 · Proof 2219–2270

Physical affine tracking holds on the harmonic mesh. The discrete limit set equals the real-time limit set and satisfies all topology, invariance and internal chain conclusions.

- [`CQL.Probability.ObjectiveSampling.jointAffineTracking`](../../CQL/Probability/JointApproximation.lean#L42)
- [`CQL.Probability.jointInterpolation_eq`](../../CQL/Probability/JointApproximation.lean#L31)
- [`CQL.TracksAllWindows`](../../CQL/Math/WindowTracking.lean#L29)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.InternallyChainTransitive`](../../CQL/Math/WindowTracking.lean#L33)
- [`CQL.TracksAllWindows.realTimeLimits_image_eq`](../../CQL/Math/APTInvariance.lean#L41)

### A.5.joint-tracking

Obligation · PDF 54 · TeX 2208–2215 · Proof 2219–2270

Almost surely the affine physical interpolation tracks the joint flow over every finite time window on the exact retained clock.

- [`CQL.Probability.ObjectiveSampling.jointAffineTracking`](../../CQL/Probability/JointApproximation.lean#L42)
- [`CQL.Probability.jointInterpolation_eq`](../../CQL/Probability/JointApproximation.lean#L31)
- [`CQL.TracksAllWindows`](../../CQL/Math/WindowTracking.lean#L29)

### A.5.chain-transitivity

Obligation · PDF 54 · TeX 2215–2217 · Proof 2219–2270

The sampled joint limit set admits internal chains with positive segment count, arbitrarily large minimum duration and arbitrarily small jumps.

- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.InternallyChainTransitive`](../../CQL/Math/WindowTracking.lean#L33)

### A.5.compact-connected

Obligation · PDF 54 · TeX 2215–2217 · Proof 2219–2270

The discrete cluster set is almost surely nonempty, compact and connected inside the relative joint domain.

- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)

### A.5.equality-invariance

Obligation · PDF 54 · TeX 2215–2217 · Proof 2219–2270

The image of the sampled cluster set equals that set for every nonnegative time on one probability-one event.

- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.TracksAllWindows.realTimeLimits_image_eq`](../../CQL/Math/APTInvariance.lean#L41)

## Extra.A.xy

Support · PDF 54 · TeX 2219–2229

The two pathwise increments of frequency and frequency times valuation use the identical reciprocal of total prior plus k plus one.

- [`CQL.learningStatistic_eq_rewardSum_div`](../../CQL/Core/HarmonicIdentities.lean#L127)
- [`CQL.learningStatistic_eq_mul`](../../CQL/Core/HarmonicIdentities.lean#L114)
- [`CQL.learningFrequency_sub`](../../CQL/Core/HarmonicIdentities.lean#L143)
- [`CQL.learningStatistic_sub`](../../CQL/Core/HarmonicIdentities.lean#L151)

## Extra.A.apt

Support · PDF 54 · TeX 2230–2270

The exact sufficient-coordinate recursion has centered innovations of bounded conditional energy, convergent weighted tails, compact localization and physical affine tracking.

- [`CQL.Probability.calendarEuler`](../../CQL/Probability/CalendarEuler.lean#L28)
- [`CQL.Probability.ObjectiveSampling.choiceInnovation_moments`](../../CQL/Probability/CalendarNoise.lean#L75)
- [`CQL.Probability.ObjectiveSampling.rewardInnovation_moments`](../../CQL/Probability/CalendarNoise.lean#L93)
- [`CQL.Probability.ObjectiveSampling.calendarEnergy_bound`](../../CQL/Probability/CalendarNoise.lean#L121)
- [`CQL.Probability.ObjectiveSampling.cumulativeInnovation_converges`](../../CQL/Probability/CalendarEuler.lean#L42)
- [`CQL.Probability.ObjectiveSampling.affineInnovation_tails`](../../CQL/Probability/CalendarEuler.lean#L62)
- [`CQL.Probability.ObjectiveSampling.compact_joint_path`](../../CQL/Probability/HarmonicInterpolation.lean#L82)
- [`CQL.Probability.ObjectiveSampling.sufficientAffineTracking`](../../CQL/Probability/SufficientApproximation.lean#L22)
- [`CQL.Probability.ObjectiveSampling.sufficientInterpolation_limits`](../../CQL/Probability/SufficientApproximation.lean#L47)
- [`CQL.Probability.ObjectiveSampling.jointAffineTracking`](../../CQL/Probability/JointApproximation.lean#L42)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.isJointTrajectoryOn_iff_toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L128)

## Corollary A.6

**Consequences and their scope** · `A.6`

PDF 54 · TeX 2272–2278 · Proof 2279–2291

Global joint stability transfers to harmonic convergence. On valuation convergence events the limit is an SVE and frequencies track its propensity.

- [`CQL.Probability.ObjectiveSampling.joint_converges_of_global_stability`](../../CQL/Probability/JointStabilityTransfer.lean#L26)
- [`CQL.Probability.ObjectiveSampling.eventCalibration`](../../CQL/Probability/CalendarCalibration.lean#L121)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Probability.CalibratedAt`](../../CQL/Probability/CalendarCalibration.lean#L44)

### A.6.global-transfer

Obligation · PDF 54 · TeX 2274–2275 · Proof 2279–2291

Global asymptotic stability for the joint field implies almost-sure convergence of the actual sampled joint process to that point.

- [`CQL.Probability.ObjectiveSampling.joint_converges_of_global_stability`](../../CQL/Probability/JointStabilityTransfer.lean#L26)

### A.6.frequency-limit

Obligation · PDF 54 · TeX 2275–2277 · Proof 2279–2291

Whenever the retained valuations converge, the historical frequencies converge almost surely on that event to the propensity of the limiting valuation.

- [`CQL.Probability.ObjectiveSampling.eventCalibration`](../../CQL/Probability/CalendarCalibration.lean#L121)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Probability.CalibratedAt`](../../CQL/Probability/CalendarCalibration.lean#L44)

### A.6.valuation-limit

Obligation · PDF 54 · TeX 2275–2276 · Proof 2279–2291

A path-dependent valuation limit satisfies the SVE equation almost surely on the event of convergence.

- [`CQL.Probability.ObjectiveSampling.eventCalibration`](../../CQL/Probability/CalendarCalibration.lean#L121)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Probability.CalibratedAt`](../../CQL/Probability/CalendarCalibration.lean#L44)

## Extra.A.conditional

Support · PDF 54–55 · TeX 2279–2291

The pathwise calibration theorem identifies both coordinates on convergence events. The joint cluster set is invariant with equality, including a singleton limit.

- [`CQL.Probability.ObjectiveSampling.eventCalibration`](../../CQL/Probability/CalendarCalibration.lean#L121)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Probability.CalibratedAt`](../../CQL/Probability/CalendarCalibration.lean#L44)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

## Proposition A.7

**Exact local correspondence** · `A.7`

PDF 55 · TeX 2295–2298 · Proof 2299–2319

Each normalized stationary valuation has exactly one joint lift. The relative Jacobian adds m−1 copies of −1 with algebraic multiplicity, preserving hyperbolicity and unstable count. At a hyperbolic root, local asymptotic stability in either system is equivalent to local exponential stability in both.

- [`CQL.normalizedDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L118)
- [`CQL.normalizedDrift_eq_zero_iff_exists_joint`](../../CQL/Dynamics/LocalCorrespondence.lean#L83)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)
- [`CQL.fderiv_normalizedDrift_eq_normalizedJacobian`](../../CQL/Dynamics/LocalCorrespondence.lean#L97)
- [`CQL.jointTangentJacobian_eq_fderiv`](../../CQL/Dynamics/LocalCorrespondence.lean#L158)
- [`CQL.fderiv_relativeJointDrift`](../../CQL/Dynamics/RelativeJointDynamics.lean#L92)
- [`CQL.jointTangentJacobian_charpoly`](../../CQL/Dynamics/LocalSpectrum.lean#L28)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)
- [`CQL.jointTangentJacobian_hyperbolicity_and_unstable_count`](../../CQL/Dynamics/LocalSpectrum.lean#L71)
- [`CQL.hyperbolicLinearization`](../../CQL/Dynamics/HyperbolicStability.lean#L22)
- [`CQL.localStabilityCorrespondence`](../../CQL/Dynamics/HyperbolicStability.lean#L33)

### A.7.equilibria

Obligation · PDF 55 · TeX 2297 · Proof 2299–2319

Both systems have exactly the SVE valuations at rest. The joint frequency is uniquely the corresponding propensity.

- [`CQL.normalizedDrift_eq_zero_iff_exists_joint`](../../CQL/Dynamics/LocalCorrespondence.lean#L83)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### A.7.hyperbolicity

Obligation · PDF 55 · TeX 2297 · Proof 2299–2319

At each equilibrium the two relative spectra agree on hyperbolicity and unstable dimension counting algebraic multiplicity.

- [`CQL.jointTangentJacobian_eq_fderiv`](../../CQL/Dynamics/LocalCorrespondence.lean#L158)
- [`CQL.jointTangentJacobian_hyperbolicity_and_unstable_count`](../../CQL/Dynamics/LocalSpectrum.lean#L71)

### A.7.local-stability

Obligation · PDF 55 · TeX 2297 · Proof 2299–2319

For each hyperbolic equilibrium, local asymptotic stability of each of the two systems separately is equivalent to local exponential stability of both on their physical domains. The general criterion is proved without an external hypothesis.

- [`CQL.hyperbolicLinearization`](../../CQL/Dynamics/HyperbolicStability.lean#L22)
- [`CQL.localStabilityCorrespondence`](../../CQL/Dynamics/HyperbolicStability.lean#L33)

### A.7.spectrum

Obligation · PDF 55 · TeX 2297 · Proof 2299–2319

The true relative joint derivative adds exactly m−1 copies of −1 to the normalized characteristic roots, including the case m=1.

- [`CQL.fderiv_normalizedDrift_eq_normalizedJacobian`](../../CQL/Dynamics/LocalCorrespondence.lean#L97)
- [`CQL.jointTangentJacobian_eq_fderiv`](../../CQL/Dynamics/LocalCorrespondence.lean#L158)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)
- [`CQL.jointTangentJacobian_charpoly`](../../CQL/Dynamics/LocalSpectrum.lean#L28)

## Proposition A.8

**Constant-target benchmarks** · `A.8`

PDF 55 · TeX 2321–2329 · Proof 2330–2355

Constant assessment gives unique globally asymptotically stable equilibria for both fields and almost-sure harmonic convergence in all four stated benchmarks.

- [`CQL.constantTarget_dynamics`](../../CQL/Dynamics/ConstantTargets.lean#L25)
- [`CQL.Probability.ObjectiveSampling.constantTarget`](../../CQL/Probability/ConstantTargetLearning.lean#L40)
- [`CQL.Probability.ConvergesTo`](../../CQL/Probability/ConstantTargetLearning.lean#L33)
- [`CQL.ObjectiveModel.assessment_of_finest`](../../CQL/Core/ObjectiveBenchmarks.lean#L69)
- [`CQL.ObjectiveModel.finest_stable`](../../CQL/Dynamics/ConstantTargets.lean#L90)
- [`CQL.Probability.finest_learning`](../../CQL/Probability/ConstantTargetLearning.lean#L102)
- [`CQL.assessment_of_full_availability`](../../CQL/Core/ConstantTarget.lean#L53)
- [`CQL.fullAvailability_stable`](../../CQL/Dynamics/ConstantTargets.lean#L75)
- [`CQL.Probability.ObjectiveSampling.fullAvailability`](../../CQL/Probability/ConstantTargetLearning.lean#L108)
- [`CQL.ObjectiveModel.assessment_of_homogeneous`](../../CQL/Core/ObjectiveBenchmarks.lean#L62)
- [`CQL.ObjectiveModel.reduced_incidence_mean_of_class_mean`](../../CQL/Core/ObjectiveBenchmarks.lean#L37)
- [`CQL.ObjectiveModel.homogeneous_stable`](../../CQL/Dynamics/ConstantTargets.lean#L102)
- [`CQL.Probability.ObjectiveSampling.homogeneous`](../../CQL/Probability/ConstantTargetLearning.lean#L113)
- [`CQL.logit_zero`](../../CQL/Core/Logit.lean#L83)
- [`CQL.assessment_zero`](../../CQL/Core/Assessment.lean#L120)
- [`CQL.pureExploration_stable`](../../CQL/Dynamics/ConstantTargets.lean#L61)
- [`CQL.Probability.ObjectiveSampling.pureExploration`](../../CQL/Probability/ConstantTargetLearning.lean#L95)

### A.8.constant-dynamics

Obligation · PDF 55 · TeX 2323–2325 · Proof 2330–2355

Constant assessment gives unique globally asymptotically stable stationary points c and the pair formed from c and its propensity.

- [`CQL.constantTarget_dynamics`](../../CQL/Dynamics/ConstantTargets.lean#L25)

### A.8.constant-learning

Obligation · PDF 55 · TeX 2325–2326 · Proof 2330–2355

The actual harmonic process converges almost surely to the constant target and its logit propensity.

- [`CQL.Probability.ObjectiveSampling.constantTarget`](../../CQL/Probability/ConstantTargetLearning.lean#L40)
- [`CQL.Probability.ConvergesTo`](../../CQL/Probability/ConstantTargetLearning.lean#L33)

### A.8.finest-partition

Obligation · PDF 55 · TeX 2327–2328 · Proof 2330–2355

With an injective partition map each active class recovers its single alternative mean under both fields and harmonic learning.

- [`CQL.ObjectiveModel.assessment_of_finest`](../../CQL/Core/ObjectiveBenchmarks.lean#L69)
- [`CQL.ObjectiveModel.finest_stable`](../../CQL/Dynamics/ConstantTargets.lean#L90)
- [`CQL.Probability.finest_learning`](../../CQL/Probability/ConstantTargetLearning.lean#L102)

### A.8.full-availability

Obligation · PDF 55 · TeX 2327–2328 · Proof 2330–2355

Grand class menu mass one makes its incidence payoff vector the common target for both fields and harmonic learning.

- [`CQL.assessment_of_full_availability`](../../CQL/Core/ConstantTarget.lean#L53)
- [`CQL.fullAvailability_stable`](../../CQL/Dynamics/ConstantTargets.lean#L75)
- [`CQL.Probability.ObjectiveSampling.fullAvailability`](../../CQL/Probability/ConstantTargetLearning.lean#L108)

### A.8.homogeneous

Obligation · PDF 55 · TeX 2327–2328 · Proof 2330–2355

Equal alternative means within each class suffice for the deterministic and stochastic conclusions, allowing different reward laws.

- [`CQL.ObjectiveModel.assessment_of_homogeneous`](../../CQL/Core/ObjectiveBenchmarks.lean#L62)
- [`CQL.ObjectiveModel.reduced_incidence_mean_of_class_mean`](../../CQL/Core/ObjectiveBenchmarks.lean#L37)
- [`CQL.ObjectiveModel.homogeneous_stable`](../../CQL/Dynamics/ConstantTargets.lean#L102)
- [`CQL.Probability.ObjectiveSampling.homogeneous`](../../CQL/Probability/ConstantTargetLearning.lean#L113)

### A.8.pure-exploration

Obligation · PDF 55 · TeX 2327–2328 · Proof 2330–2355

At zero sensitivity the constant target weights each supported incidence by menu mass divided by menu size. Both fields and harmonic learning converge.

- [`CQL.logit_zero`](../../CQL/Core/Logit.lean#L83)
- [`CQL.assessment_zero`](../../CQL/Core/Assessment.lean#L120)
- [`CQL.pureExploration_stable`](../../CQL/Dynamics/ConstantTargets.lean#L61)
- [`CQL.Probability.ObjectiveSampling.pureExploration`](../../CQL/Probability/ConstantTargetLearning.lean#L95)

## Extra.A.constant

Argument step · PDF 55 · TeX 2330–2355

The weighted residual has derivative minus itself. Both explicit solutions, local exponential stability and all four target formulas hold unconditionally.

- [`CQL.IsJointTrajectoryOn.toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L114)
- [`CQL.IsSufficientTrajectoryOn.hasDerivWithinAt_sub_const_mul`](../../CQL/Core/ConstantTarget.lean#L38)
- [`CQL.IsNormalizedTrajectoryOn.constantTarget_formula`](../../CQL/Dynamics/ConstantTargetFormulas.lean#L37)
- [`CQL.IsJointTrajectoryOn.constantTarget_formula`](../../CQL/Dynamics/ConstantTargetFormulas.lean#L61)
- [`CQL.normalized_constantTarget_localExponential`](../../CQL/Dynamics/ConstantTargetStability.lean#L41)
- [`CQL.joint_constantTarget_localExponential`](../../CQL/Dynamics/ConstantTargetStability.lean#L50)
- [`CQL.constantTarget_dynamics`](../../CQL/Dynamics/ConstantTargets.lean#L25)
- [`CQL.Probability.ObjectiveSampling.constantTarget`](../../CQL/Probability/ConstantTargetLearning.lean#L40)
- [`CQL.Probability.ConvergesTo`](../../CQL/Probability/ConstantTargetLearning.lean#L33)
- [`CQL.ObjectiveModel.assessment_of_finest`](../../CQL/Core/ObjectiveBenchmarks.lean#L69)
- [`CQL.ObjectiveModel.finest_stable`](../../CQL/Dynamics/ConstantTargets.lean#L90)
- [`CQL.Probability.finest_learning`](../../CQL/Probability/ConstantTargetLearning.lean#L102)
- [`CQL.assessment_of_full_availability`](../../CQL/Core/ConstantTarget.lean#L53)
- [`CQL.fullAvailability_stable`](../../CQL/Dynamics/ConstantTargets.lean#L75)
- [`CQL.Probability.ObjectiveSampling.fullAvailability`](../../CQL/Probability/ConstantTargetLearning.lean#L108)
- [`CQL.ObjectiveModel.assessment_of_homogeneous`](../../CQL/Core/ObjectiveBenchmarks.lean#L62)
- [`CQL.ObjectiveModel.reduced_incidence_mean_of_class_mean`](../../CQL/Core/ObjectiveBenchmarks.lean#L37)
- [`CQL.ObjectiveModel.homogeneous_stable`](../../CQL/Dynamics/ConstantTargets.lean#L102)
- [`CQL.Probability.ObjectiveSampling.homogeneous`](../../CQL/Probability/ConstantTargetLearning.lean#L113)
- [`CQL.logit_zero`](../../CQL/Core/Logit.lean#L83)
- [`CQL.assessment_zero`](../../CQL/Core/Assessment.lean#L120)
- [`CQL.pureExploration_stable`](../../CQL/Dynamics/ConstantTargets.lean#L61)
- [`CQL.Probability.ObjectiveSampling.pureExploration`](../../CQL/Probability/ConstantTargetLearning.lean#L95)

## Extra.A.ipw

Context · PDF 55–56 · TeX 2357–2386

The observable update uses the pre-choice floored estimate, updates every estimate, and preserves the relative interior. Exact gains (A.13), fast adjustment, the vanishing floor and the unique globally attracting frozen propensity are covered.

- [`CQL.Probability.IPW.estimate_step`](../../CQL/Probability/IPWSampling.lean#L43)
- [`CQL.Probability.IPW.value_step`](../../CQL/Probability/IPWSampling.lean#L48)
- [`CQL.Probability.IPW.weight_bounds`](../../CQL/Probability/IPWSampling.lean#L60)
- [`CQL.Probability.IPW.history_measurable`](../../CQL/Probability/IPWSampling.lean#L91)
- [`CQL.Probability.IPW.interior`](../../CQL/Probability/IPWPath.lean#L29)
- [`CQL.Probability.IPW.cutoff_decreasing`](../../CQL/Probability/IPWFrozen.lean#L22)
- [`CQL.Probability.IPW.cutoff_zero`](../../CQL/Probability/IPWGains.lean#L76)
- [`CQL.Probability.IPW.slow_fast`](../../CQL/Probability/IPWGains.lean#L87)
- [`CQL.Probability.IPW.Sampling.physicalStepLaw`](../../CQL/Probability/IPWSampling.lean#L176)
- [`CQL.Probability.IPW.Sampling.observedStepLaw`](../../CQL/Probability/IPWSampling.lean#L221)
- [`CQL.Probability.IPW.Sampling.conditionalMeans`](../../CQL/Probability/IPWCalendar.lean#L113)
- [`CQL.Probability.IPW.frozen_exists`](../../CQL/Probability/IPWFrozen.lean#L37)
- [`CQL.Probability.IPW.frozen_unique`](../../CQL/Probability/IPWFrozen.lean#L33)
- [`CQL.Probability.IPW.frozen_attraction`](../../CQL/Probability/IPWFrozen.lean#L64)
- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)

## Proposition A.9

**Learning the normalizing propensities** · `A.9`

PDF 56 · TeX 2388–2402 · Proof 2403–2467

The four conclusions of Proposition A.9 hold together almost surely under the physical sampling and second-moment laws, for every fixed finite sensitivity, finite initial scores and strictly positive probability estimate on retained classes.

- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)

### A.9.ipw-boundedness

Obligation · PDF 56 · TeX 2390–2397 · Proof 2403–2467

A finite random bound covers all dates of the raw valuation and its retained restriction. Only the primitive second moments and the fixed finite family of means are used for rewards.

- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)
- [`CQL.Probability.IPW.Sampling.good`](../../CQL/Probability/IPWPath.lean#L65)
- [`CQL.Probability.IPW.Good.bounded_tracking`](../../CQL/Probability/IPWPath.lean#L77)
- [`CQL.Probability.IPW.corrected`](../../CQL/Probability/IPWBounds.lean#L24)

### A.9.ipw-tracking

Obligation · PDF 56 · TeX 2390–2397 · Proof 2403–2467

On one event each retained estimate tracks the current aggregate logit propensity. Neither the policy nor the valuation is assumed to converge.

- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)
- [`CQL.Probability.IPW.Sampling.preMenu_series`](../../CQL/Probability/IPWCalendar.lean#L165)
- [`CQL.Probability.IPW.Good.bounded_tracking`](../../CQL/Probability/IPWPath.lean#L77)
- [`CQL.Probability.IPW.fast_tracking`](../../CQL/Probability/IPWTracking.lean#L28)
- [`CQL.Probability.IPW.track`](../../CQL/Probability/IPWAverage.lean#L58)

### A.9.ipw-floor

Obligation · PDF 56 · TeX 2398 · Proof 2403–2467

Almost surely one finite random date suffices for every later period and every active class. Each estimate then strictly exceeds the floor and equals the denominator.

- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)
- [`CQL.Probability.IPW.Good.eventual_floor`](../../CQL/Probability/IPWPath.lean#L102)
- [`CQL.Probability.IPW.floor_inactive`](../../CQL/Probability/IPWTracking.lean#L65)

### A.9.normalized-tracking

Obligation · PDF 56 · TeX 2399–2401 · Proof 2403–2467

The true affine valuation path on the clock summing 1/(j+2) tracks the normalized flow from its current point, uniformly over each bounded forward window at arbitrary late real starts, almost surely.

- [`CQL.Probability.IPW.Sampling.learn`](../../CQL/Probability/EstimatedPropensities.lean#L37)
- [`CQL.Probability.IPW.Good.tracks`](../../CQL/Probability/EstimatedPropensities.lean#L26)
- [`CQL.Probability.IPW.normalized_tracking`](../../CQL/Probability/IPWAffine.lean#L48)
- [`CQL.Probability.IPW.Sampling.conditional_increment`](../../CQL/Probability/IPWConditional.lean#L63)
- [`CQL.Probability.IPW.Good.error_zero`](../../CQL/Probability/IPWDrift.lean#L62)
- [`CQL.Probability.IPW.Good.noise_limit`](../../CQL/Probability/IPWDrift.lean#L79)

## Proposition A.10

**Attainability and stochastic selection of SVE** · `A.10`

PDF 57 · TeX 2473–2480 · Proof 2481–2672

For every fixed finite sensitivity and admissible prior, each relative joint equilibrium neighborhood has positive occupation probability at some deterministic date past any cutoff. Every locally asymptotically stable joint equilibrium has positive capture probability. A single null event covers valuation convergence to any unstable SVE.

- [`CQL.Avoidance.attainment_and_selection`](../../CQL/Avoidance/Avoidance.lean#L26)
- [`CQL.Probability.ObjectiveSampling.late_joint_entry_within`](../../CQL/Probability/LateEntry.lean#L120)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)
- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)

### A.10.stable-capture

Obligation · PDF 57 · TeX 2475–2479 · Proof 2481–2672

Every locally asymptotically stable joint equilibrium is the limit with positive probability. Conditional convergence probability is at least one half almost surely on sufficiently late near-entry histories.

- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Probability.ObjectiveSampling.joint_capture_half`](../../CQL/Probability/StableSelection.lean#L54)
- [`CQL.Probability.ObjectiveSampling.joint_capture_conditional`](../../CQL/Probability/StableSelection.lean#L106)
- [`CQL.Probability.ObjectiveSampling.measurableSet_joint_limit`](../../CQL/Probability/StableSelection.lean#L45)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### A.10.attainability

Obligation · PDF 57 · TeX 2475–2477 · Proof 2481–2672

For any neighborhood of any joint equilibrium, including relative neighborhoods, and any prescribed date, some strictly later deterministic date gives positive entry probability for the physical process.

- [`CQL.Probability.ObjectiveSampling.late_joint_entry_event`](../../CQL/Probability/LateEntry.lean#L76)
- [`CQL.Probability.ObjectiveSampling.late_joint_entry`](../../CQL/Probability/LateEntry.lean#L109)
- [`CQL.Probability.ObjectiveSampling.late_joint_entry_within`](../../CQL/Probability/LateEntry.lean#L120)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### A.10.unstable-avoidance

Obligation · PDF 57 · TeX 2479 · Proof 2481–2672

At fixed sensitivity and prior, convergence of valuations to any SVE with a strictly positive real part among the roots of Dg−I is null. Other roots may be neutral or defective. Deterministic rewards are included.

- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)
- [`CQL.Avoidance.avoids_all`](../../CQL/Avoidance/FiniteUnion.lean#L31)
- [`CQL.Avoidance.expanding`](../../CQL/Avoidance/FiniteUnion.lean#L24)

## Extra.A.attain

Argument step · PDF 57–58 · TeX 2482–2551

Finite supported physical words with reward intervals have positive adaptive probability. Empirical multiplicities dilute the prior and yield positive entry at an arbitrarily late deterministic date.

- [`CQL.Probability.RewardMoments.profile_mem_entryHull`](../../CQL/Probability/EntryHull.lean#L117)
- [`CQL.Probability.exists_empirical_word`](../../CQL/Probability/EmpiricalWords.lean#L70)
- [`CQL.Probability.sufficient_eq_entry_average`](../../CQL/Probability/EntryAverages.lean#L28)
- [`CQL.Probability.exists_entry_word`](../../CQL/Probability/EntryAverages.lean#L59)
- [`CQL.Probability.ObjectiveSampling.finite_word_pos`](../../CQL/Probability/SupportedWords.lean#L80)
- [`CQL.Probability.ObjectiveSampling.late_joint_entry_event`](../../CQL/Probability/LateEntry.lean#L76)

## Extra.A.variation

Support · PDF 58 · TeX 2553–2583

At fixed finite sensitivity the retained physical recursion has a pre-menu centered innovation with a deterministic uniform conditional second-moment and vanishing square-tail bound. At each linearly unstable SVE the supported mean contrasts span the full expanding generalized subspace after spectral projection. The projected observation covariance dominates the positive definite projected conditional-mean covariance, including for deterministic rewards and in the presence of neutral roots.

- [`CQL.ExpandingVariation.physical`](../../CQL/ExpandingVariation/Application.lean#L60)
- [`CQL.ExpandingVariation.recursion`](../../CQL/ExpandingVariation/Moments.lean#L45)
- [`CQL.ExpandingVariation.conditional_law`](../../CQL/ExpandingVariation/Application.lean#L42)
- [`CQL.ExpandingVariation.frozen_law`](../../CQL/ExpandingVariation/Covariance.lean#L19)
- [`CQL.ExpandingVariation.probability`](../../CQL/ExpandingVariation/Comparison.lean#L61)
- [`CQL.ExpandingVariation.conditional_moments`](../../CQL/ExpandingVariation/Comparison.lean#L66)
- [`CQL.ExpandingVariation.bounded`](../../CQL/ExpandingVariation/Moments.lean#L18)
- [`CQL.ExpandingVariation.uniform_tails`](../../CQL/ExpandingVariation/Tail.lean#L49)
- [`CQL.ExpandingVariation.unit_mass`](../../CQL/ExpandingVariation/Center.lean#L31)
- [`CQL.ExpandingVariation.weight_pos`](../../CQL/ExpandingVariation/Expansion.lean#L49)
- [`CQL.ExpandingVariation.weighted`](../../CQL/ExpandingVariation/Center.lean#L37)
- [`CQL.ExpandingVariation.derivative_range`](../../CQL/ExpandingVariation/Application.lean#L15)
- [`CQL.ExpandingVariation.quotient`](../../CQL/ExpandingVariation/Span.lean#L56)
- [`CQL.ExpandingVariation.root_positive`](../../CQL/ExpandingVariation/Factors.lean#L69)
- [`CQL.ExpandingVariation.root_remaining`](../../CQL/ExpandingVariation/Factors.lean#L72)
- [`CQL.ExpandingVariation.complementary`](../../CQL/ExpandingVariation/Splitting.lean#L61)
- [`CQL.ExpandingVariation.fix`](../../CQL/ExpandingVariation/Projector.lean#L22)
- [`CQL.ExpandingVariation.vanish`](../../CQL/ExpandingVariation/Projector.lean#L25)
- [`CQL.ExpandingVariation.commutes`](../../CQL/ExpandingVariation/Projector.lean#L35)
- [`CQL.ExpandingVariation.centered`](../../CQL/ExpandingVariation/Center.lean#L43)
- [`CQL.ExpandingVariation.frozen_center`](../../CQL/ExpandingVariation/Covariance.lean#L42)
- [`CQL.ExpandingVariation.covariance`](../../CQL/ExpandingVariation/Covariance.lean#L57)

## Extra.A.escape

Support · PDF 58–60 · TeX 2585–2669

At each specified expanding SVE of the retained physical model, the graph, conditional variation, stopped estimates and uniform positive exit bound yield null residence and exclude both sufficient-state and valuation convergence under finite second moments. The finite union is separate.

- [`CQL.TransverseEscape.stationary_chart`](../../CQL/TransverseEscape/Stationary.lean#L48)
- [`CQL.TransverseEscape.affine_graph`](../../CQL/TransverseEscape/Flow.lean#L30)
- [`CQL.TransverseEscape.Chart.flow_invariant`](../../CQL/TransverseEscape/Flow.lean#L51)
- [`CQL.TransverseEscape.exists_fast_lyapunov_matrix_one`](../../CQL/TransverseEscape/Lyapunov.lean#L277)
- [`CQL.TransverseEscape.continuous_covarianceEntry`](../../CQL/TransverseEscape/Covariance.lean#L59)
- [`CQL.TransverseEscape.physical_covariance`](../../CQL/TransverseEscape/PhysicalCovariance.lean#L138)
- [`CQL.TransverseEscape.physical_variation`](../../CQL/TransverseEscape/Variation.lean#L56)
- [`CQL.TransverseEscape.physical_truncation`](../../CQL/TransverseEscape/Truncation.lean#L33)
- [`CQL.TransverseEscape.stopped_moments`](../../CQL/TransverseEscape/StoppedMoments.lean#L41)
- [`CQL.TransverseEscape.stopped_recursion`](../../CQL/TransverseEscape/StoppedMoments.lean#L27)
- [`CQL.TransverseEscape.Chart.error_total`](../../CQL/TransverseEscape/Remainder.lean#L52)
- [`CQL.TransverseEscape.Rates.discounted_witness`](../../CQL/TransverseEscape/DoubledDate.lean#L45)
- [`CQL.TransverseEscape.DiscountedLimit.smallBall_on_entry`](../../CQL/TransverseEscape/DoubledDate.lean#L62)
- [`CQL.TransverseEscape.weighted_no_exit`](../../CQL/TransverseEscape/Weighted.lean#L48)
- [`CQL.TransverseEscape.Chart.weighted_error_total`](../../CQL/TransverseEscape/Weighted.lean#L104)
- [`CQL.TransverseEscape.positive_exit`](../../CQL/TransverseEscape/PhysicalExit.lean#L82)
- [`CQL.TransverseEscape.remains_null_of_exit`](../../CQL/TransverseEscape/Residence.lean#L70)
- [`CQL.TransverseEscape.physical_not_tendsto_of_positiveExit`](../../CQL/TransverseEscape/Residence.lean#L123)
- [`CQL.TransverseEscape.frequency_tendsto_of_retained`](../../CQL/TransverseEscape/Residence.lean#L135)
- [`CQL.TransverseEscape.retained_not_tendsto_of_positiveExit`](../../CQL/TransverseEscape/Residence.lean#L166)

## Extra.A.union

Argument step · PDF 60 · TeX 2670–2671

Fixed-sensitivity finiteness applies even at exceptional sensitivities. The finite intersection of full-measure events excludes every unstable valuation limit simultaneously.

- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)
- [`CQL.Avoidance.avoid_fixed`](../../CQL/Avoidance/ObservationLimit.lean#L44)
- [`CQL.Avoidance.avoids_all`](../../CQL/Avoidance/FiniteUnion.lean#L31)
- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)

## Proposition A.11

**Vanishing bonuses in the update** · `A.11`

PDF 60 · TeX 2676–2684 · Proof 2685–2699

For each fixed finite sensitivity, real initial vector and positive real prior, bounded values, positive lower frequencies and unchanged joint tracking hold together almost surely under pre-menu measurable bonuses vanishing almost surely. Both observed and physical histories are covered.

- [`CQL.Probability.VanishingBonuses.Sampling.vanishingBonuses`](../../CQL/Probability/VanishingBonuses.lean#L119)
- [`CQL.Probability.VanishingBonuses.Sampling.observedVanishingBonuses`](../../CQL/Probability/VanishingBonuses.lean#L147)

### A.11.bounded-values

Obligation · PDF 60 · TeX 2678–2683 · Proof 2685–2699

A path-dependent finite bound holds for every date almost surely with only the primitive reward second moments. Bonuses require no moment bound. The visit estimate allows finitely many visits before continued sampling is deduced.

- [`CQL.Probability.VanishingBonuses.Sampling.bounded`](../../CQL/Probability/BonusBounds.lean#L112)
- [`CQL.Probability.VanishingBonuses.Sampling.boundedSampling`](../../CQL/Probability/BonusBounds.lean#L135)

### A.11.joint-tracking

Obligation · PDF 60 · TeX 2681–2683 · Proof 2685–2699

The affine joint valuation and frequency path on the retained harmonic clock tracks the same unperturbed joint flow almost surely from arbitrary late real times, uniformly on every fixed positive real window. The bonus need not be summable with harmonic weights.

- [`CQL.Probability.VanishingBonuses.Sampling.vanishingBonuses`](../../CQL/Probability/VanishingBonuses.lean#L119)
- [`CQL.Probability.VanishingBonuses.Sampling.observedVanishingBonuses`](../../CQL/Probability/VanishingBonuses.lean#L147)
- [`CQL.Probability.VanishingBonuses.jointTracking`](../../CQL/Probability/BonusTracking.lean#L28)

### A.11.positive-frequencies

Obligation · PDF 60 · TeX 2681–2683 · Proof 2685–2699

The liminf of the minimum prior-adjusted frequency across all positive-availability classes is strictly positive almost surely under the bonus-adjusted valuation rule. Only retained prior mass enters the denominator.

- [`CQL.Probability.VanishingBonuses.Sampling.boundedSampling`](../../CQL/Probability/BonusBounds.lean#L135)
- [`CQL.Probability.VanishingBonuses.Sampling.observedVanishingBonuses`](../../CQL/Probability/VanishingBonuses.lean#L147)
