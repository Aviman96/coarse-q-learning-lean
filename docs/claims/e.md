# Appendix E

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

9 named statements · 85 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Theorem E.1](#theorem-e1) · [Theorem E.2](#theorem-e2) · [Corollary E.3](#corollary-e3) · [Proposition E.4](#proposition-e4) · [Proposition E.5](#proposition-e5) · [Lemma E.6](#lemma-e6) · [Proposition E.7](#proposition-e7) · [Proposition E.8](#proposition-e8) · [Corollary E.9](#corollary-e9)

## Setup.E

Context · PDF 91 · TeX 5145–5168

The five alternatives implement the three equal-mass menus and all five specified means with a single representative per incidence. The harmonic update uses the observed reward, positive prior counts and current logit probabilities at fixed finite sensitivity. The maintained sampling and reward hypotheses permit deterministic laws.

- [`CQL.Cycling.Objective.class_images`](../../CQL/Examples/CyclingObjective.lean#L37)
- [`CQL.Cycling.Objective.representatives_table`](../../CQL/Examples/CyclingObjective.lean#L41)
- [`CQL.Cycling.Objective.all_active`](../../CQL/Examples/CyclingObjective.lean#L94)
- [`CQL.Cycling.Objective.fiber_mass0`](../../CQL/Examples/CyclingObjective.lean#L145)
- [`CQL.Cycling.Objective.reduced_mass_eq`](../../CQL/Examples/CyclingObjective.lean#L175)
- [`CQL.Cycling.Objective.reduced_payoff_eq`](../../CQL/Examples/CyclingObjective.lean#L188)
- [`CQL.Cycling.Robust.centeredTable_relabel`](../../CQL/Probability/CenteredNonconvergence.lean#L98)
- [`CQL.Cycling.payoff_table`](../../CQL/Examples/Cycling.lean#L62)
- [`CQL.Cycling.Objective.rewardLaw_moments`](../../CQL/Examples/CyclingObjective.lean#L78)
- [`CQL.Cycling.Objective.base_secondMoment_bound`](../../CQL/Examples/CyclingObjective.lean#L83)
- [`CQL.Cycling.logit_rows`](../../CQL/Examples/Cycling.lean#L88)
- [`CQL.learningValuation_succ`](../../CQL/Core/HarmonicIdentities.lean#L67)
- [`CQL.Probability.ObjectiveSampling.selectedRewardMoments`](../../CQL/Probability/SelectedRewardMoments.lean#L72)

## Theorem E.1

**Exact construction** · `E.1`

PDF 91–92 · TeX 5170–5179 · Proof 5183–5352

All five parts for the exact three-menu construction. Unique zero equilibrium and frequencies at all finite β ≥ 0, invariant exponentially attracting affine plane, planar source and relative saddle spectrum above 8, periodic limits for every nonstationary plane trajectory and every full trajectory outside the equilibrium stable set above 8, supercritical Hopf at 8 with full attraction on the right, and all of (v) including positive capture of that same cycle.

- [`CQL.Capture.exact_construction`](../../CQL/CycleCapture/Example.lean#L63)
- [`CQL.Cycling.exists_unique_forward_attracting_plane`](../../CQL/Examples/CyclingForward.lean#L23)
- [`CQL.Cycling.planar_source_exit`](../../CQL/Examples/CyclingRepeller.lean#L146)
- [`CQL.Cycling.sufficient_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L91)
- [`CQL.Cycling.relative_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L78)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient_nonstationary`](../../CQL/PlaneCycle/Planar.lean#L57)
- [`CQL.Cycling.Robust.centered_off_stable`](../../CQL/JointCycle/Centered.lean#L21)
- [`CQL.Cycling.Robust.stable_iff`](../../CQL/JointCycle/Forward.lean#L25)
- [`CQL.Cycling.Monodromy.hopf_multipliers`](../../CQL/Monodromy/Result.lean#L27)
- [`CQL.Cycling.Robust.centered_stochastic`](../../CQL/StochasticCycle/Centered.lean#L24)
- [`CQL.Capture.centered_capture`](../../CQL/CycleCapture/Example.lean#L42)

### E.1.frequencies

Obligation · PDF 91 · TeX 5173 · Proof 5183–5352

At the unique centered SVE the actual propensity vector is (1/6,1/3,1/2) for every finite β≥0.

- [`CQL.Cycling.base_equilibrium`](../../CQL/Examples/CyclingUniqueness.lean#L249)

### E.1.item1

Printed part · PDF 91 · TeX 5173 · Proof 5183–5352

At every finite β≥0 the centered tree has precisely the zero SVE with the displayed equilibrium frequencies.

- [`CQL.Cycling.base_equilibrium`](../../CQL/Examples/CyclingUniqueness.lean#L249)

### E.1.unique

Obligation · PDF 91 · TeX 5173 · Proof 5183–5352

The equal-mass AB, BC, C tree has exactly the zero SVE even at β=0.

- [`CQL.Cycling.base_equilibrium`](../../CQL/Examples/CyclingUniqueness.lean#L249)
- [`CQL.Cycling.isSVE_iff_zero`](../../CQL/Examples/CyclingUniqueness.lean#L219)

### E.1.attracting-plane

Obligation · PDF 91 · TeX 5174 · Proof 5183–5352

The affine plane in sufficient statistics is invariant and attracts every admissible forward solution exponentially in the original time.

- [`CQL.Cycling.exists_unique_forward_attracting_plane`](../../CQL/Examples/CyclingForward.lean#L23)
- [`CQL.isJointTrajectoryOn_iff_toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L128)
- [`CQL.Cycling.errors_decay`](../../CQL/Examples/CyclingPlane.lean#L168)
- [`CQL.Cycling.infDist_plane_le`](../../CQL/Examples/CyclingPlane.lean#L202)

### E.1.item2

Printed part · PDF 91 · TeX 5174 · Proof 5183–5352

The joint field has the attracting plane for all finite β≥0. For β&gt;8 the planar source contributes two unstable roots and the other three roots equal −1.

- [`CQL.Cycling.exists_unique_forward_attracting_plane`](../../CQL/Examples/CyclingForward.lean#L23)
- [`CQL.isJointTrajectoryOn_iff_toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L128)
- [`CQL.Cycling.above_eight`](../../CQL/Examples/CyclingJointSpectrum.lean#L103)
- [`CQL.Cycling.planar_repeller`](../../CQL/Examples/CyclingRepeller.lean#L109)
- [`CQL.Cycling.planar_source_exit`](../../CQL/Examples/CyclingRepeller.lean#L146)
- [`CQL.Cycling.sufficient_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L91)
- [`CQL.Cycling.actual_planar_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L96)
- [`CQL.Cycling.relative_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L78)
- [`CQL.Cycling.root_real_parts`](../../CQL/Examples/CyclingJointSpectrum.lean#L100)

### E.1.source-spectrum

Obligation · PDF 91 · TeX 5174 · Proof 5183–5352

For β&gt;8 both actual planar roots have positive real part, and the relative joint characteristic multiset adds exactly three copies of −1.

- [`CQL.Cycling.above_eight`](../../CQL/Examples/CyclingJointSpectrum.lean#L103)
- [`CQL.Cycling.planar_repeller`](../../CQL/Examples/CyclingRepeller.lean#L109)
- [`CQL.Cycling.planar_source_exit`](../../CQL/Examples/CyclingRepeller.lean#L146)
- [`CQL.Cycling.sufficient_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L91)
- [`CQL.Cycling.actual_planar_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L96)
- [`CQL.Cycling.relative_joint_roots`](../../CQL/Examples/CyclingJointSpectrum.lean#L78)
- [`CQL.Cycling.root_real_parts`](../../CQL/Examples/CyclingJointSpectrum.lean#L100)

### E.1.full-limit

Obligation · PDF 91–92 · TeX 5175 · Proof 5183–5352

For every finite β &gt; 8, all centered joint trajectories outside the global stable set have a single nonconstant periodic omega-limit, in both valuation-frequency and sufficient-statistic coordinates.

- [`CQL.Cycling.Robust.centered_off_stable`](../../CQL/JointCycle/Centered.lean#L21)
- [`CQL.Cycling.Robust.stable_iff`](../../CQL/JointCycle/Forward.lean#L25)
- [`CQL.Cycling.Robust.statistic_stable_iff`](../../CQL/JointCycle/Sufficient.lean#L27)

### E.1.item3

Printed part · PDF 91–92 · TeX 5175 · Proof 5183–5352

At every finite β &gt; 8 the centered conclusion covers every nonstationary trajectory on the feasible affine plane, including starts outside the open square, and every full trajectory outside the equilibrium’s global stable set.

- [`CQL.Cycling.Robust.centered_full_cycle`](../../CQL/JointCycle/Assembled.lean#L69)
- [`CQL.Cycling.Robust.centered_off_stable`](../../CQL/JointCycle/Centered.lean#L21)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient_nonstationary`](../../CQL/PlaneCycle/Planar.lean#L57)
- [`CQL.Cycling.Robust.PlanarCycle.joint`](../../CQL/PlaneCycle/Joint.lean#L44)

### E.1.planar-limit

Obligation · PDF 91–92 · TeX 5175 · Proof 5183–5352

At every finite β &gt; 8, each nonstationary solution on the centered feasible invariant plane has as its entire real-time omega-limit the range of one nonconstant periodic solution. The result holds in filtered, sufficient and joint coordinates, including admissible starts outside the open square.

- [`CQL.Cycling.Robust.centered_planar_cycle`](../../CQL/PlaneCycle/Transport.lean#L50)
- [`CQL.Cycling.Robust.Θ.reduced_forward`](../../CQL/PlaneCycle/Planar.lean#L22)
- [`CQL.Cycling.Robust.PlanarCycle.nonstationary`](../../CQL/PlaneCycle/Planar.lean#L50)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient_nonstationary`](../../CQL/PlaneCycle/Planar.lean#L57)
- [`CQL.Cycling.Robust.PlanarCycle.joint`](../../CQL/PlaneCycle/Joint.lean#L44)

### E.1.hopf

Obligation · PDF 92 · TeX 5176 · Proof 5183–5352

The centered planar field has a supercritical Hopf bifurcation at β = 8. The pair crosses with speed 1/8, the physical cubic coefficient is −97/27, and the unique local attracting cycle on the right shrinks uniformly in phase. A common ball excludes small cycles on the left and at the threshold.

- [`CQL.Cycling.Hopf.supercritical_hopf`](../../CQL/Hopf/Result.lean#L42)
- [`CQL.Cycling.Hopf.planar_hopf`](../../CQL/Hopf/Outcome.lean#L103)

### E.1.hopf-attraction

Obligation · PDF 92 · TeX 5176 · Proof 5183–5352

For every β in one open interval immediately above 8, the physical planar cycle has a transverse first-return derivative in (0,1). Its lifts attract from relative neighborhoods in both full joint charts. At each fixed β the attraction is uniform over all forward solutions starting in the corresponding compact invariant neighborhood.

- [`CQL.Cycling.Hopf.hopf_attraction`](../../CQL/Hopf/Outcome.lean#L78)
- [`CQL.Cycling.Hopf.emerging_cycles`](../../CQL/Hopf/Outcome.lean#L93)

### E.1.item4

Printed part · PDF 92 · TeX 5176 · Proof 5183–5352

The supercritical bifurcation and full-system attraction hold for the same emerging hyperbolic planar cycle. The physical period tends to 2π/√3 and the squared radius divided by β−8 tends uniformly to 27/776. This decision covers the deterministic printed item (iv) only.

- [`CQL.Cycling.Hopf.supercritical_hopf`](../../CQL/Hopf/Result.lean#L42)
- [`CQL.Cycling.Hopf.hopf_attraction`](../../CQL/Hopf/Outcome.lean#L78)

### E.1.hopf-capture

Obligation · PDF 92 · TeX 5177 · Proof 5183–5352

For all β in a right neighborhood of 8 the same attracting Hopf orbit chosen in (iv) before sampling has strictly positive probability of being the exact sufficient limit set for every admissible reward law, real valuation vector and positive prior.

- [`CQL.Capture.captured_hopf`](../../CQL/CycleCapture/Example.lean#L58)
- [`CQL.Capture.centered_capture`](../../CQL/CycleCapture/Example.lean#L42)
- [`CQL.Capture.exact_capture`](../../CQL/CycleCapture/Capture.lean#L47)

### E.1.item5

Printed part · PDF 92 · TeX 5177 · Proof 5183–5352

For each fixed β &gt; 8, every allowed law and prior yields almost surely one nonconstant periodic orbit as the sufficient limit set and no valuation or current menu-choice vector limit. For β just above 8 the specified attracting Hopf cycle has positive capture probability.

- [`CQL.Cycling.Robust.centered_stochastic`](../../CQL/StochasticCycle/Centered.lean#L24)
- [`CQL.Capture.captured_hopf`](../../CQL/CycleCapture/Example.lean#L58)
- [`CQL.Capture.centered_capture`](../../CQL/CycleCapture/Example.lean#L42)

### E.1.nonconvergence

Obligation · PDF 92 · TeX 5177 · Proof 5183–5352

At the centered table for each finite β &gt; 8, each admissible law including deterministic rewards, every finite initial valuation and all strictly positive real prior counts, neither the valuation vector nor the current supported menu-choice profile converges on one probability-one event. The marginal propensity vector also fails to converge. No periodicity premise is used.

- [`CQL.Cycling.Robust.centered_observables`](../../CQL/Probability/CenteredNonconvergence.lean#L113)
- [`CQL.Cycling.Robust.centeredTable_relabel`](../../CQL/Probability/CenteredNonconvergence.lean#L98)
- [`CQL.Cycling.Robust.centeredTable_variation`](../../CQL/Probability/CenteredNonconvergence.lean#L79)
- [`CQL.Cycling.Robust.PhysicalVariation`](../../CQL/Welfare/RobustEscapeOrder.lean#L27)
- [`CQL.Cycling.Robust.ObservableVariation`](../../CQL/Examples/RobustObservation.lean#L117)
- [`CQL.Cycling.Robust.centeredTable_avoidance`](../../CQL/Probability/CenteredNonconvergence.lean#L66)
- [`CQL.Cycling.Robust.centeredTable_source`](../../CQL/Probability/CenteredNonconvergence.lean#L58)
- [`CQL.Cycling.Robust.RateSource.physical_avoidance`](../../CQL/Probability/RateAvoidance.lean#L31)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Cycling.Robust.variation_of_no_joint_limit`](../../CQL/Examples/RobustObservedLimits.lean#L91)

### E.1.stochastic-limit

Obligation · PDF 92 · TeX 5177 · Proof 5183–5352

For each fixed β &gt; 8, the exact centered physical path with any admissible prior and law almost surely has as its (x,y) limit the entire image of one nonconstant positive-period solution of (E.3) on the affine plane.

- [`CQL.Cycling.Robust.centered_stochastic`](../../CQL/StochasticCycle/Centered.lean#L24)
- [`CQL.Cycling.Robust.centered_selection`](../../CQL/StochasticCycle/Variation.lean#L29)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)
- [`CQL.Cycling.Robust.StatisticImage`](../../CQL/JointCycle/Plane.lean#L25)
- [`CQL.Cycling.Robust.centeredTable_relabel`](../../CQL/Probability/CenteredNonconvergence.lean#L98)

## Extra.E.scope

Context · PDF 92 · TeX 5181

The orbit and its positive period are existential inside each admissible trajectory or almost sure conclusion for fixed centered β &gt; 8. The assertion concerns equality of limiting sets in learning time. It asserts no universal uniqueness, multiplicity, hyperbolicity, phase convergence or calendar periodicity.

- [`CQL.Cycling.Robust.centered_full_cycle`](../../CQL/JointCycle/Assembled.lean#L69)
- [`CQL.Cycling.Robust.centered_off_stable`](../../CQL/JointCycle/Centered.lean#L21)
- [`CQL.Cycling.Robust.centered_stochastic`](../../CQL/StochasticCycle/Centered.lean#L24)
- [`CQL.Cycling.Robust.centered_selection`](../../CQL/StochasticCycle/Variation.lean#L29)
- [`CQL.Probability.ObjectiveSampling.jointAffineTracking`](../../CQL/Probability/JointApproximation.lean#L42)
- [`CQL.Cycling.Robust.filtered_tracking`](../../CQL/ProjectedCycles/Labels.lean#L28)
- [`CQL.Cycling.Robust.Centered.projected_process`](../../CQL/ProjectedCycles/Application.lean#L61)

## Extra.E.affine

Argument step · PDF 92 · TeX 5183–5228

Harmonic statistics obey the exact affine recursions. Filtered shares give the chart, and all three errors decay as exp(−t) times their initial values.

- [`CQL.Cycling.errors_decay`](../../CQL/Examples/CyclingPlane.lean#L168)
- [`CQL.Cycling.plane_invariant`](../../CQL/Examples/CyclingPlane.lean#L186)
- [`CQL.learningFrequency_sub`](../../CQL/Core/HarmonicIdentities.lean#L143)
- [`CQL.learningStatistic_sub`](../../CQL/Core/HarmonicIdentities.lean#L151)
- [`CQL.learningStatistic_eq_mul`](../../CQL/Core/HarmonicIdentities.lean#L114)
- [`CQL.Cycling.propensity_eq`](../../CQL/Examples/Cycling.lean#L117)
- [`CQL.Cycling.rewardMass_eq`](../../CQL/Examples/Cycling.lean#L131)
- [`CQL.Cycling.projectLinear_sufficientDrift`](../../CQL/Examples/CyclingPlane.lean#L136)
- [`CQL.Cycling.sufficientDrift_planePoint`](../../CQL/Examples/CyclingPlane.lean#L142)
- [`CQL.Cycling.planePoint_project`](../../CQL/Examples/CyclingPlane.lean#L99)
- [`CQL.Cycling.errorsLinear_sufficientDrift`](../../CQL/Examples/CyclingPlane.lean#L128)

## Extra.E.trap

Argument step · PDF 92–93 · TeX 5230–5236

At every finite β ≥ 0 arbitrary admissible full starts have bounded valuations, positive frequency floors, eventual compact interior projections and exponentially small drift error. For centered planar starts in D the payoff and target bounds give a strictly inward invariant box absorbing by log 2, away from the singular denominator.

- [`CQL.IsJointTrajectoryOn.mapsTo_valuationTrappingBox`](../../CQL/Dynamics/ForwardDomain.lean#L103)
- [`CQL.IsJointTrajectoryOn.frequency_sInf_pos`](../../CQL/Dynamics/FrequencyFilter.lean#L128)
- [`CQL.IsJointTrajectoryOn.compact_containment`](../../CQL/Dynamics/TwoMenuJoint.lean#L25)
- [`CQL.Cycling.Robust.Θ.project_trapped`](../../CQL/Examples/RobustForward.lean#L124)
- [`CQL.Cycling.Robust.Θ.sufficient_trapped`](../../CQL/Examples/RobustForward.lean#L143)
- [`CQL.Cycling.Robust.Θ.share_error`](../../CQL/ProjectedCycles/Lipschitz.lean#L40)
- [`CQL.Cycling.Robust.Θ.forced_exponential`](../../CQL/ProjectedCycles/Drift.lean#L47)
- [`CQL.Cycling.Robust.Centered.read`](../../CQL/ProjectedCycles/Application.lean#L34)
- [`CQL.Cycling.Robust.Centered.discrepancy`](../../CQL/ProjectedCycles/Application.lean#L39)
- [`CQL.Cycling.Robust.Centered.values`](../../CQL/ProjectedCycles/Bounds.lean#L21)
- [`CQL.Cycling.Robust.Centered.field`](../../CQL/ProjectedCycles/Bounds.lean#L37)
- [`CQL.Cycling.Robust.Centered.deterministic`](../../CQL/ProjectedCycles/Application.lean#L50)
- [`CQL.Cycling.Robust.Centered.payoffs`](../../CQL/ProjectedCycles/Bounds.lean#L42)
- [`CQL.Cycling.Robust.Centered.margin_bounds`](../../CQL/ProjectedCycles/Bounds.lean#L53)
- [`CQL.Cycling.Robust.Centered.targets`](../../CQL/ProjectedCycles/Bounds.lean#L67)
- [`CQL.Cycling.Robust.Centered.inward`](../../CQL/ProjectedCycles/Inward.lean#L26)
- [`CQL.Cycling.Robust.Centered.absorbing`](../../CQL/ProjectedCycles/Absorption.lean#L62)

## Extra.E.unique

Argument step · PDF 93 · TeX 5238–5268

For 0&lt;h≤2 with singleton −h/2 the only SVE is zero. Inverse logits and secant bounds exclude both noncentral orientations. The audit checks the four corner constants.

- [`CQL.Cycling.isSVE_iff_zero`](../../CQL/Examples/CyclingUniqueness.lean#L219)

## Extra.E.hopf

Argument step · PDF 93–94 · TeX 5270–5295

For the centered visit-count field the planar eigenvalues cross at eight with slope 1/8 and physical cubic coefficient −97/27. On the resulting attracting Hopf family every phase of the five-dimensional time-T derivative contributes three discrepancy multipliers exp(−T) with algebraic multiplicity, in addition to the planar spectrum. The example-specific proof discharges the E.4 application of X09.

- [`CQL.Cycling.Monodromy.hopf_multipliers`](../../CQL/Monodromy/Result.lean#L27)
- [`CQL.Cycling.Monodromy.phase_return`](../../CQL/Monodromy/Periodic.lean#L48)
- [`CQL.Cycling.Monodromy.full_charpoly`](../../CQL/Monodromy/Multipliers.lean#L47)
- [`CQL.Cycling.Monodromy.normal_charpoly`](../../CQL/Monodromy/Multipliers.lean#L31)

## Extra.E.pb

Argument step · PDF 94–95 · TeX 5297–5308

For every centered β &gt; 8 the source is repelling and isolated in its chain component. Compact planar ICT limits are the singleton or one isolated periodic image. Actual projections track on every bounded real-time window. Nonstationary plane starts and all joint or sufficient starts outside the equilibrium convergence set have one nonconstant periodic image as their entire limit set.

- [`CQL.PlanarSource.repeller_of_source`](../../CQL/Quotient/NonlinearSource.lean#L98)
- [`CQL.PlanarSource.Repeller.not_mem_limits`](../../CQL/Quotient/NonlinearSource.lean#L177)
- [`CQL.PlanarLimit.poincare_bendixson`](../../CQL/Quotient/PoincareBendixson.lean#L88)
- [`CQL.PeriodRegion.SourceField.isolation`](../../CQL/PeriodRegion/Isolation.lean#L38)
- [`CQL.PlanarChains.Internal.singleton`](../../CQL/PlanarChains/Source.lean#L22)
- [`CQL.PlanarChains.classify`](../../CQL/PlanarChains/Conclusion.lean#L57)
- [`CQL.TracksAllWindows.internallyChainTransitive`](../../CQL/Math/APTInternalChains.lean#L42)
- [`CQL.TracksAllWindows.project_limit`](../../CQL/ProjectedCycles/Tracking.lean#L21)
- [`CQL.Cycling.Robust.Θ.reduced_solution`](../../CQL/ProjectedCycles/Reduction.lean#L31)
- [`CQL.Cycling.Robust.Θ.reduced_continuous`](../../CQL/ProjectedCycles/Reduction.lean#L44)
- [`CQL.Cycling.Robust.SourceData.source_field`](../../CQL/JointCycle/Chain.lean#L23)
- [`CQL.Cycling.Robust.SourceData.chain_classification`](../../CQL/JointCycle/Classification.lean#L22)
- [`CQL.Cycling.Robust.SourceData.off_plane`](../../CQL/JointCycle/Forward.lean#L45)
- [`CQL.Cycling.Robust.deterministic_tracking`](../../CQL/ProjectedCycles/Dynamics.lean#L32)
- [`CQL.Cycling.Robust.statistic_tracking`](../../CQL/ProjectedCycles/Dynamics.lean#L47)
- [`CQL.Cycling.Robust.limits_iff_stable`](../../CQL/JointCycle/Forward.lean#L33)
- [`CQL.Cycling.Robust.centered_full_cycle`](../../CQL/JointCycle/Assembled.lean#L69)
- [`CQL.Cycling.Robust.centered_off_stable`](../../CQL/JointCycle/Centered.lean#L21)
- [`CQL.Cycling.Robust.Centered.deterministic`](../../CQL/ProjectedCycles/Application.lean#L50)

## Extra.E.affine_noise

Argument step · PDF 95 · TeX 5312–5334

At fixed finite sensitivity and finite second moments, menu frequencies and five positive lower incidence frequencies, conditional moment bounds, exact prior plus affine martingale sum, almost sure decay on grid and interpolation, negligible weighted noise, projected drift estimate, tracking and ICT hold. For centered β &gt; 8 the projected limit is a periodic image almost surely.

- [`CQL.Probability.ObjectiveSampling.selectedRewardMoments`](../../CQL/Probability/SelectedRewardMoments.lean#L72)
- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.ObjectiveSampling.occurrence_law`](../../CQL/ProjectedCycles/Indicators.lean#L24)
- [`CQL.Probability.ObjectiveSampling.centered_incidence`](../../CQL/ProjectedCycles/Calendar.lean#L38)
- [`CQL.Probability.ObjectiveSampling.calendarEnergy_bound`](../../CQL/Probability/CalendarNoise.lean#L121)
- [`CQL.Probability.ObjectiveSampling.calendarMartingales`](../../CQL/Probability/CalendarProcess.lean#L21)
- [`CQL.Probability.ObjectiveSampling.affineInnovation_tails`](../../CQL/Probability/CalendarEuler.lean#L62)
- [`CQL.Probability.ObjectiveSampling.sufficientAffineTracking`](../../CQL/Probability/SufficientApproximation.lean#L22)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.Cycling.Robust.escapeDraw_eq`](../../CQL/Probability/EscapePathStep.lean#L66)
- [`CQL.Cycling.Robust.Θ.escapeDiscrepancy_sub`](../../CQL/Probability/EscapeErrorTelescope.lean#L40)
- [`CQL.Cycling.Robust.Θ.escapeDiscrepancy_point`](../../CQL/Probability/EscapeErrorTelescope.lean#L54)
- [`CQL.Cycling.Robust.escapeNoise_memLp`](../../CQL/Probability/EscapePathMoments.lean#L62)
- [`CQL.Cycling.Robust.escapeNoise_centered`](../../CQL/Probability/EscapePathDrift.lean#L31)
- [`CQL.Cycling.Robust.escapeDiscrepancy_telescope`](../../CQL/Probability/EscapeErrorTelescope.lean#L106)
- [`CQL.Cycling.Robust.escapeError_moments`](../../CQL/Probability/EscapeError.lean#L82)
- [`CQL.Cycling.Robust.ae_escapeDiscrepancy_tendsto`](../../CQL/Probability/EscapeErrorLimit.lean#L30)
- [`CQL.Cycling.Robust.filtered_tracking`](../../CQL/ProjectedCycles/Labels.lean#L28)
- [`CQL.Cycling.Robust.filtered_errors`](../../CQL/ProjectedCycles/Decay.lean#L28)
- [`CQL.Cycling.Robust.Centered.projected_process`](../../CQL/ProjectedCycles/Application.lean#L61)

## Extra.E.nonconv

Argument step · PDF 95 · TeX 5336–5343

Above eight the centered unstable point is avoided, the limit set almost surely is one nonconstant orbit, and its distinct points are distinguished by valuations and current choice profiles. Neither vector converges.

- [`CQL.Cycling.Robust.centered_stochastic`](../../CQL/StochasticCycle/Centered.lean#L24)
- [`CQL.Cycling.Robust.centeredTable_avoidance`](../../CQL/Probability/CenteredNonconvergence.lean#L66)
- [`CQL.Cycling.Robust.centeredTable_variation`](../../CQL/Probability/CenteredNonconvergence.lean#L79)
- [`CQL.Cycling.Robust.Θ.values_injOn`](../../CQL/Examples/RobustObservation.lean#L31)
- [`CQL.Cycling.Robust.Θ.limit_propensity_injOn`](../../CQL/Examples/RobustObservation.lean#L61)
- [`CQL.Cycling.Robust.variation_of_periodic`](../../CQL/Examples/RobustObservedLimits.lean#L109)
- [`CQL.Cycling.above_eight`](../../CQL/Examples/CyclingJointSpectrum.lean#L103)

## Extra.E.capture

Argument step · PDF 95–96 · TeX 5345–5352

Supported finite words reach every phase neighborhood arbitrarily late. Conditional square-integrable tail control, stopped trapping and invariance yield positive probability of exact whole-orbit capture from every finite prior. The exact harmonic clock is asymptotic to log n.

- [`CQL.Capture.phase_profile`](../../CQL/CycleCapture/Entry.lean#L37)
- [`CQL.Probability.RewardMoments.profile_mem_entryHull`](../../CQL/Probability/EntryHull.lean#L117)
- [`CQL.Probability.exists_entry_word`](../../CQL/Probability/EntryAverages.lean#L59)
- [`CQL.Probability.ObjectiveSampling.finite_word_pos`](../../CQL/Probability/SupportedWords.lean#L80)
- [`CQL.Capture.late_phase`](../../CQL/CycleCapture/Positive.lean#L48)
- [`CQL.Probability.ObjectiveSampling.cumulativeInnovation_tail_condExp_le`](../../CQL/Probability/CalendarTail.lean#L154)
- [`CQL.Capture.Basin.trap`](../../CQL/CycleCapture/Trapping.lean#L23)
- [`CQL.Capture.conditional_bound`](../../CQL/CycleCapture/Positive.lean#L25)
- [`CQL.Capture.whole`](../../CQL/CycleCapture/Invariant.lean#L51)
- [`CQL.Capture.exact_capture`](../../CQL/CycleCapture/Capture.lean#L47)
- [`CQL.learningClock_sub_log_bounds`](../../CQL/Welfare/Clock.lean#L35)

## Setup.E.general

Context · PDF 96–97 · TeX 5354–5426

Equations (E.14) through (E.19) hold for the full relative family. Every admissible forward start is allowed, including filters outside the square. The plane has exact transverse decay, the reduced trajectories project and lift, and each orbit eventually has compact interior filters. The physical result permits the maintained second moments.

- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)
- [`CQL.Cycling.Robust.Θ.payoff_table`](../../CQL/Examples/RobustTree.lean#L68)
- [`CQL.Cycling.Robust.Θ.propensity_eq`](../../CQL/Examples/RobustTree.lean#L117)
- [`CQL.Cycling.Robust.Θ.rewardMass_eq`](../../CQL/Examples/RobustTree.lean#L128)
- [`CQL.Cycling.Robust.Θ.project_derivWithin`](../../CQL/Examples/RobustForward.lean#L32)
- [`CQL.Cycling.Robust.Θ.discrepancy_derivWithin`](../../CQL/Examples/RobustForward.lean#L71)
- [`CQL.Cycling.Robust.Θ.errors_exp`](../../CQL/Examples/RobustForward.lean#L112)
- [`CQL.Cycling.Robust.Θ.mem_plane_iff`](../../CQL/Examples/RobustForward.lean#L169)
- [`CQL.Cycling.Robust.Θ.invariant_plane`](../../CQL/Examples/RobustForward.lean#L117)
- [`CQL.Cycling.Robust.Θ.attraction`](../../CQL/Examples/RobustForward.lean#L181)
- [`CQL.Cycling.Robust.Θ.plane_admissible`](../../CQL/Examples/RobustForward.lean#L202)
- [`CQL.Cycling.Robust.Θ.values_eq_of_freq_pos`](../../CQL/Examples/RobustForward.lean#L192)
- [`CQL.Cycling.Robust.Θ.planar_flow`](../../CQL/Examples/RobustForward.lean#L210)
- [`CQL.Cycling.Robust.Θ.lift_plane`](../../CQL/Examples/RobustLift.lean#L29)
- [`CQL.Cycling.Robust.Θ.project_trapped`](../../CQL/Examples/RobustForward.lean#L124)
- [`CQL.Cycling.Robust.Θ.sufficient_trapped`](../../CQL/Examples/RobustForward.lean#L143)
- [`CQL.Cycling.Robust.Θ.square_invariant`](../../CQL/Examples/RobustLift.lean#L99)
- [`CQL.exists_unique_sufficient_forward`](../../CQL/Dynamics/SufficientCoordinates.lean#L152)
- [`CQL.Cycling.Robust.physical_plane`](../../CQL/Examples/RobustObservedLimits.lean#L78)

## Extra.E.uniform

Argument step · PDF 96–99 · TeX 5354–5500

Uniform robust cycling holds about θ₊ on the full relative parameter space with one finite threshold including its endpoint. The deterministic and sampled periodic classifications complete the common-range argument using compact invariant chains and physical escape.

- [`CQL.Cycling.Robust.uniform_localization`](../../CQL/Examples/RobustUniqueLimits.lean#L212)
- [`CQL.Cycling.Robust.uniform_source_instability`](../../CQL/Examples/RobustFocus.lean#L111)
- [`CQL.Cycling.Robust.uniform_full_cycle`](../../CQL/JointCycle/Assembled.lean#L55)
- [`CQL.Cycling.Robust.uniform_equilibrium_nonconvergence`](../../CQL/Probability/EscapeNonconvergence.lean#L58)
- [`CQL.Cycling.Robust.ae_escapeDiscrepancy_tendsto`](../../CQL/Probability/EscapeErrorLimit.lean#L30)
- [`CQL.Cycling.Robust.physical_plane`](../../CQL/Examples/RobustObservedLimits.lean#L78)
- [`CQL.Cycling.Robust.uniform_cycling`](../../CQL/StochasticCycle/Robust.lean#L36)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)

## Theorem E.2

**Robust high-sensitivity cycling** · `E.2`

PDF 97 · TeX 5428–5435 · Proof 5437–5500

One open neighborhood of θ₊ and one finite positive threshold give uniqueness, a planar source, full instability, single periodic limits for every nonstationary reduced and off-stable full trajectory, and almost-sure selection of one joint cycle with both observable vectors nonconvergent.

- [`CQL.Cycling.Robust.uniform_cycling`](../../CQL/StochasticCycle/Robust.lean#L36)
- [`CQL.Cycling.Robust.RobustCycling`](../../CQL/StochasticCycle/Robust.lean#L30)
- [`CQL.Cycling.Robust.SourceInstability.planar_source`](../../CQL/Examples/RobustFocus.lean#L50)
- [`CQL.Cycling.Robust.SourceInstability.joint_counts`](../../CQL/Examples/RobustFocus.lean#L74)
- [`CQL.Cycling.Robust.FullCycle`](../../CQL/JointCycle/Assembled.lean#L34)
- [`CQL.Cycling.Robust.RobustCycling.off_stable`](../../CQL/StochasticCycle/Persistent.lean#L25)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection.joint`](../../CQL/StochasticCycle/Physical.lean#L48)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)

### E.2.uniform-uniqueness

Obligation · PDF 97 · TeX 5429–5431 · Proof 5437–5500

An open neighborhood of θ₊ in the full relative parameter space and one finite positive threshold work for all θ and all finite β on that tail. Exactly one valuation fixed point and associated logit profile exist.

- [`CQL.Cycling.Robust.uniform_uniqueness`](../../CQL/Examples/RobustUnique.lean#L157)
- [`CQL.Cycling.Robust.uniform_localization`](../../CQL/Examples/RobustUniqueLimits.lean#L212)
- [`CQL.exists_isSVE_mem_payoffBox`](../../CQL/Equilibrium/Existence.lean#L22)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)

### E.2.item1

Printed part · PDF 97 · TeX 5431 · Proof 5437–5500

On one relative open neighborhood of θ₊ and one finite positive tail the unique SVE is a source on the physical reduced plane and linearly unstable in the five-dimensional joint system.

- [`CQL.Cycling.Robust.uniform_source_instability`](../../CQL/Examples/RobustFocus.lean#L111)
- [`CQL.Cycling.Robust.SourceInstability.planar_source`](../../CQL/Examples/RobustFocus.lean#L50)
- [`CQL.Cycling.Robust.SourceInstability.joint_counts`](../../CQL/Examples/RobustFocus.lean#L74)
- [`CQL.Cycling.Robust.RepellingLevel.reverse_exponentiallyStable`](../../CQL/Examples/RobustFocusReverse.lean#L107)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)

### E.2.source-instability

Obligation · PDF 97 · TeX 5431 · Proof 5437–5500

The equilibrium has a repelling sublevel and exponential stability in reversed planar time. The conjugate pair has positive real parts and the remaining three intrinsic joint roots equal −1, with algebraic multiplicity.

- [`CQL.Cycling.Robust.uniform_source_instability`](../../CQL/Examples/RobustFocus.lean#L111)
- [`CQL.Cycling.Robust.Θ.field_derivative_matrix`](../../CQL/Examples/RobustFocusDerivative.lean#L131)
- [`CQL.Cycling.Robust.Θ.joint_roots`](../../CQL/Examples/RobustFocusTransport.lean#L69)
- [`CQL.Cycling.Robust.RepellingLevel.eventual_exit`](../../CQL/Examples/RobustFocusRepeller.lean#L123)
- [`CQL.Cycling.Robust.RepellingLevel.reverse_exists_unique`](../../CQL/Examples/RobustFocusReverse.lean#L93)
- [`CQL.Cycling.Robust.RepellingLevel.reverse_exponentiallyStable`](../../CQL/Examples/RobustFocusReverse.lean#L107)
- [`CQL.Cycling.Robust.SourceInstability.joint_counts`](../../CQL/Examples/RobustFocus.lean#L74)

### E.2.full-limit

Obligation · PDF 97 · TeX 5432 · Proof 5437–5500

One relative open neighborhood of θ+ and one inclusive finite sensitivity threshold suffice for all full joint trajectories outside the corresponding stable set. The entire omega-limit is one nonconstant periodic orbit in each physical chart.

- [`CQL.Cycling.Robust.uniform_full_cycle`](../../CQL/JointCycle/Assembled.lean#L55)
- [`CQL.Cycling.Robust.stable_iff`](../../CQL/JointCycle/Forward.lean#L25)
- [`CQL.Cycling.Robust.statistic_stable_iff`](../../CQL/JointCycle/Sufficient.lean#L27)

### E.2.item2

Printed part · PDF 97 · TeX 5432 · Proof 5437–5500

Throughout a common relative open neighborhood of θ+ and inclusive finite sensitivity tail, all nonstationary reduced trajectories and all full trajectories outside the stable set have one nonconstant periodic omega-limit orbit.

- [`CQL.Cycling.Robust.uniform_full_cycle`](../../CQL/JointCycle/Assembled.lean#L55)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient_nonstationary`](../../CQL/PlaneCycle/Planar.lean#L57)
- [`CQL.Cycling.Robust.PlanarCycle.joint`](../../CQL/PlaneCycle/Joint.lean#L44)

### E.2.planar-limit

Obligation · PDF 97 · TeX 5432 · Proof 5437–5500

One relative neighborhood of θ₊ and one finite positive inclusive threshold work for all parameters and sensitivities in that range. Every nonstationary reduced trajectory from a feasible start has as its entire real-time omega-limit the range of one nonconstant periodic solution, also in both on-plane lifts.

- [`CQL.Cycling.Robust.uniform_planar_cycle`](../../CQL/PlaneCycle/Transport.lean#L34)
- [`CQL.Cycling.Robust.Θ.reduced_forward`](../../CQL/PlaneCycle/Planar.lean#L22)
- [`CQL.Cycling.Robust.PlanarCycle.nonstationary`](../../CQL/PlaneCycle/Planar.lean#L50)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient_nonstationary`](../../CQL/PlaneCycle/Planar.lean#L57)
- [`CQL.Cycling.Robust.PlanarCycle.joint`](../../CQL/PlaneCycle/Joint.lean#L44)

### E.2.item3

Printed part · PDF 97 · TeX 5433 · Proof 5437–5500

For every qualifying θ and β, every finite initial valuation and positive prior counts and every maintained reward law, the physical joint limit almost surely equals one nonconstant periodic orbit in both charts, and neither valuations nor current logit profiles converge.

- [`CQL.Cycling.Robust.uniform_cycling`](../../CQL/StochasticCycle/Robust.lean#L36)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection`](../../CQL/StochasticCycle/Physical.lean#L23)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)
- [`CQL.Cycling.Robust.ObservableVariation`](../../CQL/Examples/RobustObservation.lean#L117)

### E.2.nonconvergence

Obligation · PDF 97 · TeX 5433 · Proof 5437–5500

On the full common E.2 range, almost surely neither the retained valuations nor the supported menu-choice probabilities converge. The event also gives nonconvergence of the marginal propensity vector. No periodicity premise is required.

- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.PhysicalVariation`](../../CQL/Welfare/RobustEscapeOrder.lean#L27)
- [`CQL.Cycling.Robust.ObservableVariation`](../../CQL/Examples/RobustObservation.lean#L117)
- [`CQL.Cycling.Robust.EquilibriumNonconvergence.variation`](../../CQL/Welfare/RobustEscapeOrder.lean#L37)
- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Cycling.Robust.Θ.values_injOn`](../../CQL/Examples/RobustObservation.lean#L31)
- [`CQL.Cycling.Robust.Θ.limit_propensity_injOn`](../../CQL/Examples/RobustObservation.lean#L61)

### E.2.stochastic-limit

Obligation · PDF 97 · TeX 5433 · Proof 5437–5500

The single nonconstant joint orbit equals the entire sampled limit set almost surely, both in (v,x) and in (x,xv), at every qualifying finite sensitivity including the common endpoint.

- [`CQL.Cycling.Robust.uniform_cycling`](../../CQL/StochasticCycle/Robust.lean#L36)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection`](../../CQL/StochasticCycle/Physical.lean#L23)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)

## Extra.E.corner

Counterexample · PDF 99 · TeX 5502–5503

For each sufficiently small fixed negative shift, all sufficiently large finite sensitivities admit a locally attracting target fixed point tending to zero shares, exponentially stable under both dynamics, and a distinct unstable SVE on a continuing interior branch. The corner threshold may depend on the shift. Every relative neighborhood of the centered table contains such a perturbation, excluding uniform eventual uniqueness there.

- [`CQL.Cycling.Robust.Figure.primitives`](../../CQL/CyclingCorner/Figure.lean#L27)
- [`CQL.Cycling.Robust.Figure.corner_values`](../../CQL/CyclingCorner/Figure.lean#L66)
- [`CQL.Cycling.Robust.Figure.rectangle`](../../CQL/CyclingCorner/Rectangle.lean#L31)
- [`CQL.Cycling.Robust.Figure.Rectangle.shrinks`](../../CQL/CyclingCorner/Mapping.lean#L31)
- [`CQL.Cycling.Robust.Figure.corner_branch`](../../CQL/CyclingCorner/Transfer.lean#L59)
- [`CQL.Cycling.Robust.Figure.interior_branch`](../../CQL/CyclingCorner/Interior.lean#L40)
- [`CQL.Cycling.Robust.Figure.coexistence`](../../CQL/CyclingCorner/Distinction.lean#L47)
- [`CQL.Cycling.Robust.Figure.negative_neighbors`](../../CQL/CyclingCorner/Range.lean#L21)
- [`CQL.Cycling.Robust.Figure.no_centered_uniformity`](../../CQL/CyclingCorner/Range.lean#L40)

## Extra.E.cov

Support · PDF 99 · TeX 5505–5519

The two negative cross derivatives use the current binary logits at every valuation and every finite positive sensitivity throughout the positive cycling neighborhood. Both indicated payoff-crowding covariances are strictly positive, contradicting nonpositivity even on the payoff box.

- [`CQL.Cycling.Robust.Θ.assessment_eq`](../../CQL/Examples/RobustTree.lean#L142)
- [`CQL.Cycling.Robust.Θ.hasFDerivAt_B`](../../CQL/Examples/RobustFocusDerivative.lean#L56)
- [`CQL.Cycling.Robust.Θ.hasFDerivAt_C`](../../CQL/Examples/RobustFocusDerivative.lean#L74)
- [`CQL.Cycling.Robust.Θ.feedback_signs`](../../CQL/CyclingCorner/Feedback.lean#L26)
- [`CQL.Cycling.Robust.Θ.cross_formula`](../../CQL/CyclingCorner/Feedback.lean#L37)
- [`CQL.Cycling.Robust.Θ.cross_signs`](../../CQL/CyclingCorner/Feedback.lean#L51)
- [`CQL.Cycling.Robust.Θ.covariance_failure`](../../CQL/CyclingCorner/Feedback.lean#L68)
- [`CQL.Cycling.Robust.Figure.positive_family`](../../CQL/CyclingCorner/Application.lean#L68)

## Corollary E.3

**Any number of classes at least three** · `E.3`

PDF 99 · TeX 5521–5527 · Proof 5528–5563

For every n ≥ 3 a fixed support with exactly n active classes admits a nonempty relatively open family of deterministic decision trees and a common positive finite threshold. Every member at every finite sensitivity at or above it satisfies all three persistent-cycling conclusions of Theorem 7.

- [`CQL.Embedding.persistent_family`](../../CQL/PersistentFamily/Family.lean#L21)

### E.3.open-family

Obligation · PDF 99 · TeX 5523–5526 · Proof 5528–5563

For every n ≥ 3, AB, BC, C and n − 3 fresh singletons give a fixed covering support with n labels and a nonempty open family in the relative topology of all positive menu masses summing to one and all incidence payoffs. Each member has a deterministic physical realization with admissible sampling.

- [`CQL.Embedding.card_labels_sub`](../../CQL/Embedding/Support.lean#L26)
- [`CQL.Embedding.open_family`](../../CQL/Embedding/Support.lean#L181)
- [`CQL.Embedding.exists_extension`](../../CQL/Embedding/Support.lean#L140)
- [`CQL.Embedding.deterministic`](../../CQL/Embedding/Family.lean#L32)
- [`CQL.Embedding.family`](../../CQL/Embedding/Family.lean#L36)
- [`CQL.Embedding.admits_draws`](../../CQL/Embedding/Thinning.lean#L27)

### E.3.transfer

Obligation · PDF 99 · TeX 5523–5526 · Proof 5528–5563

One neighborhood of the positive conditional core and one inclusive finite tail work for every finite singleton extension. The unique SVE is linearly unstable in both fields. Every trajectory of either field outside its global stable set has a nonconstant periodic orbit as its full omega-limit. For each fixed deterministic member, admissible physical sampling law, finite initial scores and positive priors, the harmonic joint limit set is almost surely a nonconstant joint periodic orbit and neither scores nor current menu-choice profiles converge.

- [`CQL.Embedding.uniform_persistent`](../../CQL/PersistentFamily/Core.lean#L41)
- [`CQL.Embedding.persistent_family`](../../CQL/PersistentFamily/Family.lean#L21)

## Extra.E.embed

Argument step · PDF 99–100 · TeX 5528–5563

Structural argument only. The exact clock, singleton filters and thinned physical sampling preserve the core recursion, stable sets and full limiting sets. A nonconstant core periodic limit lifts with its period and the prescribed scaling. This verifies the transport implication without asserting the three-class periodic classifications.

- [`CQL.Embedding.assessment_split`](../../CQL/Embedding/Fields.lean#L91)
- [`CQL.Embedding.unique_sve`](../../CQL/Embedding/Fields.lean#L122)
- [`CQL.Embedding.normalized_roots`](../../CQL/Embedding/Spectrum.lean#L75)
- [`CQL.Embedding.joint_roots`](../../CQL/Embedding/Spectrum.lean#L88)
- [`CQL.Embedding.normalized_extra_limit`](../../CQL/Embedding/Reduction.lean#L127)
- [`CQL.Embedding.total_deriv`](../../CQL/Embedding/Reduction.lean#L73)
- [`CQL.Embedding.sufficient_projection`](../../CQL/Embedding/Reduction.lean#L89)
- [`CQL.Embedding.clock_speed`](../../CQL/Embedding/Clock.lean#L81)
- [`CQL.Embedding.inverse_speed`](../../CQL/Embedding/Clock.lean#L90)
- [`CQL.Embedding.rate_limit`](../../CQL/Embedding/Reduction.lean#L135)
- [`CQL.Embedding.joint_projection`](../../CQL/Embedding/Clock.lean#L108)
- [`CQL.Embedding.joint_extra_limits`](../../CQL/Embedding/Reduction.lean#L141)
- [`CQL.Embedding.normalized_stable_iff`](../../CQL/Embedding/Periodic.lean#L87)
- [`CQL.Embedding.joint_stable_iff`](../../CQL/Embedding/Periodic.lean#L94)
- [`CQL.Embedding.normalized_limits`](../../CQL/Embedding/Limits.lean#L133)
- [`CQL.Embedding.joint_limits`](../../CQL/Embedding/Limits.lean#L153)
- [`CQL.Embedding.normalized_periodic_transfer`](../../CQL/Embedding/Periodic.lean#L112)
- [`CQL.Embedding.joint_periodic_transfer`](../../CQL/Embedding/Periodic.lean#L124)
- [`CQL.Embedding.core_sampling`](../../CQL/Embedding/Thinning.lean#L111)
- [`CQL.Embedding.core_recursion`](../../CQL/Embedding/Recursion.lean#L43)
- [`CQL.Embedding.core_density`](../../CQL/Embedding/MenuLimits.lean#L99)
- [`CQL.Embedding.observed_extras`](../../CQL/Embedding/MenuLimits.lean#L143)
- [`CQL.Embedding.observed_projection`](../../CQL/Embedding/Recursion.lean#L82)
- [`CQL.Embedding.observed_limits`](../../CQL/Embedding/Thinning.lean#L119)
- [`CQL.Embedding.lift_sufficient`](../../CQL/Embedding/Limits.lean#L40)
- [`CQL.Embedding.observed_periodic_transfer`](../../CQL/Embedding/SamplingTransfer.lean#L123)
- [`CQL.Embedding.periodic_family_transfer`](../../CQL/Embedding/Transfer.lean#L94)

## Setup.E.index

Context · PDF 100 · TeX 5565–5570

For each fixed tree with three retained classes the finite exceptional set consists of positive real sensitivities. Outside it every SVE is hyperbolic, including at zero sensitivity. The index conclusions also accept hyperbolicity directly.

- [`CQL.ThreeArguments.exceptional_exact`](../../CQL/ThreeArguments/Range.lean#L21)
- [`CQL.ThreeArguments.fixed_range`](../../CQL/ThreeArguments/Range.lean#L32)
- [`CQL.ThreeArguments.zero_allowed`](../../CQL/ThreeArguments/Range.lean#L38)
- [`CQL.ThreeArguments.arbitrary_tree`](../../CQL/ThreeArguments/Application.lean#L23)

## Proposition E.4

**Three-class stability and the equilibrium index** · `E.4`

PDF 100 · TeX 5572–5595 · Proof 5597–5663

All deterministic clauses of the printed proposition for three classes at any fixed finite β ≥ 0 with all SVE hyperbolic, including both physical flows, signed count, global equivalence and relative witness.

- [`CQL.ThreeClass.classification`](../../CQL/Dynamics/ThreeIndex.lean#L49)
- [`CQL.ThreeClass.finite`](../../CQL/Dynamics/ThreeIndex.lean#L23)
- [`CQL.ThreeClass.degree`](../../CQL/Dynamics/ThreeIndex.lean#L26)
- [`CQL.ThreeClass.absence`](../../CQL/Dynamics/ThreeStability.lean#L59)
- [`CQL.ThreeClass.expanding_witness`](../../CQL/Dynamics/ThreeIndex.lean#L39)
- [`CQL.ThreeClass.relative_apply`](../../CQL/Dynamics/RelativeCoordinates.lean#L61)
- [`CQL.ThreeClass.pair_exists`](../../CQL/Dynamics/ThreeRoots.lean#L34)
- [`CQL.ThreeClass.trace_formula`](../../CQL/Dynamics/ThreeStatistics.lean#L44)

### E.4.stability

Obligation · PDF 100 · TeX 5574–5584 · Proof 5597–5663

At a hyperbolic three-class SVE, local asymptotic stability of each physical flow and exponential stability of both are individually equivalent to d &gt; 0 and T &lt; 0. T uses ordered distinct pairs.

- [`CQL.ThreeClass.stability`](../../CQL/Dynamics/ThreeStability.lean#L46)
- [`CQL.ThreeClass.statistic`](../../CQL/Dynamics/ThreeStatistics.lean#L26)
- [`CQL.ThreeClass.d`](../../CQL/Dynamics/ThreeStatistics.lean#L24)
- [`CQL.ThreeClass.diagonal`](../../CQL/Dynamics/ThreeStatistics.lean#L31)
- [`CQL.ThreeClass.trace_formula`](../../CQL/Dynamics/ThreeStatistics.lean#L44)
- [`CQL.ThreeClass.negative_iff`](../../CQL/Dynamics/ThreeRoots.lean#L43)
- [`CQL.localStabilityCorrespondence`](../../CQL/Dynamics/HyperbolicStability.lean#L33)

### E.4.two-unstable

Obligation · PDF 100 · TeX 5585–5586 · Proof 5597–5663

For d &gt; 0 and T &gt; 0 there are exactly two expanding roots with algebraic multiplicity in both flows and every reference chart, including repeated roots and complex pairs.

- [`CQL.ThreeClass.positive_unstable`](../../CQL/Dynamics/ThreeRoots.lean#L68)
- [`CQL.ThreeClass.Expanding`](../../CQL/Dynamics/ThreeRoots.lean#L51)
- [`CQL.ThreeClass.pair_exists`](../../CQL/Dynamics/ThreeRoots.lean#L34)

### E.4.one-unstable

Obligation · PDF 100 · TeX 5585 · Proof 5597–5663

At a hyperbolic SVE with d &lt; 0 the quotient, normalized derivative and joint tangent derivative each have exactly one unstable direction. Zero trace is allowed.

- [`CQL.ThreeClass.one_unstable`](../../CQL/Dynamics/ThreeRoots.lean#L61)
- [`CQL.ThreeClass.Expanding`](../../CQL/Dynamics/ThreeRoots.lean#L51)
- [`CQL.ThreeClass.Pair.signs`](../../CQL/Dynamics/RelativePair.lean#L50)

### E.4.degree

Obligation · PDF 100 · TeX 5587–5591 · Proof 5597–5663

For any three-class reduced tree at fixed finite β ≥ 0, hyperbolicity of every SVE implies that the SVE set is finite and the sum of sgn det(I − Dᵥg) over it equals +1. The sign helper agrees with the real sign on these nonsingular equilibria.

- [`CQL.Regularity.regular_of_hyperbolic`](../../CQL/Equilibrium/EquilibriumIndex.lean#L106)
- [`CQL.Regularity.finite_of_regular`](../../CQL/Equilibrium/RegularFibers.lean#L52)
- [`CQL.Regularity.orientationDet`](../../CQL/Equilibrium/EquilibriumIndex.lean#L26)
- [`CQL.Regularity.orientation_ne`](../../CQL/Equilibrium/EquilibriumIndex.lean#L51)
- [`CQL.Regularity.orientationSign`](../../CQL/Equilibrium/EquilibriumIndex.lean#L29)
- [`CQL.Regularity.signed_sum`](../../CQL/Equilibrium/EquilibriumIndex.lean#L74)

### E.4.absence

Obligation · PDF 100 · TeX 5592–5593 · Proof 5597–5663

For each flow separately, no locally asymptotically stable SVE exists iff T &gt; 0 at every SVE with d &gt; 0. Hyperbolicity rules out a center on this stratum.

- [`CQL.ThreeClass.absence`](../../CQL/Dynamics/ThreeStability.lean#L59)
- [`CQL.ThreeClass.Test`](../../CQL/Dynamics/ThreeStability.lean#L57)
- [`CQL.ThreeClass.positive_unstable`](../../CQL/Dynamics/ThreeRoots.lean#L68)

### E.4.witness

Obligation · PDF 100 · TeX 5593–5594 · Proof 5597–5663

Absence for either flow yields one positive-determinant SVE whose two roots on the quotient by common shifts are expanding for any reference class.

- [`CQL.ThreeClass.expanding_witness`](../../CQL/Dynamics/ThreeIndex.lean#L39)
- [`CQL.ThreeClass.positive`](../../CQL/Dynamics/ThreeIndex.lean#L30)
- [`CQL.ThreeClass.differences_eq_iff`](../../CQL/Dynamics/RelativeCoordinates.lean#L46)
- [`CQL.ThreeClass.differences_repr`](../../CQL/Dynamics/RelativeCoordinates.lean#L36)
- [`CQL.ThreeClass.relative_apply`](../../CQL/Dynamics/RelativeCoordinates.lean#L61)
- [`CQL.ThreeClass.split`](../../CQL/Dynamics/ThreeRoots.lean#L24)

## Extra.E.index

Argument step · PDF 100–101 · TeX 5597–5663

Under hyperbolicity of every SVE at the fixed finite sensitivity, the covariance and relative spectrum yield both nonlinear stability tests and unstable dimensions. The enlarged box homotopy has degree one by nearby regular counts. The finite signed sum, absence test and expanding witness follow. For every physical law and prior under the stated second moments, all valuation limits on one full probability event are stable SVE, convergence to each specified stable target has positive probability, and almost sure nonconvergence is equivalent to the absence test.

- [`CQL.ThreeClass.diagonal`](../../CQL/Dynamics/ThreeStatistics.lean#L31)
- [`CQL.ThreeArguments.trace_assessment`](../../CQL/ThreeArguments/Quadratic.lean#L20)
- [`CQL.ThreeArguments.shift`](../../CQL/ThreeArguments/Quadratic.lean#L29)
- [`CQL.ThreeArguments.quotient_trace`](../../CQL/ThreeArguments/Relative.lean#L27)
- [`CQL.ThreeArguments.quotient_det`](../../CQL/ThreeArguments/Relative.lean#L40)
- [`CQL.ThreeArguments.quadratic`](../../CQL/ThreeArguments/Relative.lean#L50)
- [`CQL.ThreeArguments.polynomial`](../../CQL/ThreeArguments/Quadratic.lean#L34)
- [`CQL.ThreeArguments.stable_roots`](../../CQL/ThreeArguments/Quadratic.lean#L41)
- [`CQL.ThreeArguments.alternatives`](../../CQL/ThreeArguments/Signs.lean#L17)
- [`CQL.ThreeArguments.excluded`](../../CQL/ThreeArguments/Signs.lean#L27)
- [`CQL.ThreeArguments.boundary`](../../CQL/ThreeArguments/Box.lean#L48)
- [`CQL.ThreeArguments.path_continuous`](../../CQL/ThreeArguments/Homotopy.lean#L26)
- [`CQL.ThreeArguments.degree_on_path`](../../CQL/ThreeArguments/Homotopy.lean#L64)
- [`CQL.ThreeArguments.end_degrees`](../../CQL/ThreeArguments/Degree.lean#L19)
- [`CQL.ThreeArguments.signed_local`](../../CQL/ThreeArguments/Range.lean#L42)
- [`CQL.ThreeArguments.sum_on_box`](../../CQL/ThreeArguments/Degree.lean#L44)
- [`CQL.ThreeArguments.total`](../../CQL/ThreeArguments/Range.lean#L48)
- [`CQL.ThreeArguments.arbitrary_tree`](../../CQL/ThreeArguments/Application.lean#L23)
- [`CQL.ThreeArguments.selection`](../../CQL/ThreeArguments/Selection.lean#L23)
- [`CQL.ThreeArguments.limits`](../../CQL/ThreeArguments/Selection.lean#L34)
- [`CQL.ThreeArguments.no_limit`](../../CQL/ThreeArguments/Consequence.lean#L22)
- [`CQL.ThreeArguments.no_limit_witness`](../../CQL/ThreeArguments/Consequence.lean#L28)

## Extra.E.stochastic

Support · PDF 101 · TeX 5657–5662

Almost surely each valuation limit is an SVE. If all SVE are linearly unstable then valuations almost surely have no limit. A locally asymptotically stable joint equilibrium has positive capture from every prior. Under hyperbolicity throughout the fiber, almost sure nonconvergence is equivalent to absence of a stable equilibrium.

- [`CQL.Probability.ObjectiveSampling.pathCalibration`](../../CQL/Probability/CalendarCalibration.lean#L57)
- [`CQL.Avoidance.avoids_all`](../../CQL/Avoidance/FiniteUnion.lean#L31)
- [`CQL.Avoidance.no_limit_of_all_expanding`](../../CQL/Avoidance/FiniteUnion.lean#L58)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Avoidance.no_limit_iff`](../../CQL/Avoidance/Avoidance.lean#L40)

## Setup.E.quotient

Context · PDF 101–102 · TeX 5666–5709

Current choice logits and assessments on the full three-menu parameter space, the exact analytic normalized gap system and scalar equation, and both derivative signs on the cycling neighborhood.

- [`CQL.Cycling.logit_rows`](../../CQL/Examples/Cycling.lean#L88)
- [`CQL.Cycling.Robust.Θ.assessment_eq`](../../CQL/Examples/RobustTree.lean#L142)
- [`CQL.Cycling.Robust.gapChoices_gaps`](../../CQL/Quotient/Coordinates.lean#L68)
- [`CQL.Cycling.Robust.gapChoices_mem`](../../CQL/Quotient/Coordinates.lean#L72)
- [`CQL.Cycling.Robust.Θ.field_eq_gapChoices`](../../CQL/Quotient/Coordinates.lean#L95)
- [`CQL.Cycling.Robust.Θ.target_derivative_signs`](../../CQL/Quotient/Coordinates.lean#L100)
- [`CQL.Cycling.Robust.Θ.drift_coordinates`](../../CQL/Quotient/Coordinates.lean#L136)
- [`CQL.Cycling.Robust.Θ.analyticOnNhd_gapField`](../../CQL/Quotient/Coordinates.lean#L130)
- [`CQL.Cycling.Robust.Θ.normalized_iff_gap`](../../CQL/Quotient/Trajectories.lean#L43)
- [`CQL.Cycling.Robust.uniform_normalized_cycle`](../../CQL/Quotient/Periodic.lean#L83)

## Extra.E.quotient

Argument step · PDF 101–102 · TeX 5675–5709

Invertible gap and A-coordinate chart with trajectory equivalence, analytic autonomy on the whole plane, the residual scalar filter and global forward solvability for all finite sensitivities.

- [`CQL.Cycling.Robust.gaps_fromGaps`](../../CQL/Quotient/Coordinates.lean#L41)
- [`CQL.Cycling.Robust.fromGaps_gaps`](../../CQL/Quotient/Coordinates.lean#L44)
- [`CQL.Cycling.Robust.Θ.drift_coordinates`](../../CQL/Quotient/Coordinates.lean#L136)
- [`CQL.Cycling.Robust.Θ.normalized_iff_gap`](../../CQL/Quotient/Trajectories.lean#L43)
- [`CQL.Cycling.Robust.Θ.lift_gap`](../../CQL/Quotient/Trajectories.lean#L63)
- [`CQL.Cycling.Robust.Θ.first_formula`](../../CQL/Quotient/Trajectories.lean#L84)
- [`CQL.Cycling.Robust.Θ.analyticOnNhd_gapField`](../../CQL/Quotient/Coordinates.lean#L130)
- [`CQL.Cycling.Robust.Θ.gap_forward`](../../CQL/Quotient/Trajectories.lean#L99)

## Proposition E.5

**Periodic limits under normalized learning** · `E.5`

PDF 102 · TeX 5711–5725 · Proof 5726–5774

All deterministic normalized conclusions on AB, BC, C under uniqueness and a hyperbolic joint planar source, with the common perturbed range and every centered β &gt; 8.

- [`CQL.Cycling.Robust.Θ.normalized_cycle`](../../CQL/Quotient/Periodic.lean#L64)
- [`CQL.Cycling.Robust.normalized_cycle_same_range`](../../CQL/Quotient/Periodic.lean#L73)
- [`CQL.Cycling.Robust.uniform_normalized_cycle`](../../CQL/Quotient/Periodic.lean#L83)
- [`CQL.Cycling.Robust.centered_normalized_cycle`](../../CQL/Quotient/Periodic.lean#L98)

### E.5.quotient-source

Obligation · PDF 102 · TeX 5713–5715 · Proof 5726–5774

Unique gap zero and positive real parts for both quotient roots, with nonlinear repulsion and reverse exponential stability, without a focus assumption.

- [`CQL.Cycling.Robust.Θ.gap_zero_iff`](../../CQL/Quotient/Coordinates.lean#L156)
- [`CQL.Cycling.Robust.Θ.unique_gap_zero`](../../CQL/Quotient/Coordinates.lean#L160)
- [`CQL.Cycling.Robust.Θ.gap_charpoly`](../../CQL/Quotient/Spectrum.lean#L61)
- [`CQL.Cycling.Robust.Θ.quotient_source`](../../CQL/Quotient/Spectrum.lean#L77)
- [`CQL.Cycling.Robust.Θ.gap_source_line`](../../CQL/Quotient/Ranges.lean#L45)

### E.5.periodic-limit

Obligation · PDF 102 · TeX 5716–5717 · Proof 5726–5774

Every forward normalized trajectory off the stable line has omega-limit equal to the full range of one nonconstant all-time normalized solution with positive period.

- [`CQL.Cycling.Robust.Θ.gap_precompact`](../../CQL/Quotient/Trajectories.lean#L110)
- [`CQL.Cycling.Robust.Θ.gap_limit_excludes_zero`](../../CQL/Quotient/StableLine.lean#L52)
- [`CQL.PlanarLimit.poincare_bendixson`](../../CQL/Quotient/PoincareBendixson.lean#L88)
- [`CQL.Cycling.Robust.Θ.gap_periodic_limit`](../../CQL/Quotient/Periodic.lean#L36)
- [`CQL.Cycling.Robust.Θ.limit_eq_gap_image`](../../CQL/Quotient/Limits.lean#L38)
- [`CQL.Cycling.Robust.Θ.lift_gap_periodic_limit`](../../CQL/Quotient/Limits.lean#L62)
- [`CQL.Cycling.Robust.Θ.periodic_limit`](../../CQL/Quotient/Periodic.lean#L51)

### E.5.stable-line

Obligation · PDF 102 · TeX 5717–5721 · Proof 5726–5774

The set of initial valuations converging to the equilibrium under normalized learning is exactly its affine line of all real common shifts, with exponential decay of the shift.

- [`CQL.Cycling.Robust.Θ.line_formula`](../../CQL/Quotient/StableLine.lean#L79)
- [`CQL.Cycling.Robust.Θ.stable_iff_shift`](../../CQL/Quotient/StableLine.lean#L90)
- [`CQL.Cycling.Robust.Θ.stable_line`](../../CQL/Quotient/StableLine.lean#L113)

### E.5.robust-range

Obligation · PDF 102 · TeX 5722–5723 · Proof 5726–5774

All normalized conclusions preserve any common joint uniqueness and planar source range. A relatively open neighborhood of θ₊ and one inclusive finite threshold work simultaneously.

- [`CQL.Cycling.Robust.normalized_cycle_same_range`](../../CQL/Quotient/Periodic.lean#L73)
- [`CQL.Cycling.Robust.uniform_normalized_cycle`](../../CQL/Quotient/Periodic.lean#L83)

### E.5.centered-range

Obligation · PDF 102 · TeX 5724 · Proof 5726–5774

All normalized conclusions for the centered equal-mass table at every finite β &gt; 8, with both characteristic roots computed for every β ≥ 0.

- [`CQL.Cycling.Robust.centered_gap_roots`](../../CQL/Quotient/Ranges.lean#L94)
- [`CQL.Cycling.Robust.centered_normalized_cycle`](../../CQL/Quotient/Periodic.lean#L98)

## Setup.E.planar

Context · PDF 102 · TeX 5776–5786

Analytic field on a simply connected open planar domain with exactly one equilibrium there, a hyperbolic source. Applies to every nonconstant periodic orbit in the domain, hence also to those with compactly contained closed Jordan disk, and to nonempty compact internally chain transitive sets with their forward trajectories. No global completeness assumption.

- [`CQL.PeriodRegion.SourceField`](../../CQL/PeriodRegion/Source.lean#L20)
- [`CQL.ThreeArguments.no_open_family`](../../CQL/ThreeArguments/Planar.lean#L25)
- [`CQL.ThreeArguments.isolated_cycle`](../../CQL/ThreeArguments/Planar.lean#L33)
- [`CQL.ThreeArguments.internal_limit`](../../CQL/ThreeArguments/Planar.lean#L41)

## Lemma E.6

**Analytic source fields have no period annulus** · `E.6`

PDF 102 · TeX 5778–5787 · Proof 5788–5857

The analytic field with a unique hyperbolic source on a simply connected open planar domain admits no open period annulus. Every nonconstant periodic orbit is isolated from all distinct cycles meeting its neighborhood. Each nonempty compact internally chain transitive set equals the source singleton or one nonconstant periodic orbit. Simple connectivity supplies the required containment without a separate disk hypothesis.

- [`CQL.PeriodRegion.SourceField.no_annulus`](../../CQL/PeriodRegion/NoAnnulus.lean#L53)
- [`CQL.PeriodRegion.SourceField.isolation`](../../CQL/PeriodRegion/Isolation.lean#L38)
- [`CQL.PlanarChains.classify`](../../CQL/PlanarChains/Conclusion.lean#L57)

### E.6.no-annulus

Obligation · PDF 102 · TeX 5780–5784 · Proof 5788–5857

For a real analytic planar field on a simply connected open domain with exactly one equilibrium, a hyperbolic source, the set of points with a positive return has empty interior. This excludes every open annulus foliated by periodic orbits.

- [`CQL.PeriodRegion.SourceField.no_open_returns`](../../CQL/PeriodRegion/NoAnnulus.lean#L26)
- [`CQL.PeriodRegion.SourceField.no_annulus`](../../CQL/PeriodRegion/NoAnnulus.lean#L53)

### E.6.isolation

Obligation · PDF 102 · TeX 5784–5785 · Proof 5788–5857

For the same fields, every nonconstant periodic image has an open neighborhood inside the domain meeting no other periodic image. This includes arbitrary positive periods and excludes even a single visit by another periodic orbit.

- [`CQL.PeriodRegion.SourceField.isolation`](../../CQL/PeriodRegion/Isolation.lean#L38)

### E.6.ict-classification

Obligation · PDF 102 · TeX 5785–5786 · Proof 5788–5857

For every analytic planar field on a simply connected open domain with precisely one equilibrium, a hyperbolic source, every nonempty compact internally chain transitive subset of the domain equals that singleton or the entire range of one nonconstant periodic solution in the domain with positive period. Only actual forward solutions from the set are used.

- [`CQL.PlanarChains.classify`](../../CQL/PlanarChains/Conclusion.lean#L57)

## Extra.E.annulus

Argument step · PDF 102–103 · TeX 5788–5867

The actual Jordan disks enclose the unique hyperbolic source and one common closed outward neighborhood. Cofinal inward sequences, both Hausdorff bounds for the intersection frontier, signed invariance, internal chains and continuation at a periodic boundary are proved. The earlier analytic isolation, compact chain classification and projected applications on the plane and open square, including physical exclusion in the cycling ranges, are retained.

- [`CQL.NestedDisks.Cycle.ofPeriodic`](../../CQL/NestedDisks/Cycle.lean#L35)
- [`CQL.NestedDisks.Cycle.simple`](../../CQL/NestedDisks/Application.lean#L26)
- [`CQL.NestedDisks.Cycle.components`](../../CQL/NestedDisks/Components.lean#L106)
- [`CQL.NestedDisks.Cycle.separation`](../../CQL/NestedDisks/Components.lean#L145)
- [`CQL.NestedDisks.Cycle.boundary`](../../CQL/NestedDisks/Cycle.lean#L74)
- [`CQL.NestedDisks.Cycle.interior_disk`](../../CQL/NestedDisks/Cycle.lean#L90)
- [`CQL.NestedDisks.Cycle.closure_inner`](../../CQL/NestedDisks/Cycle.lean#L99)
- [`CQL.NestedDisks.Cycle.convex_container`](../../CQL/NestedDisks/Application.lean#L56)
- [`CQL.NestedDisks.Cycle.subset`](../../CQL/NestedDisks/Cycle.lean#L58)
- [`CQL.NestedDisks.Cycle.disjoint`](../../CQL/NestedDisks/Cycle.lean#L70)
- [`CQL.NestedDisks.Cycle.same_disk`](../../CQL/NestedDisks/Order.lean#L32)
- [`CQL.NestedDisks.Cycle.encloses`](../../CQL/NestedDisks/Enclosure.lean#L83)
- [`CQL.NestedDisks.Cycle.nested`](../../CQL/NestedDisks/Enclosure.lean#L113)
- [`CQL.NestedDisks.source_region`](../../CQL/NestedDisks/Source.lean#L108)
- [`CQL.NestedDisks.sublevel_backward`](../../CQL/NestedDisks/Source.lean#L61)
- [`CQL.NestedDisks.sublevel_exit`](../../CQL/NestedDisks/Source.lean#L81)
- [`CQL.NestedDisks.common_neighborhood`](../../CQL/NestedDisks/Application.lean#L125)
- [`CQL.NestedDisks.cofinal_open`](../../CQL/NestedDisks/Cofinal.lean#L79)
- [`CQL.NestedDisks.frontier_estimates`](../../CQL/NestedDisks/Frontiers.lean#L60)
- [`CQL.NestedDisks.frontier_convergence`](../../CQL/NestedDisks/Frontiers.lean#L97)
- [`CQL.NestedDisks.periodic_limit`](../../CQL/NestedDisks/Chains.lean#L47)
- [`CQL.NestedDisks.boundary_limit`](../../CQL/NestedDisks/Limit.lean#L44)
- [`CQL.NestedDisks.return_identity`](../../CQL/NestedDisks/Continuation.lean#L36)
- [`CQL.NestedDisks.continue_inward`](../../CQL/NestedDisks/Continuation.lean#L102)
- [`CQL.NestedDisks.extend_family`](../../CQL/NestedDisks/Application.lean#L63)
- [`CQL.NestedDisks.classify`](../../CQL/NestedDisks/Application.lean#L107)
- [`CQL.NestedDisks.nested_limit`](../../CQL/NestedDisks/Application.lean#L146)
- [`CQL.NestedDisks.minimum`](../../CQL/NestedDisks/Application.lean#L172)
- [`CQL.NestedDisks.no_open_family`](../../CQL/NestedDisks/Application.lean#L193)

## Setup.E.binary

Context · PDF 103–104 · TeX 5870–5893

Equation (E.27) holds on all six binary incidences. Distinct supported incidences yield distinct objective arms, with their assigned point laws, bounded second moments within each economy, a fixed implementation and the prescribed reduced table.

- [`CQL.ExtraCycle.singleton_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L61)
- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.Objective.row_image`](../../CQL/Examples/ExtraCycleObjective.lean#L37)
- [`CQL.ExtraCycle.Objective.one_representative`](../../CQL/Examples/ExtraCycleObjective.lean#L49)
- [`CQL.ExtraCycle.Objective.mass_pos`](../../CQL/Examples/ExtraCycleObjective.lean#L67)
- [`CQL.ExtraCycle.Objective.class_mass`](../../CQL/Examples/ExtraCycleObjective.lean#L115)
- [`CQL.ExtraCycle.Objective.reduction`](../../CQL/Examples/ExtraCycleObjective.lean#L138)
- [`CQL.ExtraCycle.Objective.rewards`](../../CQL/Examples/ExtraCycleObjective.lean#L163)
- [`CQL.ExtraCycle.Objective.moments`](../../CQL/Examples/ExtraCycleObjective.lean#L167)
- [`CQL.ExtraCycle.Objective.sampling`](../../CQL/Examples/ExtraCycleObjective.lean#L176)
- [`CQL.uniformKernel`](../../CQL/Core/ObjectiveMenu.lean#L55)

## Extra.E.symmetric

Example · PDF 103–104 · TeX 5870–5936

Lines 5870–5936 combine the deterministic implementation with E.7 and E.8 in full. They give linear instability for each specified support above its own threshold. No periodicity or uniqueness claim is included.

- [`CQL.ExtraCycle.singleton_support`](../../CQL/Examples/ExtraCycleTree.lean#L143)
- [`CQL.ExtraCycle.singleton_mass`](../../CQL/Examples/ExtraCycleTree.lean#L162)
- [`CQL.ExtraCycle.singleton_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L61)
- [`CQL.ExtraCycle.ternary_support`](../../CQL/Examples/ExtraCycleTree.lean#L153)
- [`CQL.ExtraCycle.ternary_mass`](../../CQL/Examples/ExtraCycleTree.lean#L169)
- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.Objective.one_representative`](../../CQL/Examples/ExtraCycleObjective.lean#L49)
- [`CQL.ExtraCycle.Objective.reduction`](../../CQL/Examples/ExtraCycleObjective.lean#L138)
- [`CQL.ExtraCycle.Objective.moments`](../../CQL/Examples/ExtraCycleObjective.lean#L167)
- [`CQL.ExtraCycle.Objective.sampling`](../../CQL/Examples/ExtraCycleObjective.lean#L176)
- [`CQL.ExtraCycle.intermediate_singletons`](../../CQL/Examples/ExtraCycleSpectrum.lean#L165)
- [`CQL.ExtraCycle.ternary_without_singletons`](../../CQL/Examples/ExtraCycleSpectrum.lean#L173)
- [`CQL.ExtraCycle.ternary_half`](../../CQL/Examples/ExtraCycleSpectrum.lean#L189)

## Proposition E.7

**Intermediate singleton payoffs** · `E.7`

PDF 104 · TeX 5895–5914 · Proof 5938–5985

For −1 &lt; z &lt; 0, all six binary or singleton menus have mass 1/6. At each finite β ≥ 0 the displayed equilibrium has (E.28) and the two additional relative joint roots. Both fields are linearly unstable for β &gt; −16/(3z).

- [`CQL.ExtraCycle.singleton_support`](../../CQL/Examples/ExtraCycleTree.lean#L143)
- [`CQL.ExtraCycle.singleton_mass`](../../CQL/Examples/ExtraCycleTree.lean#L162)
- [`CQL.ExtraCycle.singleton_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L61)
- [`CQL.ExtraCycle.intermediate_singletons`](../../CQL/Examples/ExtraCycleSpectrum.lean#L165)
- [`CQL.ExtraCycle.singleton_unstable`](../../CQL/Examples/ExtraCycleSpectrum.lean#L180)
- [`CQL.ExtraCycle.Spectra.expanding`](../../CQL/Examples/ExtraCycleSpectrum.lean#L144)

### E.7.equilibrium

Obligation · PDF 104 · TeX 5897–5903 · Proof 5938–5985

Every finite β ≥ 0 gives the SVE with vₛ = z/2 and xₛ = 1/3 on the specified six menus, stationary in both fields.

- [`CQL.ExtraCycle.singleton_support`](../../CQL/Examples/ExtraCycleTree.lean#L143)
- [`CQL.ExtraCycle.singleton_mass`](../../CQL/Examples/ExtraCycleTree.lean#L162)
- [`CQL.ExtraCycle.singleton_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L61)
- [`CQL.ExtraCycle.singleton_equilibrium`](../../CQL/Examples/ExtraCycleDerivative.lean#L163)

### E.7.normalized-spectrum

Obligation · PDF 104 · TeX 5904–5910 · Proof 5938–5985

The normalized derivative has complex roots −1 and −1−3zβ/16 ± i·√3·β/8 with algebraic multiplicities, including β = 0.

- [`CQL.ExtraCycle.singleton_derivative`](../../CQL/Examples/ExtraCycleDerivative.lean#L233)
- [`CQL.ExtraCycle.singleton_spectra`](../../CQL/Examples/ExtraCycleSpectrum.lean#L111)

### E.7.joint-spectrum

Obligation · PDF 104 · TeX 5911–5912 · Proof 5938–5985

On the zero-sum frequency tangent the harmonic derivative adds exactly two copies of −1 to (E.28).

- [`CQL.ExtraCycle.singleton_spectra`](../../CQL/Examples/ExtraCycleSpectrum.lean#L111)

### E.7.instability

Obligation · PDF 104 · TeX 5912–5913 · Proof 5938–5985

For −1 &lt; z &lt; 0 and β &gt; −16/(3z), two roots have positive real part for each field. Equality gives zero expanding roots.

- [`CQL.ExtraCycle.intermediate_singletons`](../../CQL/Examples/ExtraCycleSpectrum.lean#L165)
- [`CQL.ExtraCycle.singleton_threshold`](../../CQL/Examples/ExtraCycleSpectrum.lean#L153)
- [`CQL.ExtraCycle.singleton_unstable`](../../CQL/Examples/ExtraCycleSpectrum.lean#L180)
- [`CQL.ExtraCycle.Spectra.expanding`](../../CQL/Examples/ExtraCycleSpectrum.lean#L144)

## Proposition E.8

**A ternary menu without singleton menus** · `E.8`

PDF 104 · TeX 5916–5936 · Proof 5938–5985

Each of the three binary menus and the full menu has mass 1/4. For every h &gt; 0 and finite β ≥ 0 the displayed SVE has (E.29) and two additional relative joint roots. Both fields are linearly unstable above 64/(3h), including the h = 1/2 example.

- [`CQL.ExtraCycle.ternary_support`](../../CQL/Examples/ExtraCycleTree.lean#L153)
- [`CQL.ExtraCycle.ternary_mass`](../../CQL/Examples/ExtraCycleTree.lean#L169)
- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.ternary_without_singletons`](../../CQL/Examples/ExtraCycleSpectrum.lean#L173)
- [`CQL.ExtraCycle.ternary_unstable`](../../CQL/Examples/ExtraCycleSpectrum.lean#L184)
- [`CQL.ExtraCycle.Spectra.expanding`](../../CQL/Examples/ExtraCycleSpectrum.lean#L144)
- [`CQL.ExtraCycle.ternary_half`](../../CQL/Examples/ExtraCycleSpectrum.lean#L189)

### E.8.equilibrium

Obligation · PDF 104 · TeX 5918–5924 · Proof 5938–5985

Every finite β ≥ 0 gives the SVE with vₛ = h/4 and xₛ = 1/3 on the four prescribed menus, with no singletons and both drifts zero.

- [`CQL.ExtraCycle.ternary_support`](../../CQL/Examples/ExtraCycleTree.lean#L153)
- [`CQL.ExtraCycle.ternary_mass`](../../CQL/Examples/ExtraCycleTree.lean#L169)
- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.ternary_equilibrium`](../../CQL/Examples/ExtraCycleDerivative.lean#L167)

### E.8.normalized-spectrum

Obligation · PDF 104 · TeX 5925–5931 · Proof 5938–5985

The normalized derivative has complex roots −1 and −1+3hβ/64 ± 3i·√3·β/16 with algebraic multiplicities at every finite β ≥ 0.

- [`CQL.ExtraCycle.ternary_derivative`](../../CQL/Examples/ExtraCycleDerivative.lean#L238)
- [`CQL.ExtraCycle.ternary_spectra`](../../CQL/Examples/ExtraCycleSpectrum.lean#L121)

### E.8.joint-instability

Obligation · PDF 104 · TeX 5932–5933 · Proof 5938–5985

The relative joint derivative adds exactly two copies of −1 to (E.29). Both fields have two expanding roots for h &gt; 0 and β &gt; 64/(3h).

- [`CQL.ExtraCycle.ternary_spectra`](../../CQL/Examples/ExtraCycleSpectrum.lean#L121)
- [`CQL.ExtraCycle.ternary_threshold`](../../CQL/Examples/ExtraCycleSpectrum.lean#L158)
- [`CQL.ExtraCycle.ternary_unstable`](../../CQL/Examples/ExtraCycleSpectrum.lean#L184)
- [`CQL.ExtraCycle.Spectra.expanding`](../../CQL/Examples/ExtraCycleSpectrum.lean#L144)

### E.8.intermediate-payoff

Obligation · PDF 104 · TeX 5933–5935 · Proof 5938–5985

The common ternary prize h = 1/2 lies strictly between −1 and 1. Its threshold is 128/3 and the strict comparison determines the count for both fields at vₛ = 1/8.

- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.ternary_half`](../../CQL/Examples/ExtraCycleSpectrum.lean#L189)

## Extra.E.jointproof

Argument step · PDF 104–105 · TeX 5938–5985

For nonnegative a,b,c with 3a+3b+c = 1, the positive-mass support gives Λ, R, V, all entries of Dg and its roots, the normalized roots and two additional relative joint roots. Both specializations follow, including collisions.

- [`CQL.ExtraCycle.mem_support`](../../CQL/Examples/ExtraCycleTree.lean#L86)
- [`CQL.ExtraCycle.mass0_tree`](../../CQL/Examples/ExtraCycleTree.lean#L119)
- [`CQL.ExtraCycle.payoff_tree`](../../CQL/Examples/ExtraCycleTree.lean#L127)
- [`CQL.ExtraCycle.tied_choice`](../../CQL/Examples/ExtraCycleDerivative.lean#L75)
- [`CQL.ExtraCycle.propensity_formula`](../../CQL/Examples/ExtraCycleDerivative.lean#L97)
- [`CQL.ExtraCycle.tied_propensity`](../../CQL/Examples/ExtraCycleDerivative.lean#L105)
- [`CQL.ExtraCycle.tied_reward`](../../CQL/Examples/ExtraCycleDerivative.lean#L111)
- [`CQL.ExtraCycle.tied_assessment`](../../CQL/Examples/ExtraCycleDerivative.lean#L129)
- [`CQL.ExtraCycle.stationary`](../../CQL/Examples/ExtraCycleDerivative.lean#L154)
- [`CQL.ExtraCycle.tied_derivative`](../../CQL/Examples/ExtraCycleDerivative.lean#L204)
- [`CQL.ExtraCycle.assessment_roots`](../../CQL/Examples/ExtraCycleSpectrum.lean#L72)
- [`CQL.ExtraCycle.normalized_roots`](../../CQL/Examples/ExtraCycleSpectrum.lean#L82)
- [`CQL.ExtraCycle.common_spectra`](../../CQL/Examples/ExtraCycleSpectrum.lean#L100)
- [`CQL.ExtraCycle.singleton_coefficients`](../../CQL/Examples/ExtraCycleDerivative.lean#L223)
- [`CQL.ExtraCycle.ternary_coefficients`](../../CQL/Examples/ExtraCycleDerivative.lean#L228)
- [`CQL.fderiv_relativeJointDrift`](../../CQL/Dynamics/RelativeJointDynamics.lean#L92)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)

## Corollary E.9

**Robustness on each fixed menu support** · `E.9`

PDF 105 · TeX 5987–5995 · Proof 5996–6031

For every −1 &lt; z &lt; 0 and every h &gt; 0, each respective fixed support admits a relatively open neighborhood of its center in the full probability and incidence-payoff space and one finite positive cutoff. Every tree there has a branch of linearly unstable SVE in both fields at all finite sensitivities at or above the cutoff.

- [`CQL.ExtraCycle.singleton_family`](../../CQL/Examples/ExtraCycleOpen.lean#L18)
- [`CQL.ExtraCycle.ternary_family`](../../CQL/Examples/ExtraCycleOpen.lean#L25)

### E.9.unstable-branch

Obligation · PDF 105 · TeX 5989–5994 · Proof 5996–6031

One analytic score map and a common inclusive threshold per center yield actual SVE with a conjugate pair of positive real part for the normalized and intrinsic harmonic derivatives. The remaining roots are one and three copies of −1 respectively. No global uniqueness is claimed.

- [`CQL.ExtraCycle.singleton_family`](../../CQL/Examples/ExtraCycleOpen.lean#L18)
- [`CQL.ExtraCycle.ternary_family`](../../CQL/Examples/ExtraCycleOpen.lean#L25)
- [`CQL.Scaled.Family`](../../CQL/Equilibrium/ScaledInstability.lean#L54)
- [`CQL.Scaled.UnstablePair`](../../CQL/Equilibrium/ScaledInstability.lean#L32)

## Extra.E.scaled

Argument step · PDF 105 · TeX 5996–6031

The anchored analytic equation gives the scaled relative scores through zero inverse sensitivity. The invertible central block, product neighborhood, strict trace and discriminant tests and exact characteristic roots give one unstable branch on the uniform tail for each support.

- [`CQL.Scaled.equation_data`](../../CQL/Equilibrium/ScaledEquation.lean#L38)
- [`CQL.Scaled.equation_analytic`](../../CQL/Equilibrium/ScaledEquation.lean#L45)
- [`CQL.Scaled.equation_derivative`](../../CQL/Equilibrium/ScaledEquation.lean#L57)
- [`CQL.Scaled.regular_of_plane`](../../CQL/Equilibrium/ScaledRelative.lean#L56)
- [`CQL.Scaled.analytic_scores`](../../CQL/Equilibrium/ScaledBranch.lean#L26)
- [`CQL.Scaled.transfer`](../../CQL/Equilibrium/ScaledLimits.lean#L31)
- [`CQL.Scaled.scaled_derivative`](../../CQL/Equilibrium/ScaledDerivative.lean#L32)
- [`CQL.Scaled.continuous_plane`](../../CQL/Equilibrium/ScaledInstability.lean#L23)
- [`CQL.Scaled.circulant_plane`](../../CQL/Equilibrium/ScaledCirculant.lean#L18)
- [`CQL.Scaled.relative_roots`](../../CQL/Equilibrium/ScaledSpectrum.lean#L55)
- [`CQL.Scaled.pair_parts`](../../CQL/Equilibrium/ScaledFocus.lean#L25)
- [`CQL.Scaled.pair_roots`](../../CQL/Equilibrium/ScaledFocus.lean#L59)
- [`CQL.Scaled.unstable`](../../CQL/Equilibrium/ScaledInstability.lean#L40)
- [`CQL.Scaled.family`](../../CQL/Equilibrium/ScaledInstability.lean#L62)
- [`CQL.Scaled.circulant_family`](../../CQL/Equilibrium/ScaledCirculant.lean#L26)
- [`CQL.ExtraCycle.singleton_family`](../../CQL/Examples/ExtraCycleOpen.lean#L18)
- [`CQL.ExtraCycle.ternary_family`](../../CQL/Examples/ExtraCycleOpen.lean#L25)
