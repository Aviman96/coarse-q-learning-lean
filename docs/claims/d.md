# Appendix D

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

14 named statements · 101 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Lemma D.1](#lemma-d1) · [Theorem D.2](#theorem-d2) · [Remark D.3](#remark-d3) · [Theorem D.4](#theorem-d4) · [Proposition D.5](#proposition-d5) · [Proposition D.6](#proposition-d6) · [Corollary D.7](#corollary-d7) · [Proposition D.8](#proposition-d8) · [Lemma D.9](#lemma-d9) · [Lemma D.10](#lemma-d10) · [Theorem D.11](#theorem-d11) · [Proposition D.12](#proposition-d12) · [Proposition D.13](#proposition-d13) · [Proposition D.14](#proposition-d14)

## Extra.D.full

Context · PDF 23 · TeX 875–883

With all nonempty menus supported, equal singleton probabilities and weak inclusion monotonicity, all VE tie for z above 2M₀/q².

- [`CQL.HighSingleton.MonotoneMenus`](../../CQL/Equilibrium/SingletonMassGap.lean#L15)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)

## Setup.D

Context · PDF 78–79 · TeX 4112–4137

Finite positive support covering every class, positive propensities and conditional assessment, incident extrema and the possibly degenerate box, normalized drift and coefficient-one joint field on positive simplex frequencies.

- [`CQL.Feedback.supportAndBox`](../../CQL/Feedback/Box.lean#L23)
- [`CQL.Feedback.conditionalAssessment`](../../CQL/Feedback/Box.lean#L37)
- [`CQL.Feedback.fields`](../../CQL/Feedback/Box.lean#L55)

## Lemma D.1

**Derivative and row-sum identities** · `D.1`

PDF 79 · TeX 4139–4155 · Proof 4156–4165

Both cross-derivative formulas and both row sums hold for all finite sensitivities, with no restriction on singleton support.

- [`CQL.assessment_partial_eq_sum`](../../CQL/Equilibrium/Derivatives.lean#L202)
- [`CQL.assessment_partial_eq_neg_cov`](../../CQL/Equilibrium/Derivatives.lean#L214)
- [`CQL.fderiv_assessment_one`](../../CQL/Equilibrium/Derivatives.lean#L140)
- [`CQL.sum_assessment_partial`](../../CQL/Equilibrium/Derivatives.lean#L261)
- [`CQL.fderiv_normalizedDrift_one`](../../CQL/Equilibrium/Derivatives.lean#L155)
- [`CQL.sum_normalizedDrift_partial`](../../CQL/Equilibrium/Derivatives.lean#L267)

### D.1.cross-derivative

Obligation · PDF 79 · TeX 4141–4146 · Proof 4156–4165

The off-diagonal derivative is β divided by propensity times the supported sum of mass, both shares and assessment minus payoff.

- [`CQL.assessment_partial_eq_sum`](../../CQL/Equilibrium/Derivatives.lean#L202)

### D.1.covariance

Obligation · PDF 79 · TeX 4147–4153 · Proof 4156–4165

The derivative is negative β times the payoff–rival-share covariance under the focal conditional weights, including zero rival shares outside menus.

- [`CQL.assessment_partial_eq_neg_cov`](../../CQL/Equilibrium/Derivatives.lean#L214)

### D.1.assessment-row-sums

Obligation · PDF 79 · TeX 4153–4154 · Proof 4156–4165

The assessment derivative annihilates the all-ones vector at every valuation and finite sensitivity.

- [`CQL.fderiv_assessment_one`](../../CQL/Equilibrium/Derivatives.lean#L140)
- [`CQL.sum_assessment_partial`](../../CQL/Equilibrium/Derivatives.lean#L261)

### D.1.drift-row-sums

Obligation · PDF 79 · TeX 4154 · Proof 4156–4165

Every row of the normalized drift derivative sums to −1, including at zero sensitivity.

- [`CQL.fderiv_normalizedDrift_one`](../../CQL/Equilibrium/Derivatives.lean#L155)
- [`CQL.sum_normalizedDrift_partial`](../../CQL/Equilibrium/Derivatives.lean#L267)

## Theorem D.2

**Corrective feedback: both dynamics and arbitrary initial values** · `D.2`

PDF 79 · TeX 4167–4182 · Proof 4183–4276

Nonpositive off-diagonal covariances on the box give uniqueness, global stability for both flows, in-box normalized contraction and almost-sure harmonic convergence.

- [`CQL.CovarianceOnBox.correctiveDynamics`](../../CQL/Dynamics/CorrectiveFeedback.lean#L72)
- [`CQL.CovarianceOnBox.existsUnique_isSVE`](../../CQL/Dynamics/CorrectiveEquilibrium.lean#L26)
- [`CQL.CovarianceOnBox.joint_stable`](../../CQL/Dynamics/CorrectiveFeedback.lean#L61)
- [`CQL.CovarianceOnBox.normalized_stable`](../../CQL/Dynamics/CorrectiveValuations.lean#L77)
- [`CQL.CovarianceOnBox.normalizedContraction`](../../CQL/Dynamics/CorrectiveContraction.lean#L36)
- [`CQL.Probability.ObjectiveSampling.corrective_harmonic_convergence`](../../CQL/Probability/CorrectiveConvergence.lean#L26)

### D.2.unique-sve

Obligation · PDF 79 · TeX 4169–4170 · Proof 4183–4276

The covariance hypothesis on the closed payoff box yields exactly one SVE for the fixed tree and sensitivity.

- [`CQL.CovarianceOnBox.existsUnique_isSVE`](../../CQL/Dynamics/CorrectiveEquilibrium.lean#L26)

### D.2.joint-global

Obligation · PDF 79 · TeX 4171–4173 · Proof 4183–4276

The SVE and its propensity are globally asymptotically stable under the joint flow from all finite values and positive simplex frequencies.

- [`CQL.CovarianceOnBox.joint_stable`](../../CQL/Dynamics/CorrectiveFeedback.lean#L61)

### D.2.normalized-global

Obligation · PDF 79 · TeX 4171–4173 · Proof 4183–4276

The SVE is globally asymptotically stable under the normalized flow on the full valuation space.

- [`CQL.CovarianceOnBox.normalized_stable`](../../CQL/Dynamics/CorrectiveValuations.lean#L77)

### D.2.normalized-contraction

Obligation · PDF 79 · TeX 4174–4178 · Proof 4183–4276

Two normalized paths starting in the payoff box satisfy the exact sup-norm contraction bound with factor exp(−t).

- [`CQL.CovarianceOnBox.normalizedContraction`](../../CQL/Dynamics/CorrectiveContraction.lean#L36)

### D.2.harmonic-convergence

Obligation · PDF 79 · TeX 4179–4181 · Proof 4183–4276

The physical harmonic process converges almost surely to the unique joint equilibrium under the box sign condition and maintained moments.

- [`CQL.Probability.ObjectiveSampling.corrective_harmonic_convergence`](../../CQL/Probability/CorrectiveConvergence.lean#L26)

## Extra.D.contract

Argument step · PDF 79–80 · TeX 4183–4276

Derivative comparison, positive joint rate bounds, exponential clipping error and frequency tracking establish convergence outside the box and transfer to the sampled path.

- [`CQL.CovarianceOnBox.shifted_norm_sub_le`](../../CQL/Dynamics/CorrectiveAssessment.lean#L80)
- [`CQL.CovarianceOnBox.error_le_of_box_approximation`](../../CQL/Dynamics/CorrectiveError.lean#L30)
- [`CQL.CovarianceOnBox.valuation_error_le`](../../CQL/Dynamics/CorrectiveValuations.lean#L29)
- [`CQL.CovarianceOnBox.joint_tendsto`](../../CQL/Dynamics/CorrectiveFeedback.lean#L34)
- [`CQL.CovarianceOnBox.correctiveDynamics`](../../CQL/Dynamics/CorrectiveFeedback.lean#L72)
- [`CQL.exists_jointRate_bounds_on_box`](../../CQL/Dynamics/JointRateBounds.lean#L75)
- [`CQL.norm_sub_payoffClip_le_exp`](../../CQL/Dynamics/PayoffClipping.lean#L98)
- [`CQL.Probability.ObjectiveSampling.corrective_harmonic_convergence`](../../CQL/Probability/CorrectiveConvergence.lean#L26)

## Remark D.3

**Box entry** · `D.3`

PDF 80 · TeX 4278–4284

Both fields preserve and attract the payoff box. A constant coordinate at its upper endpoint witnesses failure of finite-time entry.

- [`CQL.IsNormalizedTrajectoryOn.above_constantCoordinate`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L70)
- [`CQL.IsJointTrajectoryOn.above_constantCoordinate`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L84)
- [`CQL.IsNormalizedTrajectoryOn.outside_of_constantUpper`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L119)
- [`CQL.IsJointTrajectoryOn.outside_of_constantUpper`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L126)
- [`CQL.IsNormalizedTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L43)
- [`CQL.IsJointTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L56)

### D.3.no-finite-entry

Obligation · PDF 80 · TeX 4279–4283

Both flows stay strictly above a constant coordinate target at each finite time if started above it. A constant upper endpoint gives approach without box entry.

- [`CQL.IsNormalizedTrajectoryOn.above_constantCoordinate`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L70)
- [`CQL.IsJointTrajectoryOn.above_constantCoordinate`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L84)
- [`CQL.IsNormalizedTrajectoryOn.outside_of_constantUpper`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L119)
- [`CQL.IsJointTrajectoryOn.outside_of_constantUpper`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L126)

### D.3.attraction

Obligation · PDF 80 · TeX 4279

The distance of the valuation to the payoff box tends to zero for both fields from every admissible start.

- [`CQL.IsNormalizedTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L43)
- [`CQL.IsJointTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L56)

### D.3.invariance

Obligation · PDF 80 · TeX 4279

Valuations starting in the payoff box stay there under either field.

- [`CQL.IsNormalizedTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L43)
- [`CQL.IsJointTrajectoryOn.payoffBox_attraction_invariance`](../../CQL/Dynamics/PayoffBoxAttraction.lean#L56)

## Setup.D.high

Context · PDF 80–81 · TeX 4286–4313

Connectedness and at least two classes give competitive incidence for each class and 0&lt;Q&lt;1. The cutoffs use the unshifted incidence extrema and the attainable menu-wise maximum U₀.

- [`CQL.HighSingleton.Assumptions`](../../CQL/Equilibrium/HighSingleton.lean#L22)
- [`CQL.HighSingleton.competitive_nonempty`](../../CQL/Equilibrium/HighSingleton.lean#L33)
- [`CQL.HighSingleton.singletonProbability_range`](../../CQL/Equilibrium/HighShiftMixing.lean#L34)
- [`CQL.HighSingleton.covarianceCutoff`](../../CQL/Equilibrium/HighSingleton.lean#L47)
- [`CQL.HighSingleton.mixingCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L28)
- [`CQL.HighSingleton.highShiftCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L31)
- [`CQL.menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L60)
- [`CQL.welfare_pureProfile`](../../CQL/Welfare/EfficientGraph.lean#L93)
- [`CQL.welfare_le_menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L87)

## Extra.D.high

Argument step · PDF 80–81 · TeX 4286–4330

Above the December cutoff, the all-valuation covariance sign yields both stability assertions and almost sure physical convergence at each finite β.

- [`CQL.HighSingleton.highShiftCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L31)
- [`CQL.HighSingleton.assessment_bounds`](../../CQL/Equilibrium/HighSingleton.lean#L101)
- [`CQL.HighSingleton.covariance_signs`](../../CQL/Equilibrium/HighSingleton.lean#L136)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)

## Theorem D.4

**High singleton shifts** · `D.4`

PDF 81 · TeX 4315–4330 · Proof 4331–4373

At the exact December cutoff with strict inequality, unique finite SVE, both global stability claims, almost sure harmonic convergence and whole-path selection of a VE with a fully mixed competitive minimum menu hold.

- [`CQL.HighSingleton.highShiftCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L31)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)

### D.4.cutoff

Obligation · PDF 81 · TeX 4317–4318 · Proof 4331–4373

The exact maximum of zero, z\_cov and (U₀−a\_min)/(1−Q) is valid uniformly in finite nonnegative β for each larger fixed z.

- [`CQL.HighSingleton.highShiftCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L31)
- [`CQL.HighSingleton.covarianceCutoff`](../../CQL/Equilibrium/HighSingleton.lean#L47)
- [`CQL.HighSingleton.mixingCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L28)
- [`CQL.HighSingleton.singletonProbability_range`](../../CQL/Equilibrium/HighShiftMixing.lean#L34)
- [`CQL.menuWelfare`](../../CQL/Welfare/EfficientGraph.lean#L60)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)

### D.4.unique-sve

Obligation · PDF 81 · TeX 4318 · Proof 4331–4373

Every finite β including zero has exactly one fixed point and associated logit profile above the displayed cutoff.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.HighSingleton.isSVE_iff_covarianceBranch`](../../CQL/Dynamics/CovarianceSelection.lean#L87)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)

### D.4.joint-global

Obligation · PDF 81 · TeX 4319–4320 · Proof 4331–4373

The corresponding joint stationary point is Lyapunov stable with forward existence and attraction from the full positive simplex domain.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.CovarianceOnBox.joint_stable`](../../CQL/Dynamics/CorrectiveFeedback.lean#L61)

### D.4.normalized-global

Obligation · PDF 81 · TeX 4319–4320 · Proof 4331–4373

The same valuation is stationary and globally asymptotically stable for the normalized field from every finite initial valuation.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.CovarianceOnBox.normalized_stable`](../../CQL/Dynamics/CorrectiveValuations.lean#L77)

### D.4.harmonic-convergence

Obligation · PDF 81 · TeX 4320–4321 · Proof 4331–4373

All compatible physical draws under stationary second moments and arbitrary positive real prior counts give almost sure convergence of valuations and retained frequencies to the joint point.

- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)

### D.4.whole-path

Obligation · PDF 81 · TeX 4322–4323 · Proof 4331–4373

The unique branch and its complete logit profile converge at real sensitivity infinity to one VE without a genericity premise or external branch theorem.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.HighSingleton.selected_of_covariance`](../../CQL/Dynamics/CovarianceSelection.lean#L108)
- [`CQL.HighSingleton.continuous_covarianceBranch`](../../CQL/Dynamics/CovarianceSelection.lean#L93)
- [`CQL.HighSingleton.covariance_cluster_eq_of_pattern`](../../CQL/Dynamics/CovarianceSelection.lean#L36)

### D.4.full-row

Obligation · PDF 81 · TeX 4323–4329 · Proof 4331–4373

Every available class on the same supported competitive menu of global minimizers has positive limiting share.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)

### D.4.minimum-menu

Obligation · PDF 81 · TeX 4323–4329 · Proof 4331–4373

A frequently minimizing class has a positive competitive observation, and greediness makes every member of that menu a global minimizer.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)
- [`CQL.HighSingleton.minimum_competitive`](../../CQL/Equilibrium/HighShiftMixing.lean#L82)

## Extra.D.mixed

Argument step · PDF 81–82 · TeX 4331–4373

The unshifted menu payoff bound, competitive observation of each VE minimizer and limiting logit order prove simultaneous positivity and global minimality on one competitive menu.

- [`CQL.HighSingleton.minimum_le_shifted_menuWelfare`](../../CQL/Equilibrium/HighShiftMixing.lean#L66)
- [`CQL.HighSingleton.minimum_competitive`](../../CQL/Equilibrium/HighShiftMixing.lean#L82)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)

## Extra.D.cutoff

Support · PDF 82 · TeX 4375–4384

In the exact four-menu example z\_cov=0 and z\_mix=3. At equality the actual branch tends to constant 3 and the only competitive row has limiting shares (1/2,1/2,0).

- [`CQL.HighSingleton.Boundary.assumptions`](../../CQL/Examples/HighShiftBoundary.lean#L45)
- [`CQL.HighSingleton.Boundary.covariance_zero`](../../CQL/Examples/HighShiftBoundary.lean#L64)
- [`CQL.HighSingleton.Boundary.welfare`](../../CQL/Examples/HighShiftBoundary.lean#L78)
- [`CQL.HighSingleton.Boundary.exact_threshold`](../../CQL/Examples/HighShiftBoundary.lean#L109)
- [`CQL.HighSingleton.Boundary.finite_values`](../../CQL/Examples/HighShiftBoundary.lean#L176)
- [`CQL.HighSingleton.Boundary.equilibrium_values`](../../CQL/Examples/HighShiftBoundary.lean#L194)
- [`CQL.HighSingleton.Boundary.cutoff_binds`](../../CQL/Examples/HighShiftBoundary.lean#L223)

## Extra.D.group

Support · PDF 82 · TeX 4388–4399

Ratios use all nonempty groups. At fixed support and masses, the strict proper-group inequalities are equivalent to eventual joint success for each baseline table.

- [`CQL.HighSingleton.groupRatio`](../../CQL/Equilibrium/GroupMass.lean#L30)
- [`CQL.HighSingleton.minimumRatio`](../../CQL/Equilibrium/GroupThreshold.lean#L31)
- [`CQL.HighSingleton.ratioGap`](../../CQL/Equilibrium/GroupThreshold.lean#L46)
- [`CQL.HighSingleton.ratioGap_pos`](../../CQL/Equilibrium/GroupThreshold.lean#L49)
- [`CQL.HighSingleton.StrictGroups`](../../CQL/Equilibrium/GroupMass.lean#L32)
- [`CQL.HighSingleton.GroupConclusions`](../../CQL/Dynamics/GroupSelection.lean#L26)
- [`CQL.HighSingleton.strictGroups_iff_universal`](../../CQL/Dynamics/GroupSelection.lean#L80)
- [`CQL.HighSingleton.strictGroups_of_zero`](../../CQL/Dynamics/GroupSelection.lean#L62)

## Setup.D.groups

Context · PDF 82 · TeX 4388–4399

The exact supported singleton and contained-menu masses define r, with r(S)=Q and singleton ratios 1. The least strictly positive excess exists and the cutoff uses the full unshifted incidence range.

- [`CQL.HighSingleton.groupSingleton`](../../CQL/Equilibrium/GroupMass.lean#L22)
- [`CQL.HighSingleton.containedMass`](../../CQL/Equilibrium/GroupMass.lean#L24)
- [`CQL.HighSingleton.containedMass_pos`](../../CQL/Equilibrium/GroupMass.lean#L36)
- [`CQL.HighSingleton.groupRatio`](../../CQL/Equilibrium/GroupMass.lean#L30)
- [`CQL.HighSingleton.groupRatio_univ`](../../CQL/Equilibrium/GroupMass.lean#L68)
- [`CQL.HighSingleton.groupRatio_singleton`](../../CQL/Equilibrium/GroupMass.lean#L72)
- [`CQL.HighSingleton.groups`](../../CQL/Equilibrium/GroupThreshold.lean#L21)
- [`CQL.HighSingleton.minimumRatio`](../../CQL/Equilibrium/GroupThreshold.lean#L31)
- [`CQL.HighSingleton.largerGroups`](../../CQL/Equilibrium/GroupThreshold.lean#L36)
- [`CQL.HighSingleton.ratioGap`](../../CQL/Equilibrium/GroupThreshold.lean#L46)
- [`CQL.HighSingleton.ratioGap_pos`](../../CQL/Equilibrium/GroupThreshold.lean#L49)
- [`CQL.HighSingleton.minimumPayoff`](../../CQL/Equilibrium/GroupThreshold.lean#L58)
- [`CQL.HighSingleton.maximumPayoff`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L26)
- [`CQL.HighSingleton.payoffRange`](../../CQL/Equilibrium/GroupThreshold.lean#L59)
- [`CQL.HighSingleton.magnitude`](../../CQL/Equilibrium/HighSingletonTotal.lean#L16)
- [`CQL.HighSingleton.groupCutoff`](../../CQL/Equilibrium/GroupThreshold.lean#L60)

## Proposition D.5

**Groups of lowest-valued classes and total indifference** · `D.5`

PDF 82 · TeX 4401–4419 · Proof 4420–4483

All seven clauses hold, including general minimum groups, all-VE ties, selected full support, universal necessity and the separate equal-singleton monotone bounds.

- [`CQL.HighSingleton.lowest_minimizes`](../../CQL/Equilibrium/GroupThreshold.lean#L153)
- [`CQL.HighSingleton.group_indifference`](../../CQL/Equilibrium/GroupThreshold.lean#L172)
- [`CQL.HighSingleton.group_selection`](../../CQL/Dynamics/GroupSelection.lean#L33)
- [`CQL.HighSingleton.strictGroups_iff_universal`](../../CQL/Dynamics/GroupSelection.lean#L80)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)
- [`CQL.HighSingleton.highShift_monotone_limit`](../../CQL/Dynamics/HighShift.lean#L59)

### D.5.minimizing-group

Obligation · PDF 82 · TeX 4403–4404 · Proof 4420–4483

For every VE above Rπ/Δ, the full set of global valuation minimizers attains the smallest r among all nonempty groups. Ties of the group ratios are allowed.

- [`CQL.HighSingleton.lowest`](../../CQL/Equilibrium/GroupThreshold.lean#L145)
- [`CQL.HighSingleton.groupCutoff`](../../CQL/Equilibrium/GroupThreshold.lean#L60)
- [`CQL.HighSingleton.ratioGap_pos`](../../CQL/Equilibrium/GroupThreshold.lean#L49)
- [`CQL.HighSingleton.lowest_minimizes`](../../CQL/Equilibrium/GroupThreshold.lean#L153)
- [`CQL.HighSingleton.minimumRatio_le`](../../CQL/Equilibrium/GroupThreshold.lean#L33)

### D.5.group-indifference

Obligation · PDF 82 · TeX 4404–4410 · Proof 4420–4483

Strict q(A)&gt;Qm(A) for every nonempty proper group forces every VE to tie above Rπ/Δ alone.

- [`CQL.HighSingleton.StrictGroups`](../../CQL/Equilibrium/GroupMass.lean#L32)
- [`CQL.HighSingleton.group_indifference`](../../CQL/Equilibrium/GroupThreshold.lean#L172)

### D.5.group-full-support

Obligation · PDF 82 · TeX 4410–4412 · Proof 4420–4483

Above both Rπ/Δ and the December D.4 cutoff under (D.9), the whole unique SVE path converges to a VE with positive share on every supported incidence.

- [`CQL.HighSingleton.GroupConclusions`](../../CQL/Dynamics/GroupSelection.lean#L26)
- [`CQL.HighSingleton.group_selection`](../../CQL/Dynamics/GroupSelection.lean#L33)
- [`CQL.HighSingleton.logit_limit_group`](../../CQL/Equilibrium/GroupSupport.lean#L78)
- [`CQL.HighSingleton.group_positive`](../../CQL/Equilibrium/GroupSupport.lean#L91)

### D.5.universal-necessity

Obligation · PDF 82 · TeX 4413–4415 · Proof 4420–4483

At fixed masses the two conclusions eventually for each arbitrary baseline force (D.9). Thresholds may depend on the table and one positive shift at zero baseline already suffices for necessity.

- [`CQL.HighSingleton.withPayoffs`](../../CQL/Dynamics/GroupSelection.lean#L42)
- [`CQL.HighSingleton.strictGroups_iff_universal`](../../CQL/Dynamics/GroupSelection.lean#L80)
- [`CQL.HighSingleton.strictGroups_of_zero`](../../CQL/Dynamics/GroupSelection.lean#L62)
- [`CQL.HighSingleton.containedMass_lt_selection`](../../CQL/Equilibrium/GroupMass.lean#L124)

### D.5.monotone-full-support

Obligation · PDF 82 · TeX 4416–4418 · Proof 4420–4483

Under Assumption 3.2 above max(z₀,2M₀/q²), every available entry in the selected limiting profile is strictly positive.

- [`CQL.HighSingleton.highShift_monotone_limit`](../../CQL/Dynamics/HighShift.lean#L59)
- [`CQL.HighSingleton.cluster_positive`](../../CQL/Equilibrium/SingletonPositiveLimits.lean#L39)

### D.5.monotone-indifference

Obligation · PDF 82 · TeX 4416–4418 · Proof 4420–4483

Every ordinary VE has equal valuations under Assumption 3.2 for z&gt;2M₀/q² without an additional z₀ premise.

- [`CQL.HighSingleton.MonotoneMenus`](../../CQL/Equilibrium/SingletonMassGap.lean#L15)
- [`CQL.HighSingleton.magnitude`](../../CQL/Equilibrium/HighSingletonTotal.lean#L16)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)

### D.5.monotone-selection

Obligation · PDF 82 · TeX 4416–4418 · Proof 4420–4483

The entire unique path and profile converge to a totally indifferent VE above max(z₀,2M₀/q²) under Assumption 3.2.

- [`CQL.HighSingleton.highShift_monotone_limit`](../../CQL/Dynamics/HighShift.lean#L59)
- [`CQL.HighSingleton.selected_of_covariance`](../../CQL/Dynamics/CovarianceSelection.lean#L108)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)

## Extra.D.h

Support · PDF 83 · TeX 4485–4511

The covariance is the expected rival share times (h\_sr − g\_s), where h\_sr uses p/Z² weights. Absent pairs have zero covariance.

- [`CQL.displacedDenominator_pos`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L58)
- [`CQL.rivalExpectation_pos`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L90)
- [`CQL.displacedMean`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L51)
- [`CQL.displacedWeight`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L44)
- [`CQL.payoffCrowdingCovariance_eq`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L97)
- [`CQL.payoffCrowdingCovariance_nonpos_iff`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L106)
- [`CQL.payoffCrowdingCovariance_of_not_cooccurring`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L113)

## Proposition D.6

**A primitive sufficient condition** · `D.6`

PDF 83–84 · TeX 4513–4538 · Proof 4540–4559

The stated singleton and binary support plus primitive inequalities imply nonpositive covariance at every ambient valuation and every finite sensitivity.

- [`CQL.primitiveLowerBound`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L126)
- [`CQL.primitiveUpperBound`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L130)
- [`CQL.payoffCrowdingCovariance_nonpos_of_primitive_bounds`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L258)

### D.6.primitive-bound

Obligation · PDF 83–84 · TeX 4515–4537 · Proof 4540–4559

For each co-occurring ordered pair, the singleton lower bound dominating the binary and strict-superset upper bound suffices. Pairs without common menus have zero covariance.

- [`CQL.primitiveLowerBound`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L126)
- [`CQL.primitiveUpperBound`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L130)
- [`CQL.payoffCrowdingCovariance_nonpos_of_primitive_bounds`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L258)

## Extra.D.intermediate

Example · PDF 84–85 · TeX 4561–4670

The three-class example has center bounds 10/31 and 2/11, displaced-mean gap at least 48/341 and uniform SVE value 32/61. Uniform signed payoff comparisons cover both proper highest-group sizes. One joint neighborhood gives strict signs, indifference of all ordinary VE and positive limiting choices for the unique SVE.

- [`CQL.IntermediateSingleton.isCenter_tree`](../../CQL/Examples/IntermediateSingleton.lean#L61)
- [`CQL.IntermediateSingleton.lowerBound_eq`](../../CQL/Examples/IntermediateSingleton.lean#L149)
- [`CQL.IntermediateSingleton.upperBound_eq`](../../CQL/Examples/IntermediateSingleton.lean#L153)
- [`CQL.IntermediateSingleton.finite_bounds`](../../CQL/Examples/IntermediateSingleton.lean#L161)
- [`CQL.IntermediateSingleton.finite_center`](../../CQL/Examples/IntermediateSingleton.lean#L237)
- [`CQL.IntermediateSingleton.isSVE_iff`](../../CQL/Examples/IntermediateSingleton.lean#L276)
- [`CQL.IntermediateSingleton.signed_center`](../../CQL/Examples/IntermediateFaces.lean#L29)
- [`CQL.IntermediateSingleton.perturb_signed`](../../CQL/Examples/IntermediatePerturbation.lean#L56)
- [`CQL.IntermediateSingleton.on_neighborhood`](../../CQL/Examples/IntermediateOpen.lean#L28)

## Corollary D.7

**Intermediate singleton payoffs** · `D.7`

PDF 84 · TeX 4566–4585 · Proof 4587–4670

The seven-menu center has strict ordered-pair signs, unique SVE 32/61 and uniform rows at every finite sensitivity. One relatively open neighborhood of the masses and incidence payoffs preserves strict signs, equal valuations in every VE, finite SVE uniqueness and full limiting mixing at total indifference.

- [`CQL.IntermediateSingleton.isCenter_tree`](../../CQL/Examples/IntermediateSingleton.lean#L61)
- [`CQL.IntermediateSingleton.finite_center`](../../CQL/Examples/IntermediateSingleton.lean#L237)
- [`CQL.IntermediateSingleton.isSVE_iff`](../../CQL/Examples/IntermediateSingleton.lean#L276)
- [`CQL.IntermediateSingleton.on_neighborhood`](../../CQL/Examples/IntermediateOpen.lean#L28)

### D.7.center-signs

Obligation · PDF 84 · TeX 4568–4574 · Proof 4587–4670

At the seven-menu center, all distinct ordered pairs have strictly negative covariance at every valuation and finite sensitivity, including zero.

- [`CQL.IntermediateSingleton.isCenter_tree`](../../CQL/Examples/IntermediateSingleton.lean#L61)
- [`CQL.IntermediateSingleton.finite_center`](../../CQL/Examples/IntermediateSingleton.lean#L237)

### D.7.center-equilibrium

Obligation · PDF 84 · TeX 4574–4578 · Proof 4587–4670

At the center the unique SVE is the constant 32/61 and every supported row is uniform on its available entries.

- [`CQL.IntermediateSingleton.finite_center`](../../CQL/Examples/IntermediateSingleton.lean#L237)
- [`CQL.IntermediateSingleton.isSVE_iff`](../../CQL/Examples/IntermediateSingleton.lean#L276)

### D.7.robust-indifference

Obligation · PDF 84 · TeX 4578–4582 · Proof 4587–4670

Every ordinary VE in the common neighborhood has equal class valuations. Arbitrary menu-specific tie profiles, including zero shares, are admitted.

- [`CQL.IntermediateSingleton.all_equal_near`](../../CQL/Examples/IntermediateIndifference.lean#L38)
- [`CQL.IntermediateSingleton.on_neighborhood`](../../CQL/Examples/IntermediateOpen.lean#L28)

### D.7.robust-covariance

Obligation · PDF 84 · TeX 4578–4581 · Proof 4587–4670

Every distinct ordered pair has strictly negative conditional payoff-crowding covariance at every real valuation and every finite nonnegative sensitivity on the same joint parameter neighborhood.

- [`CQL.IntermediateSingleton.strict_near`](../../CQL/Examples/IntermediateCovariance.lean#L70)
- [`CQL.IntermediateSingleton.on_neighborhood`](../../CQL/Examples/IntermediateOpen.lean#L28)

### D.7.robust-limits

Obligation · PDF 84 · TeX 4582–4584 · Proof 4587–4670

For each primitive in that neighborhood the SVE is unique at each finite sensitivity. As sensitivity tends to infinity its entire valuation path converges to a constant vector and its logit profiles converge to a feasible profile positive on every incidence.

- [`CQL.Scaled.regular_of_strict`](../../CQL/Equilibrium/ScaledNonsingular.lean#L51)
- [`CQL.Scaled.full_mixing_near`](../../CQL/Equilibrium/ScaledLimits.lean#L79)
- [`CQL.IntermediateSingleton.on_neighborhood`](../../CQL/Examples/IntermediateOpen.lean#L28)

## Extra.D.nosingle

Example · PDF 85–86 · TeX 4672–4722

The supported-size covariance identity covers the no-singleton family. For the stated three-menu illustration D.2 now gives convergence from arbitrary initial valuations.

- [`CQL.SizeExchangeable`](../../CQL/Equilibrium/ExchangeableMenus.lean#L32)
- [`CQL.conditionalRivalShare_at_size`](../../CQL/Equilibrium/ExchangeableMenus.lean#L187)
- [`CQL.payoffCrowdingCovariance_eq_sizeCovariance`](../../CQL/Equilibrium/ExchangeableMenus.lean#L250)
- [`CQL.payoffCrowdingCovariance_nonpos_of_sizeExchangeable`](../../CQL/Equilibrium/ExchangeableMenus.lean#L315)
- [`CQL.ExchangeableThreeMenus.payoffCrowdingCovariance_nonpos`](../../CQL/Examples/ExchangeableMenus.lean#L92)
- [`CQL.ExchangeableThreeMenus.mem_payoffBox_iff`](../../CQL/Examples/ExchangeableMenus.lean#L104)
- [`CQL.CovarianceOnBox.correctiveDynamics`](../../CQL/Dynamics/CorrectiveFeedback.lean#L72)

## Proposition D.8

**Corrective feedback without singleton menus** · `D.8`

PDF 85–86 · TeX 4677–4692 · Proof 4694–4715

With exchangeable focal subsets by supported size and constant benchmark means, all required covariance signs hold on K at every finite sensitivity without singleton menus.

- [`CQL.payoffCrowdingCovariance_nonpos_of_sizeExchangeable`](../../CQL/Equilibrium/ExchangeableMenus.lean#L315)

### D.8.no-singletons

Obligation · PDF 85–86 · TeX 4679–4691 · Proof 4694–4715

Size conditioning preserves exchangeability. The nonincreasing focal payoff gives the required sign against every rival with no ordering against the common benchmark payoff.

- [`CQL.SizeExchangeable`](../../CQL/Equilibrium/ExchangeableMenus.lean#L32)
- [`CQL.conditionalRivalShare_at_size`](../../CQL/Equilibrium/ExchangeableMenus.lean#L187)
- [`CQL.payoffCrowdingCovariance_eq_sizeCovariance`](../../CQL/Equilibrium/ExchangeableMenus.lean#L250)
- [`CQL.payoffCrowdingCovariance_nonpos_of_sizeExchangeable`](../../CQL/Equilibrium/ExchangeableMenus.lean#L315)

## Setup.D.low

Context · PDF 86 · TeX 4724–4744

Under Assumption 3.1 the supported competitions, inclusion-minimal hitting family, mass minima, positive product δ and incidence range have the stated definitions. Every pure selector has D\_s ≥ q\_s &gt; 0 and, for every real z, a unique consistent valuation with baseline conditional mean between the extrema and slope q\_s/D\_s.

- [`CQL.LowPriority.low_data`](../../CQL/LowPriority/Selector.lean#L14)
- [`CQL.LowPriority.frozen_mass`](../../CQL/LowPriority/Selector.lean#L28)
- [`CQL.LowPriority.frozen_reward`](../../CQL/LowPriority/Selector.lean#L34)
- [`CQL.LowPriority.exposure`](../../CQL/LowPriority/Selector.lean#L40)
- [`CQL.LowPriority.unique_consistent`](../../CQL/LowPriority/Selector.lean#L55)
- [`CQL.profileRewardMass_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L36)

## Extra.D.priority

Argument step · PDF 86–87 · TeX 4724–4801

Positive singleton masses make pure consistency unique. The residual priority rule yields exact winners and both share margins, including the binary case. Genericity in the singleton coordinates suffices at fixed competitive payoffs.

- [`CQL.HighSingleton.selectorValues_balance`](../../CQL/Equilibrium/SingletonFrozen.lean#L30)
- [`CQL.HighSingleton.selection_pos_of_singletons`](../../CQL/Equilibrium/SingletonFrozen.lean#L14)
- [`CQL.HighSingleton.baseMean_range`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L20)
- [`CQL.HighSingleton.two_le_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L64)
- [`CQL.HighSingleton.exclusive_menu`](../../CQL/Equilibrium/SingletonHitting.lean#L51)
- [`CQL.HighSingleton.hitting_assignment`](../../CQL/Equilibrium/SingletonHittingAssignment.lean#L46)
- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)
- [`CQL.HighSingleton.binary_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L84)
- [`CQL.HighSingleton.binary_strict_order`](../../CQL/Dynamics/SingletonHitBranches.lean#L68)
- [`CQL.HighSingleton.binary_low_selection`](../../CQL/Probability/SingletonHitSelection.lean#L65)
- [`CQL.HighSingleton.genericSingletonPayoffs_full`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L45)
- [`CQL.HighSingleton.generic_singleton_ranking`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L53)
- [`CQL.HighSingleton.generic_hitting_equilibria`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L84)

## Lemma D.9

**Competitive winners from a minimal hitting set** · `D.9`

PDF 86 · TeX 4746–4758 · Proof 4759–4801

At fixed p all minimal transversals have selectors chosen before z with both share gaps at least q\_\* p\_\*. Each z below −R/δ gives distinct strict VE with the prescribed winners and outsider comparisons. There are at least two winner sets. A generic singleton vector gives strict total orders throughout a common negative tail.

- [`CQL.HighSingleton.two_le_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L64)
- [`CQL.HighSingleton.exclusive_menu`](../../CQL/Equilibrium/SingletonHitting.lean#L51)
- [`CQL.HighSingleton.hitting_assignment`](../../CQL/Equilibrium/SingletonHittingAssignment.lean#L46)
- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.hit_selector_ve`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L52)
- [`CQL.HighSingleton.hit_selectors_distinct`](../../CQL/Equilibrium/SingletonHitSelector.lean#L66)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)
- [`CQL.HighSingleton.genericSingletonPayoffs_full`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L45)
- [`CQL.HighSingleton.generic_singleton_ranking`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L53)
- [`CQL.HighSingleton.generic_hitting_equilibria`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L84)

### D.9.winner-selector

Obligation · PDF 86 · TeX 4748–4749 · Proof 4759–4801

Each member has a private competitive edge, so prioritizing the remaining members gives every member at least one competitive win and no outsider any. The resulting pure selector is independent of z.

- [`CQL.HighSingleton.exclusive_menu`](../../CQL/Equilibrium/SingletonHitting.lean#L51)
- [`CQL.HighSingleton.hitting_assignment`](../../CQL/Equilibrium/SingletonHittingAssignment.lean#L46)
- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.mem_competitiveWinners`](../../CQL/Equilibrium/SingletonHitSelector.lean#L16)

### D.9.share-gap

Obligation · PDF 86 · TeX 4749–4752 · Proof 4759–4801

The product of the minimum singleton mass and minimum competitive mass is positive. Losing a contested menu increases a later member's singleton share by at least this product. Every outsider has share one, giving the same margin even across classes with no common menu.

- [`CQL.HighSingleton.hittingGap_pos`](../../CQL/Equilibrium/SingletonHittingGap.lean#L16)
- [`CQL.HighSingleton.residual_decrement`](../../CQL/Equilibrium/SingletonHittingGap.lean#L48)
- [`CQL.HighSingleton.residual_gap`](../../CQL/Equilibrium/SingletonHittingGap.lean#L63)
- [`CQL.HighSingleton.insider_gap`](../../CQL/Equilibrium/SingletonHittingGap.lean#L85)
- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)

### D.9.strict-equilibrium

Obligation · PDF 86 · TeX 4752–4754 · Proof 4759–4801

The affine consistent values reverse the exposure comparisons at every z strictly below −R/δ. Each menu therefore has its designated unique winner and all members strictly outrank all outsiders, without a genericity premise.

- [`CQL.HighSingleton.selectorValues_balance`](../../CQL/Equilibrium/SingletonFrozen.lean#L30)
- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.strict_of_share_gap`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L43)
- [`CQL.HighSingleton.hit_selector_ve`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L52)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)

### D.9.multiple-winner-sets

Obligation · PDF 86 · TeX 4754–4755 · Proof 4759–4801

Erasing a class still meets every competitive menu. Minimizing again while excluding a member of the first minimal set gives another. The construction realizes all these distinct sets with distinct valuations for each qualifying shift.

- [`CQL.HighSingleton.hits_erase`](../../CQL/Equilibrium/SingletonHitting.lean#L28)
- [`CQL.HighSingleton.hits_contains_minimal`](../../CQL/Equilibrium/SingletonHitting.lean#L36)
- [`CQL.HighSingleton.two_le_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L64)
- [`CQL.HighSingleton.hit_selectors_distinct`](../../CQL/Equilibrium/SingletonHitSelector.lean#L66)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)

### D.9.generic-order

Obligation · PDF 86 · TeX 4755–4757 · Proof 4759–4801

Only the baseline singleton coordinates vary. At each fixed p and fixed competitive table a dense open full-measure set makes every constructed valuation injective on one negative shift tail. Equal singleton shares are allowed.

- [`CQL.HighSingleton.resetSingletons_payoff`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L18)
- [`CQL.HighSingleton.genericSingletonPayoffs_full`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L45)
- [`CQL.HighSingleton.generic_singleton_ranking`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L53)
- [`CQL.HighSingleton.generic_hitting_equilibria`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L84)
- [`CQL.separatedCoordinates_generic`](../../CQL/Math/CoordinateSeparation.lean#L44)

## Lemma D.10

**Refinement of menu-wise strict VE** · `D.10`

PDF 87 · TeX 4803–4808 · Proof 4809–4811

Under singleton support each VE with unique winners within menus has a locally unique nearby SVE at every sufficiently large β. These form a continuous tail converging to the given VE, locally exponentially stable under both dynamics. Winners in different menus may have equal values.

- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.coversClasses_of_fullSingletons`](../../CQL/Equilibrium/CoveredPersistence.lean#L84)
- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)
- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.menu_equilibria_finite`](../../CQL/Dynamics/SingletonMenuBranches.lean#L18)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)

### D.10.local-uniqueness

Obligation · PDF 87 · TeX 4805–4806 · Proof 4809–4811

For every strict limit one fixed neighborhood contains exactly one SVE for each sufficiently large β. Any competing choice of SVE with that limit coincides eventually. Upper hemicontinuity also gives continuity of the branch on a tail.

- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)

### D.10.convergence

Obligation · PDF 87 · TeX 4806–4807 · Proof 4809–4811

The selected SVE converge in valuation space to the specified menu-wise strict VE as β tends to infinity along the whole tail. Singleton support supplies coverage even with ties between menus.

- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)

### D.10.joint-stability

Obligation · PDF 87 · TeX 4806–4807 · Proof 4809–4811

Each nearby SVE gives an exponential estimate for all admissible joint trajectories near its valuation and induced propensity. The local constants may depend on the sensitivity.

- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)

### D.10.normalized-stability

Obligation · PDF 87 · TeX 4806–4807 · Proof 4809–4811

The same nearby roots and the same sufficiently high sensitivity tail give local exponential stability for the normalized valuation dynamics.

- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)

## Theorem D.11

**Low shifts and stability of SVE** · `D.11`

PDF 87 · TeX 4813–4828 · Proof 4829–4925

For every fixed z &lt; −R/δ the common sensitivity tail gives local exponential stability in both fields at all strict branches, expansion elsewhere, at least h stable, h−1 expanding and 2h−1 total SVE, and positive harmonic capture for each stable SVE from every admissible prior. For each fixed mass vector, generic incidence baselines also give the two geometric conclusions for every sufficiently negative shift.

- [`CQL.ShiftGraph.low_shifts`](../../CQL/ShiftGraph/Application.lean#L37)
- [`CQL.ShiftGraph.low_shift_realization`](../../CQL/ShiftGraph/Application.lean#L57)
- [`CQL.ShiftGraph.generic_components`](../../CQL/ShiftGraph/Application.lean#L24)

### D.11.joint-stability

Obligation · PDF 87 · TeX 4815–4817 · Proof 4829–4925

For every fixed admissible z there is one threshold for all strict limits. Every corresponding joint equilibrium on this tail is locally exponentially stable on the positive simplex domain.

- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)

### D.11.normalized-stability

Obligation · PDF 87 · TeX 4815–4817 · Proof 4829–4925

All these same branches have locally exponentially stable normalized equilibria simultaneously for every sufficiently high sensitivity at that fixed shift.

- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)

### D.11.stable-count

Obligation · PDF 87 · TeX 4818–4819 · Proof 4829–4925

At each β in the common tail there is a subset of h distinct stable SVE indexed by the minimal transversals. No generic assumptions or continuation to smaller sensitivities enter the count.

- [`CQL.HighSingleton.hitting_branches`](../../CQL/Dynamics/SingletonHitBranches.lean#L30)
- [`CQL.HighSingleton.stable_count`](../../CQL/Dynamics/SingletonHitBranches.lean#L53)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)

### D.11.total-count

Obligation · PDF 87 · TeX 4818–4819 · Proof 4829–4925

For every fixed z &lt; −R/δ at least 2h−1 distinct SVE exist at all sufficiently high sensitivities. The threshold may depend on z.

- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)

### D.11.unstable-count

Obligation · PDF 87 · TeX 4818–4819 · Proof 4829–4925

For every fixed z &lt; −R/δ at least h−1 distinct SVE have an expanding normalized and joint tangent eigenvalue throughout a sufficiently high sensitivity tail.

- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)

### D.11.others-unstable

Obligation · PDF 87 · TeX 4818 · Proof 4829–4925

For each such z every sufficiently high β gives each SVE outside the current branch image a common eigenvalue of positive real part for the normalized and relative joint linearizations.

- [`CQL.HighSingleton.low_trace_strict_subsequence`](../../CQL/Dynamics/LowTrace.lean#L79)
- [`CQL.HighSingleton.low_shift_others_unstable`](../../CQL/Dynamics/LowTrace.lean#L125)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)
- [`CQL.fderiv_normalizedDrift_eq_normalizedJacobian`](../../CQL/Dynamics/LocalCorrespondence.lean#L97)
- [`CQL.jointTangentJacobian_eq_fderiv`](../../CQL/Dynamics/LocalCorrespondence.lean#L158)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)

### D.11.positive-capture

Obligation · PDF 87 · TeX 4820–4821 · Proof 4829–4925

For each stable SVE the retained valuations and actual normalized prior-adjusted visit counts converge jointly to that SVE and its propensity with positive probability, for every admissible physical law and prior. General joint local asymptotic stability suffices for this conclusion.

- [`CQL.HighSingleton.stable_selection`](../../CQL/Probability/SingletonHitSelection.lean#L41)
- [`CQL.HighSingleton.low_shift_capture`](../../CQL/Probability/SingletonClassification.lean#L56)
- [`CQL.HighSingleton.menu_branch_selection`](../../CQL/Probability/SingletonHitSelection.lean#L57)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Probability.ObjectiveSampling.measurableSet_joint_limit`](../../CQL/Probability/StableSelection.lean#L45)

### D.11.nonprincipal-branches

Obligation · PDF 87 · TeX 4823–4825 · Proof 4829–4925

For each fixed p a single residual full-measure family of incidence baselines works for every sufficiently negative z. At least h−1 distinct stable branches approaching strict VE lie on pairwise different nonprincipal components of the full shifted graph throughout a common high-sensitivity interval.

- [`CQL.ShiftGraph.generic_components`](../../CQL/ShiftGraph/Application.lean#L24)
- [`CQL.ShiftGraph.assign`](../../CQL/ShiftGraph/StableCount.lean#L36)
- [`CQL.ShiftGraph.menu_selection`](../../CQL/ShiftGraph/Branches.lean#L26)
- [`CQL.ShiftGraph.stable_index`](../../CQL/ShiftGraph/Branches.lean#L48)

### D.11.minimum-folds

Obligation · PDF 87 · TeX 4826–4827 · Proof 4829–4925

With the same generic quantifiers the selected nonprincipal components attain their global minima at pairwise distinct positive sensitivities. The analytic folds have two local SVE on the higher side, one at the minimum and none on the lower side.

- [`CQL.ShiftGraph.generic_components`](../../CQL/ShiftGraph/Application.lean#L24)
- [`CQL.ShiftGraph.assign`](../../CQL/ShiftGraph/StableCount.lean#L36)
- [`CQL.Ends.Component.minimum_fold`](../../CQL/Ends/Minimum.lean#L167)
- [`CQL.Ends.MinimumFold.separate`](../../CQL/Ends/Components.lean#L25)

## Extra.D.trace

Support · PDF 87 · TeX 4830–4852

At z below −R/δ and β&gt;0 the absence of an expanding normalized root bounds the trace of the assessment derivative by n. Competitive surplus and the zero singleton derivative bound weighted nonmodal mass by n/(βd) with d=|z|q\_\*−R&gt;0 as in (D.14).

- [`CQL.HighSingleton.lowTraceGap_pos`](../../CQL/Dynamics/LowTraceBounds.lean#L29)
- [`CQL.HighSingleton.low_shift_assessment_surplus`](../../CQL/Dynamics/LowTraceBounds.lean#L62)
- [`CQL.HighSingleton.assessment_diagonal_formula`](../../CQL/Dynamics/LowTraceDiagonal.lean#L22)
- [`CQL.HighSingleton.assessment_trace_le_card`](../../CQL/Dynamics/LowTraceSpectrum.lean#L49)
- [`CQL.HighSingleton.low_trace_bound`](../../CQL/Dynamics/LowTraceBounds.lean#L73)
- [`CQL.HighSingleton.low_trace_weighted_max`](../../CQL/Dynamics/LowTraceBounds.lean#L90)

## Extra.D.strict

Support · PDF 87–88 · TeX 4854–4890

At fixed z &lt; −R/δ, arbitrary modal tie choices give the exact residual, shifted-range C\_z/β estimate and strict subsequential limit for SVE with no expanding eigenvalue. On a common sensitivity tail the disjoint locally unique branches contain at least h stable roots and each other SVE has an expanding root shared by the normalized and relative joint linearizations. Each stable root has positive joint capture probability. Convergence in valuation to any linearly unstable SVE has probability zero for the same physical process and any admissible prior.

- [`CQL.HighSingleton.modal_coordinate_bound`](../../CQL/Equilibrium/LowTraceDeficit.lean#L30)
- [`CQL.LowPriority.modal_comparison`](../../CQL/LowPriority/Counts.lean#L24)
- [`CQL.HighSingleton.rival_odds_lower`](../../CQL/Equilibrium/LowTraceOdds.lean#L26)
- [`CQL.HighSingleton.eventually_strict_of_deficit`](../../CQL/Equilibrium/LowTraceOdds.lean#L61)
- [`CQL.HighSingleton.low_trace_strict_subsequence`](../../CQL/Dynamics/LowTrace.lean#L79)
- [`CQL.LowPriority.strict_limit`](../../CQL/LowPriority/Counts.lean#L38)
- [`CQL.HighSingleton.menu_equilibria_finite`](../../CQL/Dynamics/SingletonMenuBranches.lean#L18)
- [`CQL.HighSingleton.low_shift_others_unstable`](../../CQL/Dynamics/LowTrace.lean#L125)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)
- [`CQL.LowPriority.simultaneous_counts`](../../CQL/LowPriority/Counts.lean#L47)
- [`CQL.LowPriority.simultaneous_null`](../../CQL/LowPriority/Avoidance.lean#L18)
- [`CQL.LowPriority.individual_null`](../../CQL/LowPriority/Avoidance.lean#L25)
- [`CQL.LowPriority.limit_on_branch`](../../CQL/LowPriority/Avoidance.lean#L43)
- [`CQL.LowPriority.priority_learning`](../../CQL/LowPriority/Application.lean#L19)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)

## Extra.D.count

Support · PDF 88 · TeX 4892–4904

On a common high-sensitivity tail of each qualifying shifted tree the regular signed count is one. Stable roots have positive orientation and negative orientation forces expansion. Thus at least h−1 roots expand and at least 2h−1 exist in total without genericity.

- [`CQL.Regularity.signed_sum`](../../CQL/Equilibrium/EquilibriumIndex.lean#L74)
- [`CQL.HighSingleton.positive_of_stable`](../../CQL/Dynamics/NegativeExpansion.lean#L34)
- [`CQL.HighSingleton.expands_of_negative`](../../CQL/Dynamics/NegativeExpansion.lean#L24)
- [`CQL.HighSingleton.count_at_hyperbolic`](../../CQL/Dynamics/NegativeCounts.lean#L23)
- [`CQL.Direct.finite_exceptional`](../../CQL/Direct/AllFibers.lean#L49)
- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)

## Extra.D.generic

Support · PDF 88 · TeX 4906–4925

For fixed masses the simultaneous fold and coincidence tests fail at only finitely many negative singleton shift magnitudes for generic baselines. Rational translations and a proved finite-or-interval result give the common shift tail. Positive-index branch counting, connectedness and minimum-fold geometry then give the claimed distinct components and upward births.

- [`CQL.ShiftGraph.exact_projection`](../../CQL/ShiftGraph/Projection.lean#L23)
- [`CQL.ShiftGraph.generic_ray`](../../CQL/ShiftGraph/Generic.lean#L38)
- [`CQL.ShiftGraph.shift_identity`](../../CQL/ShiftGraph/Singleton.lean#L24)
- [`CQL.ShiftGraph.generic_shifts`](../../CQL/ShiftGraph/Singleton.lean#L33)
- [`CQL.ShiftGraph.generic_components`](../../CQL/ShiftGraph/Application.lean#L24)

## Proposition D.12

**Multiplicity at fixed positive sensitivity** · `D.12`

PDF 88 · TeX 4927–4937 · Proof 4938–4975

Positive constants chosen from the unshifted tree apply to all t≥T and all β with βt≥B, including the boundary. One distinct exponentially stable SVE per minimal hitting set realizes its prescribed probability winners and has positive capture for every prior. This includes every fixed positive sensitivity eventually.

- [`CQL.HighSingleton.uniform_for_selector`](../../CQL/Dynamics/SingletonShiftContraction.lean#L51)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.HighSingleton.uniform_selection`](../../CQL/Probability/SingletonUniformLow.lean#L100)
- [`CQL.HighSingleton.uniform_fixed_sensitivity`](../../CQL/Probability/SingletonUniformLow.lean#L53)
- [`CQL.HighSingleton.stable_selection`](../../CQL/Probability/SingletonHitSelection.lean#L41)

### D.12.local-stability

Obligation · PDF 88 · TeX 4929–4931 · Proof 4938–4975

The endpoint inequalities t≥T and βt≥B suffice simultaneously for local exponential stability of each constructed SVE under both the normalized and joint fields.

- [`CQL.HighSingleton.uniform_for_selector`](../../CQL/Dynamics/SingletonShiftContraction.lean#L51)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.IsSVE.localExponential_on_both_of_contraction`](../../CQL/Equilibrium/StablePersistence.lean#L26)

### D.12.uniform-multiplicity

Obligation · PDF 88 · TeX 4929–4931 · Proof 4938–4975

For selectors fixed independently of t and β, positive thresholds are chosen once per tree. Every pair meeting the two weak inequalities has an injective family of h stable roots, also when β decreases as B/t.

- [`CQL.HighSingleton.uniform_for_selector`](../../CQL/Dynamics/SingletonShiftContraction.lean#L51)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)

### D.12.winner-identities

Obligation · PDF 88 · TeX 4932–4933 · Proof 4938–4975

The selectors are indexed by the exact inclusion-minimal winning sets before either parameter varies. In the corresponding root the prescribed winner has strictly greater logit probability than every other available class in each competitive menu.

- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.uniform_for_selector`](../../CQL/Dynamics/SingletonShiftContraction.lean#L51)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)

### D.12.positive-capture

Obligation · PDF 88 · TeX 4933–4935 · Proof 4938–4975

Every fixed admissible pair yields the distinct roots before any initial data are chosen. For each matching reduced tree and each such root the physical joint limit has positive probability from every admissible prior and starting valuation.

- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.HighSingleton.uniform_selection`](../../CQL/Probability/SingletonUniformLow.lean#L100)
- [`CQL.HighSingleton.stable_selection`](../../CQL/Probability/SingletonHitSelection.lean#L41)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

### D.12.fixed-sensitivity

Obligation · PDF 88 · TeX 4935–4936 · Proof 4938–4975

For each fixed β&gt;0 a sufficiently negative z meets both bounds. The stable roots realize the prescribed winners and admit approximations with original valuation error tending to zero. β=0 lies outside the region.

- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.HighSingleton.uniform_fixed_sensitivity`](../../CQL/Probability/SingletonUniformLow.lean#L53)
- [`CQL.HighSingleton.uniform_selector_limit`](../../CQL/Probability/SingletonUniformLow.lean#L66)

## Proposition D.13

**Every ranking under monotone menu probabilities** · `D.13`

PDF 89 · TeX 4977–4988 · Proof 4989–5011

Under full support, common singleton mass q and inclusion monotonicity every strict order has a strict VE when z&lt;−(2M₀+1)/q². For each fixed such shift a single threshold yields at least n! distinct SVE locally exponentially stable under both dynamics.

- [`CQL.HighSingleton.shareMargin_of_equal`](../../CQL/Dynamics/EqualSingletonRankings.lean#L14)
- [`CQL.HighSingleton.rankingValues_gap`](../../CQL/Equilibrium/SingletonRanking.lean#L46)
- [`CQL.HighSingleton.equal_low_rankings`](../../CQL/Dynamics/EqualSingletonRankings.lean#L18)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)
- [`CQL.HighSingleton.singleton_ranking_branches`](../../CQL/Dynamics/EqualSingletonRankings.lean#L41)

### D.13.every-ranking

Obligation · PDF 89 · TeX 4979–4984 · Proof 4989–5011

All bijective ranks by Fin n represent the possible strict orders. The consistent valuations follow their assigned orders with each positive rank comparison giving an actual valuation difference greater than one at the stated strict cutoff.

- [`CQL.HighSingleton.shareMargin_of_equal`](../../CQL/Dynamics/EqualSingletonRankings.lean#L14)
- [`CQL.HighSingleton.rankingValues_balance`](../../CQL/Equilibrium/SingletonRanking.lean#L63)
- [`CQL.HighSingleton.rankingValues_gap`](../../CQL/Equilibrium/SingletonRanking.lean#L46)
- [`CQL.HighSingleton.equal_low_rankings`](../../CQL/Dynamics/EqualSingletonRankings.lean#L18)

### D.13.factorial-count

Obligation · PDF 89 · TeX 4985–4987 · Proof 4989–5011

Disjoint neighborhoods of the rank-indexed VE contain unique converging roots. At every β past one finite threshold their image has cardinality n!, and every member is locally exponentially stable for both fields.

- [`CQL.HighSingleton.Represents.ranking_unique`](../../CQL/Equilibrium/SingletonRanking.lean#L24)
- [`CQL.HighSingleton.equal_low_rankings`](../../CQL/Dynamics/EqualSingletonRankings.lean#L18)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)

## Setup.D.near

Context · PDF 89–90 · TeX 5014–5031

Full nonempty-menu support and weak inclusion monotonicity for at least two classes, singleton mass extrema, unshifted absolute payoff bound, shift and margin. Positive margin gives the strict high and low shift conclusions, with the additional high cutoff for selection.

- [`CQL.Feedback.fullMonotone_iff`](../../CQL/Feedback/Singleton.lean#L28)
- [`CQL.Feedback.nearParameters`](../../CQL/Feedback/Singleton.lean#L44)
- [`CQL.Feedback.strictGap`](../../CQL/Feedback/Singleton.lean#L73)
- [`CQL.Feedback.nearIndifference`](../../CQL/Feedback/Singleton.lean#L100)
- [`CQL.Feedback.nearSelection`](../../CQL/Feedback/Singleton.lean#L112)
- [`CQL.Feedback.nearRankings`](../../CQL/Feedback/Singleton.lean#L130)

## Extra.D.near

Support · PDF 89–91 · TeX 5014–5142

The mixed-profile mass comparison gives the gap c. In the relative monotone family ε&lt;q²/8 implies c≥(q−ε)²−2ε&gt;q²/2. The bounds ±4M₀/q² are uniform for the VE assertions with a common payoff bound. The additional thresholds can depend on the perturbed tree. The two-class specialization witnesses both eventual conclusions with c&lt;0.

- [`CQL.HighSingleton.mass_gap_unequal`](../../CQL/Equilibrium/SingletonUnequalGap.lean#L33)
- [`CQL.HighSingleton.singleton_share_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L36)
- [`CQL.profileRewardMass_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L36)
- [`CQL.HighSingleton.perturbation_open`](../../CQL/Equilibrium/SingletonPerturbations.lean#L58)
- [`CQL.HighSingleton.benchmark_mem_perturbation`](../../CQL/Equilibrium/SingletonPerturbations.lean#L71)
- [`CQL.HighSingleton.perturbation_margin`](../../CQL/Equilibrium/SingletonPerturbations.lean#L21)
- [`CQL.HighSingleton.perturbation_cutoff`](../../CQL/Equilibrium/SingletonPerturbations.lean#L38)
- [`CQL.HighSingleton.perturbation_outcomes`](../../CQL/Equilibrium/SingletonPerturbations.lean#L50)
- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.mass_gap_of_zero_limit`](../../CQL/Equilibrium/SingletonUnequalLimit.lean#L33)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.near_low_branches`](../../CQL/Dynamics/SingletonRankingBranches.lean#L82)
- [`CQL.HighSingleton.group_selection`](../../CQL/Dynamics/GroupSelection.lean#L33)
- [`CQL.HighSingleton.binary_low_equilibria`](../../CQL/Probability/SingletonHitSelection.lean#L17)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)

## Proposition D.14

**Robustness of total indifference and every ranking** · `D.14`

PDF 90 · TeX 5033–5051 · Proof 5052–5121

With full monotone support and c&gt;0 the positive VE threshold is 2M₀/c. Adding the December D.4 bound yields every D.4 conclusion and a fully supported limiting profile with equal valuations. Below −2M₀/c all rankings occur, with at least n! stable roots under both fields on one tail per shift. Neither direction needs genericity.

- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)
- [`CQL.HighSingleton.mass_gap_of_zero_limit`](../../CQL/Equilibrium/SingletonUnequalLimit.lean#L33)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.near_full_limit`](../../CQL/Dynamics/NearSingletonSelection.lean#L20)
- [`CQL.HighSingleton.near_low_branches`](../../CQL/Dynamics/SingletonRankingBranches.lean#L82)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)

### D.14.total-indifference

Obligation · PDF 90 · TeX 5035–5038 · Proof 5052–5121

For every VE at z&gt;2M₀/c all class values agree. An unequal greedy pair would force a mass gap that reverses its valuation comparison. No D.4 threshold is needed here.

- [`CQL.HighSingleton.mass_gap_of_greedy_unequal`](../../CQL/Equilibrium/SingletonUnequalGap.lean#L75)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)

### D.14.item1

Printed part · PDF 90 · TeX 5037–5042 · Proof 5052–5121

All VE are equal-valued above the first threshold alone. Above both source thresholds the unique finite-sensitivity roots have global stability and almost sure physical convergence, and the valuation and logit limits give an equal-valued VE with positive probabilities on every incidence.

- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)
- [`CQL.HighSingleton.mass_gap_of_zero_limit`](../../CQL/Equilibrium/SingletonUnequalLimit.lean#L33)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.near_full_limit`](../../CQL/Dynamics/NearSingletonSelection.lean#L20)

### D.14.high-shift

Obligation · PDF 90 · TeX 5038–5042 · Proof 5052–5121

At the December D.4 cutoff the public high-shift results give uniqueness at every finite β≥0, both global stabilities, almost sure joint convergence, both limits and the competitive witness. The additional historical tie cutoff in the proposed near-singleton signatures follows from the combined D.14 premises.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)
- [`CQL.HighSingleton.near_global`](../../CQL/Dynamics/NearSingletonSelection.lean#L39)
- [`CQL.Probability.ObjectiveSampling.nearSingleton_convergence`](../../CQL/Dynamics/NearSingletonSelection.lean#L56)

### D.14.full-support

Obligation · PDF 90 · TeX 5040–5042 · Proof 5052–5121

At the two December thresholds a zero available probability in the limiting logit profile would force a mass gap and hence unequal values, contradicting total indifference. The positive profile is the selected limit, with no assertion about every equilibrium mixture.

- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.HighSingleton.mass_gap_of_zero_limit`](../../CQL/Equilibrium/SingletonUnequalLimit.lean#L33)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.near_full_limit`](../../CQL/Dynamics/NearSingletonSelection.lean#L20)

### D.14.item2

Printed part · PDF 90 · TeX 5043–5048 · Proof 5052–5121

The strict negative cutoff ensures every prescribed order has a strict VE. For each fixed qualifying shift one finite threshold suffices for disjoint nearby SVE, one per order, locally exponentially stable under both dynamics.

- [`CQL.HighSingleton.ranking_near_low`](../../CQL/Equilibrium/SingletonRanking.lean#L74)
- [`CQL.HighSingleton.near_low_branches`](../../CQL/Dynamics/SingletonRankingBranches.lean#L82)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)

### D.14.every-ranking

Obligation · PDF 90 · TeX 5043–5044 · Proof 5052–5121

At z&lt;−2M₀/c the pairwise comparison is strict for every rank bijection. The corresponding highest-available selector gives an actual strict VE for each total order, without genericity.

- [`CQL.HighSingleton.rankingValues_gap`](../../CQL/Equilibrium/SingletonRanking.lean#L46)
- [`CQL.HighSingleton.ranking_near_low`](../../CQL/Equilibrium/SingletonRanking.lean#L74)
- [`CQL.HighSingleton.Represents.injective`](../../CQL/Equilibrium/SingletonRanking.lean#L18)

### D.14.factorial-count

Obligation · PDF 90 · TeX 5044–5048 · Proof 5052–5121

For each fixed z below the threshold every β at or above the common finite bound gives an image of cardinality n! with one SVE near each assigned VE. Each SVE is locally exponentially stable in both fields.

- [`CQL.HighSingleton.near_low_branches`](../../CQL/Dynamics/SingletonRankingBranches.lean#L82)
- [`CQL.HighSingleton.ranking_branches_of_strict`](../../CQL/Dynamics/SingletonRankingBranches.lean#L51)
- [`CQL.HighSingleton.Represents.ranking_unique`](../../CQL/Equilibrium/SingletonRanking.lean#L24)

### D.14.no-genericity

Obligation · PDF 90 · TeX 5050 · Proof 5052–5121

All admissible full inclusion-monotone laws with c&gt;0 and every real baseline payoff table are covered under the respective shift thresholds. There are no generic, regularity or distinctness hypotheses.

- [`CQL.HighSingleton.all_equal_near`](../../CQL/Equilibrium/SingletonShareMargin.lean#L74)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.mass_gap_of_zero_limit`](../../CQL/Equilibrium/SingletonUnequalLimit.lean#L33)
- [`CQL.HighSingleton.reversed_of_unequal_gap`](../../CQL/Equilibrium/SingletonShareMargin.lean#L64)
- [`CQL.HighSingleton.near_low_branches`](../../CQL/Dynamics/SingletonRankingBranches.lean#L82)
