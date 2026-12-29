# Main text

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

21 named statements · 195 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Proposition 1](#proposition-1) · [Definition 1](#definition-1) · [Theorem 1](#theorem-1) · [Proposition 2](#proposition-2) · [Definition 2](#definition-2) · [Theorem 2](#theorem-2) · [Theorem 3](#theorem-3) · [Theorem 4](#theorem-4) · [Assumption 3.1](#assumption-31) · [Theorem 5](#theorem-5) · [Assumption 3.2](#assumption-32) · [Proposition 3](#proposition-3) · [Theorem 6](#theorem-6) · [Corollary 1](#corollary-1) · [Theorem 7](#theorem-7) · [Lemma 3.1](#lemma-31) · [Proposition 4](#proposition-4) · [Proposition 5](#proposition-5) · [Corollary 2](#corollary-2) · [Proposition 6](#proposition-6) · [Proposition 7](#proposition-7)

## Standing.Main

Context · PDF 5–8 · TeX 149–236

The finite physical experiment admits independent iid menus and stationary independent potential rewards. Under the uniform second-moment bound the learner uses observed triples, fixed finite nonnegative sensitivity, zero off-menu logit, a fixed implementation kernel, arbitrary finite scores and strictly positive real prior counts. The update, sample average and retained frequencies use pre-period visits.

- [`CQL.StandingModel.realization`](../../CQL/StandingModel/Standing.lean#L25)
- [`CQL.StandingModel.observations_only`](../../CQL/StandingModel/Standing.lean#L39)
- [`CQL.StandingModel.finite_choice`](../../CQL/StandingModel/Choice.lean#L19)
- [`CQL.StandingModel.uniform_choice`](../../CQL/StandingModel/Kernel.lean#L65)
- [`CQL.StandingModel.experiment`](../../CQL/StandingModel/Visits.lean#L28)
- [`CQL.StandingModel.prior_disappears`](../../CQL/StandingModel/Visits.lean#L45)
- [`CQL.StandingModel.retained`](../../CQL/StandingModel/Standing.lean#L49)

## Main.duplication

Support · PDF 6–7 · TeX 175–187

At fixed scores, zero sensitivity is uniform, every available class has positive finite-sensitivity mass and the limit splits equally among all maximizers. Within each available fiber label-independence characterizes uniform implementation. Inserting a same-class copy preserves the image menu and all class probabilities for any fixed kernel. Under uniform implementation only the duplicated class is resplit.

- [`CQL.StandingModel.finite_choice`](../../CQL/StandingModel/Choice.lean#L19)
- [`CQL.StandingModel.concentration`](../../CQL/StandingModel/Choice.lean#L39)
- [`CQL.StandingModel.label_independence`](../../CQL/StandingModel/Kernel.lean#L22)
- [`CQL.StandingModel.class_total`](../../CQL/StandingModel/Kernel.lean#L53)
- [`CQL.StandingModel.uniform_choice`](../../CQL/StandingModel/Kernel.lean#L65)
- [`CQL.StandingModel.same_menu`](../../CQL/StandingModel/Duplicate.lean#L25)
- [`CQL.StandingModel.duplicate`](../../CQL/StandingModel/Duplicate.lean#L29)
- [`CQL.StandingModel.uniform_split`](../../CQL/StandingModel/Duplicate.lean#L37)

## Main.visits

Support · PDF 7–8 · TeX 199–233

Exact harmonic update, sample average and positive simplex frequencies hold on retained histories. Both gain sums and infinite visits hold almost surely for every active class.

- [`CQL.gain`](../../CQL/Core/Recursion.lean#L37)
- [`CQL.visitsBefore`](../../CQL/Core/Recursion.lean#L33)
- [`CQL.learningValuation_succ`](../../CQL/Core/HarmonicIdentities.lean#L67)
- [`CQL.learningValuation_eq_sampleAverage`](../../CQL/Core/HarmonicIdentities.lean#L91)
- [`CQL.learningFrequency_mem_positiveSimplex`](../../CQL/Core/HarmonicIdentities.lean#L106)
- [`CQL.Probability.retainedFrequency_mem_simplex`](../../CQL/Probability/HarmonicInterpolation.lean#L52)
- [`CQL.Probability.ObjectiveSampling.activeBoundednessAndSampling`](../../CQL/Probability/PersistentSampling.lean#L139)
- [`CQL.Probability.effectiveGain_sums`](../../CQL/Probability/SamplingBounds.lean#L59)

## Proposition 1

**Continuous-time approximation** · `Main.P1`

PDF 9–10 · TeX 285–298

One full-measure event gives bounded values, positive limiting minimum frequency, physical affine tracking and the discrete joint limit-set conclusions at each fixed finite sensitivity.

- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)

### Main.P1.bounded-values

Obligation · PDF 9 · TeX 287–288

At each finite sensitivity the supremum of the unprojected retained valuation norms is almost surely finite. The bound may depend on the path.

- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)

### Main.P1.positive-frequencies

Obligation · PDF 9 · TeX 287–288

The liminf of the minimum prior-adjusted frequency across retained classes is strictly positive on the same event.

- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)

### Main.P1.tracking

Obligation · PDF 9 · TeX 288–295

On the retained harmonic clock the affine physical path tracks the joint flow uniformly over each finite forward window from arbitrary late real times.

- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)
- [`CQL.Probability.jointInterpolation_eq`](../../CQL/Probability/JointApproximation.lean#L31)
- [`CQL.TracksAllWindows`](../../CQL/Math/WindowTracking.lean#L29)

### Main.P1.limit-set

Obligation · PDF 10 · TeX 296–297

The sampled joint cluster set is nonempty, compact, connected, invariant with equality and internally chain transitive almost surely.

- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)
- [`CQL.InternallyChainTransitive`](../../CQL/Math/WindowTracking.lean#L33)

## Main.clock

Support · PDF 10 · TeX 300–307

For all positive real priors the retained clock is asymptotic to log k and the count in each fixed positive learning-time window diverges. Almost surely the bounded retained process samples every active class indefinitely, its joint interpolation tracks the flow on all fixed horizons, and its discrete limit set is nonempty, compact, connected, invariant and internally chain transitive.

- [`CQL.StandingModel.exactClock`](../../CQL/StandingModel/Clock.lean#L45)
- [`CQL.StandingModel.duration`](../../CQL/StandingModel/Windows.lean#L17)
- [`CQL.StandingModel.observations`](../../CQL/StandingModel/Windows.lean#L30)
- [`CQL.StandingModel.retained`](../../CQL/StandingModel/Standing.lean#L49)
- [`CQL.StandingModel.learning_time`](../../CQL/StandingModel/Standing.lean#L66)

## Main.reward_variant

Support · PDF 10 · TeX 309

Footnote 11 for fresh menu-specific real reward laws with a uniform second-moment bound. Uniform implementation gives the arithmetic within-menu mean. The observed history uses the original retained labels, priors and harmonic clock. Grouping preserves selection and reward masses, assessments and both fields at each fixed finite sensitivity.

- [`CQL.MenuRewards.Data.moments`](../../CQL/MenuRewards/Design.lean#L90)
- [`CQL.MenuRewards.Data.representative_mean`](../../CQL/MenuRewards/Mass.lean#L73)
- [`CQL.MenuRewards.Data.active`](../../CQL/MenuRewards/Mass.lean#L84)
- [`CQL.MenuRewards.Data.mass_reduction`](../../CQL/MenuRewards/Fields.lean#L60)
- [`CQL.MenuRewards.Data.mean_reduction`](../../CQL/MenuRewards/Fields.lean#L68)
- [`CQL.MenuRewards.Data.reduce`](../../CQL/MenuRewards/Fields.lean#L80)
- [`CQL.MenuRewards.Data.fields`](../../CQL/MenuRewards/Fields.lean#L91)
- [`CQL.MenuRewards.Data.staged_step`](../../CQL/MenuRewards/History.lean#L32)
- [`CQL.MenuRewards.Data.experiment_eq`](../../CQL/MenuRewards/Transition.lean#L44)
- [`CQL.MenuRewards.Data.original_mixture`](../../CQL/MenuRewards/Application.lean#L45)
- [`CQL.MenuRewards.Data.mixture_mean`](../../CQL/MenuRewards/Application.lean#L68)
- [`CQL.MenuRewards.Data.reward_law`](../../CQL/MenuRewards/Application.lean#L101)
- [`CQL.MenuRewards.Data.conditional_feedback`](../../CQL/MenuRewards/Application.lean#L125)
- [`CQL.MenuRewards.Data.clock`](../../CQL/MenuRewards/Application.lean#L76)
- [`CQL.MenuRewards.Data.grid_observed`](../../CQL/MenuRewards/Application.lean#L90)
- [`CQL.MenuRewards.Data.unique`](../../CQL/MenuRewards/History.lean#L137)
- [`CQL.MenuRewards.Data.realize`](../../CQL/MenuRewards/History.lean#L168)
- [`CQL.MenuRewards.Data.conditional_approximation`](../../CQL/MenuRewards/Application.lean#L181)

## Main.reduction

Support · PDF 10–11 · TeX 311–352

Conditioning within each class-menu fiber of the fixed supported implementation preserves choice and payoff masses, assessment and the joint mean field.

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

## Main.tree_figure

Example · PDF 11 · TeX 354–412

The four physical wines in Figure 1 yield three supported menus of masses 3/10, 6/10 and 1/10. Uniform implementation gives exactly the mixed menu of mass 4/10 with Bordeaux and Chianti means 5/2 and 1/2, and the Chianti-only menu of mass 6/10 with mean 1. The actual reduction preserves selection masses, reward contributions and conditional assessments.

- [`CQL.StandingModel.Figure.physical`](../../CQL/StandingModel/Figure.lean#L51)
- [`CQL.StandingModel.Figure.images`](../../CQL/StandingModel/Figure.lean#L67)
- [`CQL.StandingModel.Figure.moments`](../../CQL/StandingModel/Figure.lean#L83)
- [`CQL.StandingModel.Figure.rows`](../../CQL/StandingModel/Rows.lean#L50)
- [`CQL.StandingModel.Figure.supported`](../../CQL/StandingModel/Reduction.lean#L15)
- [`CQL.StandingModel.Figure.reduced_mass`](../../CQL/StandingModel/Reduction.lean#L29)
- [`CQL.StandingModel.Figure.reduced_payoff`](../../CQL/StandingModel/Reduction.lean#L40)
- [`CQL.StandingModel.figure_one`](../../CQL/StandingModel/Application.lean#L32)
- [`CQL.StandingModel.reduction`](../../CQL/StandingModel/Application.lean#L19)

## Main.bench

Support · PDF 11–12 · TeX 414–463

All four constant-target formulas, weighted-residual decay, joint global convergence and almost-sure harmonic convergence hold under the respective hypotheses.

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
- [`CQL.IsJointTrajectoryOn.toSufficient`](../../CQL/Dynamics/SufficientCoordinates.lean#L114)
- [`CQL.IsSufficientTrajectoryOn.hasDerivWithinAt_sub_const_mul`](../../CQL/Core/ConstantTarget.lean#L38)
- [`CQL.IsNormalizedTrajectoryOn.constantTarget_formula`](../../CQL/Dynamics/ConstantTargetFormulas.lean#L37)
- [`CQL.IsJointTrajectoryOn.constantTarget_formula`](../../CQL/Dynamics/ConstantTargetFormulas.lean#L61)
- [`CQL.normalized_constantTarget_localExponential`](../../CQL/Dynamics/ConstantTargetStability.lean#L41)
- [`CQL.joint_constantTarget_localExponential`](../../CQL/Dynamics/ConstantTargetStability.lean#L50)

### M.list.424.1.item1

Printed part · PDF 11 · TeX 425–437

At zero sensitivity every available class has probability 1 over menu size. Normalizing the incidence weights p divided by size gives the constant target for both flows and learning.

- [`CQL.logit_zero`](../../CQL/Core/Logit.lean#L83)
- [`CQL.assessment_zero`](../../CQL/Core/Assessment.lean#L120)
- [`CQL.pureExploration_stable`](../../CQL/Dynamics/ConstantTargets.lean#L61)
- [`CQL.Probability.ObjectiveSampling.pureExploration`](../../CQL/Probability/ConstantTargetLearning.lean#L95)

### M.list.424.1.item2

Printed part · PDF 11 · TeX 439–443

Each retained label has one alternative. Its arm mean is the conditional mean of every selected observation, the assessment at all valuations and the almost-sure learning limit.

- [`CQL.ObjectiveModel.assessment_of_finest`](../../CQL/Core/ObjectiveBenchmarks.lean#L69)
- [`CQL.ObjectiveModel.exists_finest_constantTarget`](../../CQL/Dynamics/ConstantTargets.lean#L52)
- [`CQL.Probability.ObjectiveSampling.supportedArm`](../../CQL/Probability/ObservedProcess.lean#L29)
- [`CQL.Probability.ObjectiveSampling.selectedRewardMoments`](../../CQL/Probability/SelectedRewardMoments.lean#L72)
- [`CQL.ObjectiveModel.finest_stable`](../../CQL/Dynamics/ConstantTargets.lean#L90)
- [`CQL.Probability.finest_learning`](../../CQL/Probability/ConstantTargetLearning.lean#L102)

### M.list.424.1.item3

Printed part · PDF 11–12 · TeX 445–456

Grand-menu mass one makes every supported physical menu offer the same active classes. The common positive logit cancels, leaving a fixed conditional reward law and the grand-menu payoff as the limit.

- [`CQL.ObjectiveModel.reduced_mass0`](../../CQL/Core/ObjectiveReduction.lean#L158)
- [`CQL.ObjectiveModel.sum_fiberMass`](../../CQL/Core/ObjectiveReduction.lean#L75)
- [`CQL.ObjectiveModel.fiberMass_nonneg`](../../CQL/Core/ObjectiveReduction.lean#L63)
- [`CQL.ObjectiveModel.fiberMass_pos_iff`](../../CQL/Core/ObjectiveReduction.lean#L66)
- [`CQL.ObjectiveModel.originalMenu_classMenu`](../../CQL/Core/ObjectiveReduction.lean#L49)
- [`CQL.logit_pos_iff`](../../CQL/Core/Logit.lean#L42)
- [`CQL.assessment_of_full_availability`](../../CQL/Core/ConstantTarget.lean#L53)
- [`CQL.Probability.ObjectiveSampling.menuMass_pos_ae`](../../CQL/Probability/PersistentSampling.lean#L64)
- [`CQL.Probability.ObjectiveSampling.reducedSampling`](../../CQL/Probability/ObservedProcess.lean#L56)
- [`CQL.Probability.ReducedSampling.drawReward`](../../CQL/Probability/ObjectiveSampling.lean#L188)
- [`CQL.Probability.mixture`](../../CQL/Probability/ObjectiveSampling.lean#L66)
- [`CQL.fullAvailability_stable`](../../CQL/Dynamics/ConstantTargets.lean#L75)
- [`CQL.Probability.ObjectiveSampling.fullAvailability`](../../CQL/Probability/ConstantTargetLearning.lean#L108)

### M.list.424.1.item4

Printed part · PDF 12 · TeX 458–462

Common means within each class give its constant physical mean whenever available, the same assessment on the reduced tree and the corresponding limits. The reward laws may differ.

- [`CQL.physicalMean_of_class_mean`](../../CQL/Core/ObjectiveBenchmarks.lean#L23)
- [`CQL.ObjectiveModel.reduced_incidence_mean_of_class_mean`](../../CQL/Core/ObjectiveBenchmarks.lean#L37)
- [`CQL.ObjectiveModel.assessment_of_homogeneous`](../../CQL/Core/ObjectiveBenchmarks.lean#L62)
- [`CQL.ObjectiveModel.homogeneous_stable`](../../CQL/Dynamics/ConstantTargets.lean#L102)
- [`CQL.Probability.ObjectiveSampling.homogeneous`](../../CQL/Probability/ConstantTargetLearning.lean#L113)

## Main.spectrum

Support · PDF 12–13 · TeX 477–485

The steady states correspond by x = Λ(v) at v = g(v). The relative joint spectrum adds m−1 roots at −1. Hyperbolicity agrees and implies regularity. At hyperbolic roots local asymptotic stability agrees across systems and holds when all real parts are negative.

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
- [`CQL.ExpTangent.det_ne_of_hyperbolic`](../../CQL/Equilibrium/RegularOutside.lean#L22)

## Definition 1

**Smooth valuation equilibrium** · `Main.Def1`

PDF 13 · TeX 487–508

The pair uses supported logit and conditional payoff ratios. A fixed valuation determines exactly one such profile.

- [`CQL.IsSVEPair`](../../CQL/Core/Equilibrium.lean#L54)
- [`CQL.logitProfile`](../../CQL/Core/Assessment.lean#L36)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)

### Main.Def1.logit-profile

Obligation · PDF 13 · TeX 489–496

Each available class has its logit probability and every unavailable class has zero mass, including at zero sensitivity.

- [`CQL.IsSVEPair`](../../CQL/Core/Equilibrium.lean#L54)
- [`CQL.logitProfile`](../../CQL/Core/Assessment.lean#L36)
- [`CQL.logit_of_mem`](../../CQL/Core/Logit.lean#L34)
- [`CQL.logit_pos_iff`](../../CQL/Core/Logit.lean#L42)

### Main.Def1.conditional-mean

Obligation · PDF 13 · TeX 497–507

At finite sensitivity all retained denominators are positive. Consistency and logit are equivalent to an assessment fixed point with its unique profile.

- [`CQL.IsSVEPair`](../../CQL/Core/Equilibrium.lean#L54)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)
- [`CQL.propensity_pos`](../../CQL/Core/Assessment.lean#L62)

## Main.box

Context · PDF 13–14 · TeX 508–537

The fixed-point definition adds box membership automatically, including degenerate coordinates. LSVE use arbitrary diverging sequences and VE require consistency only at positive aggregate choice mass.

- [`CQL.IsLSVE`](../../CQL/Core/Equilibrium.lean#L101)
- [`CQL.mem_sveSet_iff`](../../CQL/Core/Equilibrium.lean#L92)
- [`CQL.IsSVE.mem_intrinsicInterior`](../../CQL/Core/Equilibrium.lean#L87)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)
- [`CQL.isVE_iff_greedy_and_positiveMass_consistency`](../../CQL/Core/Equilibrium.lean#L48)
- [`CQL.conditionalWeight_pos_iff`](../../CQL/Core/Assessment.lean#L78)
- [`CQL.assessment_eq_weightedSum`](../../CQL/Core/Assessment.lean#L95)

## Main.generic

Context · PDF 14 · TeX 539–551

On fixed support the joint domain is the positive mass simplex times all incidence payoffs. Every fixed positive mass vector also has its own full incidence-payoff domain. Each regime uses one comeager set of full affine measure, with nullity independent of the omitted mass.

- [`CQL.GenericSelection.parameter_spaces`](../../CQL/GenericSelection/Parameters.lean#L25)
- [`CQL.GenericSelection.both`](../../CQL/GenericSelection/Parameters.lean#L48)

## Theorem 1

**Equilibrium geometry** · `Main.Th1`

PDF 14 · TeX 541–557

All three items. Every tree has nonempty finite fibers, upper hemicontinuity, a one-dimensional graph with finitely many path components, hyperbolicity outside finitely many levels, analytic local continuation, odd locally constant all-regular counts and a finite exhaustive analytic tail with joint VE limits. At each fixed positive menu law generic incidence payoffs give the smooth graph with sole boundary at zero, nondegenerate local pair changes and distinct fold levels under connected competition.

- [`CQL.FoldIndex.main_theorem_one`](../../CQL/FoldIndex/Main.lean#L67)
- [`CQL.FoldIndex.fixed_tree`](../../CQL/FoldIndex/Main.lean#L56)
- [`CQL.Regularity.sve_pathComponentIn_eq`](../../CQL/Equilibrium/ComponentPaths.lean#L134)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)

### Main.Th1.item1

Printed part · PDF 14 · TeX 544–546

Every fixed tree has nonempty finite fibers, upper hemicontinuity, a one-dimensional graph with finitely many path components, hyperbolicity outside finitely many positive levels, and locally unique analytic continuation at every regular root. The count is odd and locally constant at each all-regular level.

- [`CQL.sveSet_nonempty_isCompact`](../../CQL/Equilibrium/Existence.lean#L32)
- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)
- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)
- [`CQL.Direct.hyperbolicity_all_trees`](../../CQL/Direct/AllFibers.lean#L55)
- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)
- [`CQL.Regularity.analytic_continuation`](../../CQL/Equilibrium/ContinuationBranch.lean#L88)
- [`CQL.Regularity.odd_count`](../../CQL/Equilibrium/EquilibriumIndex.lean#L89)
- [`CQL.Regularity.locally_constant_count`](../../CQL/Equilibrium/ContinuationFiber.lean#L97)
- [`CQL.Direct.graph_coordinate_dimension`](../../CQL/Direct/GraphDimension.lean#L99)
- [`CQL.Direct.graph_dimension`](../../CQL/Direct/GraphDimension.lean#L79)
- [`CQL.Direct.sensitivity_image`](../../CQL/Direct/GraphDimension.lean#L28)
- [`CQL.Direct.finite_components`](../../CQL/Direct/Components.lean#L21)

### Main.Th1.existence

Obligation · PDF 14 · TeX 544–545

Every finite-sensitivity fiber is nonempty and compact for arbitrary supports and degenerate payoff boxes.

- [`CQL.sveSet_nonempty_isCompact`](../../CQL/Equilibrium/Existence.lean#L32)

### Main.Th1.finite-fibers

Obligation · PDF 14 · TeX 544–545

Every fixed tree has finitely many distinct SVE valuations at each finite nonnegative sensitivity, including exceptional levels.

- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)

### Main.Th1.locally-constant

Obligation · PDF 14 · TeX 545–546

At every sensitivity where all roots are regular the count is finite and locally constant in the relative topology of the nonnegative half-line. Parity is separate.

- [`CQL.Regularity.locally_constant_count`](../../CQL/Equilibrium/ContinuationFiber.lean#L97)
- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)

### Main.Th1.odd-count

Obligation · PDF 14 · TeX 545–546

For every fixed reduced tree and finite β ≥ 0, the full SVE valuation fiber has odd finite cardinality if I − Dᵥg is invertible at every SVE at β.

- [`CQL.Regularity.finite_of_regular`](../../CQL/Equilibrium/RegularFibers.lean#L52)
- [`CQL.Regularity.odd_count`](../../CQL/Equilibrium/EquilibriumIndex.lean#L89)

### Main.Th1.components

Obligation · PDF 14 · TeX 545

The full graph over the closed nonnegative half-line has finitely many path components, including the zero and exceptional slices.

- [`CQL.Direct.finite_components`](../../CQL/Direct/Components.lean#L21)

### Main.Th1.dimension

Obligation · PDF 14 · TeX 545

For each fixed reduced tree the full SVE graph has dimension one by the coordinate projection criterion. Its Hausdorff dimension is also one, including zero and all exceptional levels.

- [`CQL.Direct.graph_coordinate_dimension`](../../CQL/Direct/GraphDimension.lean#L99)
- [`CQL.Direct.graph_dimension`](../../CQL/Direct/GraphDimension.lean#L79)
- [`CQL.Direct.sensitivity_image`](../../CQL/Direct/GraphDimension.lean#L28)

### Main.Th1.exceptional-levels

Obligation · PDF 14 · TeX 545

A single finite set of strictly positive sensitivities for each tree suffices for hyperbolicity of every SVE at every other level.

- [`CQL.Direct.hyperbolicity_all_trees`](../../CQL/Direct/AllFibers.lean#L55)

### Main.Th1.regular-branches

Obligation · PDF 14 · TeX 545

The invertibility test at one equilibrium gives a real analytic valuation branch through it and a fixed open set containing just that branch for nearby admissible sensitivities. Other roots may be singular.

- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)
- [`CQL.Regularity.analytic_continuation`](../../CQL/Equilibrium/ContinuationBranch.lean#L88)

### Main.Th1.upper-hemicontinuity

Obligation · PDF 14 · TeX 545

The fixed-tree valuation correspondence is upper hemicontinuous in nonnegative sensitivity, including the endpoint zero.

- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)
- [`CQL.isCompact_sveGraph_slice`](../../CQL/Equilibrium/Elementary.lean#L141)

### Main.Th1.item2

Printed part · PDF 14 · TeX 547–550

A finite nonempty family of disjoint real-analytic graphs exhausts the tail. Each valuation and logit profile converges jointly to a VE pair. The LSVE set is exactly the finite nonempty range of valuation limits and lies in the ordinary VE valuation set.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)

### Main.Th1.analytic-tail

Obligation · PDF 14 · TeX 547–548

A single finite nonempty analytic family exhausts each fiber above the last exceptional level, or above zero when none exists.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)

### Main.Th1.tail-limits

Obligation · PDF 14 · TeX 548–549

Along every branch of this family both the valuations and all supported menu-choice probabilities converge as sensitivity tends to infinity.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)

### Main.Th1.ve-limits

Obligation · PDF 14 · TeX 549–550

Every limiting pair satisfies greedy support and multiplied VE balance, including zero limiting selection mass. Each LSVE therefore belongs to the ordinary VE valuation set.

- [`CQL.isVE_of_tendsto_logitProfile`](../../CQL/Equilibrium/HighSensitivity.lean#L52)
- [`CQL.lsveSet_subset_veSet`](../../CQL/Equilibrium/HighSensitivity.lean#L91)

### Main.Th1.finite-limits

Obligation · PDF 14 · TeX 550

The fixed-tree LSVE set is finite with no genericity requirement or distinctness assumption on the limits.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)

### Main.Th1.nonempty-limits

Obligation · PDF 14 · TeX 550

The fixed-tree LSVE set is nonempty and compact with no genericity restriction.

- [`CQL.lsveSet_nonempty_isCompact_and_tendsto`](../../CQL/Equilibrium/Existence.lean#L49)

### Main.Th1.distinct-levels

Obligation · PDF 14 · TeX 551–555

At each fixed positive mass vector, on one comeager set of full incidence-payoff measure, connected competition makes sensitivity injective on all singular equilibria.

- [`CQL.Critical.fixed_graph`](../../CQL/Critical/GenericCritical.lean#L42)
- [`CQL.Critical.distinct_levels`](../../CQL/Critical/GenericCritical.lean#L27)

### Main.Th1.fixed-mass-folds

Obligation · PDF 14 · TeX 551–555

For each mass vector, generically every singular SVE is a positive-sensitivity nondegenerate fold. In a fixed local valuation neighborhood precisely two distinct regular roots with opposite residual determinant signs occur on one side and none on the other. The claim is local to each fold.

- [`CQL.Folds.fixed_folds`](../../CQL/Folds/GenericFolds.lean#L91)
- [`CQL.Folds.pair_at`](../../CQL/Folds/GenericFolds.lean#L43)
- [`CQL.Folds.IsCramerChart.hasPair`](../../CQL/Folds/CramerPair.lean#L31)
- [`CQL.Folds.state_regular`](../../CQL/Folds/SingularTest.lean#L38)
- [`CQL.Folds.determinant_eq`](../../CQL/Folds/SingularTest.lean#L24)

### Main.Th1.item3

Printed part · PDF 14 · TeX 551–555

For every fixed menu distribution the same generic payoff set gives the embedded analytic curve, unique boundary at zero, nondegenerate folds with a local pair appearing or disappearing, and distinct fold levels under connected competition.

- [`CQL.Critical.fixed_graph`](../../CQL/Critical/GenericCritical.lean#L42)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Folds.coordinate_transition`](../../CQL/Folds/Manifold.lean#L49)
- [`CQL.Folds.state_regular`](../../CQL/Folds/SingularTest.lean#L38)
- [`CQL.Folds.pair_at`](../../CQL/Folds/GenericFolds.lean#L43)

### Main.Th1.fixed-mass-manifold

Obligation · PDF 14 · TeX 551–553

For each positive mass vector, a comeager conull set of full incidence payoffs gives a smooth embedded SVE curve with its sole boundary at the unique zero-sensitivity root. The charts extend real analytically.

- [`CQL.Folds.fixed_folds`](../../CQL/Folds/GenericFolds.lean#L91)
- [`CQL.Folds.mem_graph`](../../CQL/Folds/LocalCoordinates.lean#L23)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Folds.coordinate_transition`](../../CQL/Folds/Manifold.lean#L49)
- [`CQL.Folds.regular_coordinate`](../../CQL/Folds/LocalCoordinates.lean#L41)
- [`CQL.Folds.fold_coordinate`](../../CQL/Folds/Manifold.lean#L53)

## Main.principal

Support · PDF 15 · TeX 559–564

For every tree the component through the unique zero root contains a jointly essential SVE at every finite level. For each fixed mass vector and generic incidence payoffs it has one high branch and unique limit, and at every SVE joint essentiality is equivalent to regularity.

- [`CQL.Ends.main_principal`](../../CQL/Ends/Main.lean#L75)
- [`CQL.Ends.GenericEnds.principal`](../../CQL/Ends/Main.lean#L63)

## Main.continuum

Example · PDF 15 · TeX 566

On the fixed cyclic support, an open neighborhood in the mass simplex and all six payoffs admits a common open interval of fully mixed diagonal VE values, beyond the finite LSVE set. Every prescribed generic family meets the region. The half-vector is unique at the center.

- [`CQL.ValuationLimits.continuum`](../../CQL/ValuationLimits/Application.lean#L42)
- [`CQL.ValuationLimits.central_profile`](../../CQL/ValuationLimits/Triangle.lean#L103)
- [`CQL.ValuationLimits.balance_exact`](../../CQL/ValuationLimits/Triangle.lean#L78)
- [`CQL.ValuationLimits.regular_mixing`](../../CQL/ValuationLimits/Triangle.lean#L83)
- [`CQL.ValuationLimits.robust_contrast`](../../CQL/ValuationLimits/Continuum.lean#L45)
- [`CQL.ValuationLimits.any_generic_family`](../../CQL/ValuationLimits/Application.lean#L29)
- [`CQL.ValuationLimits.generic_primitives`](../../CQL/ValuationLimits/Application.lean#L37)
- [`CQL.ValuationLimits.lower_unused`](../../CQL/ValuationLimits/Choice.lean#L55)
- [`CQL.CyclicTriangle.sveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L274)
- [`CQL.CyclicTriangle.lsveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L280)

## Main.ax

Support · PDF 15 · TeX 568–574

For every fixed reduced tree one rational assessment map has positive denominators throughout the positive orthant. A real exponential equation defines the full SVE graph. A proved differential obstruction excludes continua in every finite fiber, and a proved projection theorem yields finiteness. Finitely many disjoint analytic branches exhaust a common tail with valuation and profile limits forming VE pairs and exactly the finite nonempty LSVE valuation set. This verifies the application by an alternative proof.

- [`CQL.ExponentialGeometry.main_ax`](../../CQL/ExponentialGeometry/Application.lean#L24)
- [`CQL.ExponentialGeometry.rational_equations`](../../CQL/ExponentialGeometry/Rational.lean#L92)
- [`CQL.ExponentialGeometry.graph_equation`](../../CQL/ExponentialGeometry/Fibers.lean#L74)
- [`CQL.ExponentialGeometry.scaled_fiber`](../../CQL/ExponentialGeometry/Fibers.lean#L31)
- [`CQL.ExponentialGeometry.zero_fiber`](../../CQL/ExponentialGeometry/Fibers.lean#L43)
- [`CQL.ExponentialGeometry.constant_on`](../../CQL/ExponentialGeometry/Fibers.lean#L58)
- [`CQL.ExponentialGeometry.constant_analytic_arc`](../../CQL/ExponentialGeometry/Fibers.lean#L67)
- [`CQL.ExponentialGeometry.coordinate_projection`](../../CQL/ExponentialGeometry/Fibers.lean#L82)

## Main.logit

Support · PDF 15 · TeX 574–575

The rich-domain behavioral characterization in the footnote holds in both directions. Analytic graph and high-sensitivity assertions are separate.

- [`CQL.Odds.Conditions`](../../CQL/Equilibrium/LogitOdds.lean#L21)
- [`CQL.Odds.exists_logit_of_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L180)
- [`CQL.Odds.logit_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L77)

## Proposition 2

**Stochastic selection of SVE** · `Main.P2`

PDF 15 · TeX 582–588

From any finite initial valuations and positive real prior counts, positive joint capture for every locally asymptotically stable joint equilibrium and zero probability of any linearly unstable valuation limit hold for the actual harmonic process.

- [`CQL.Avoidance.attainment_and_selection`](../../CQL/Avoidance/Avoidance.lean#L26)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)

### Main.P2.unstable-avoidance

Obligation · PDF 15 · TeX 583–586

One full-measure event excludes all linearly unstable SVE as full valuation limits for that sensitivity and prior. No hyperbolicity assumption is needed.

- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)
- [`CQL.Avoidance.avoids_all`](../../CQL/Avoidance/FiniteUnion.lean#L31)

### Main.P2.stable-capture

Obligation · PDF 15 · TeX 583–585

Each finite nonnegative sensitivity and each admissible prior give positive probability of joint convergence to each locally asymptotically stable joint equilibrium.

- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Probability.ObjectiveSampling.measurableSet_joint_limit`](../../CQL/Probability/StableSelection.lean#L45)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### Main.P2.item1

Printed part · PDF 15 · TeX 585

The retained valuation and visit-frequency pair converges with positive probability to the specified stable SVE and its logit frequency vector.

- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)
- [`CQL.Probability.ObjectiveSampling.measurableSet_joint_limit`](../../CQL/Probability/StableSelection.lean#L45)

### Main.P2.item2

Printed part · PDF 15 · TeX 586

The probability of valuation convergence to some SVE with a positive-real-part eigenvalue of Dg−I is zero.

- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)
- [`CQL.Avoidance.expanding`](../../CQL/Avoidance/FiniteUnion.lean#L24)

## Main.unstable

Support · PDF 15–16 · TeX 590

At each finite sensitivity and every finite prior with positive counts, positive valuation and joint capture of an individually hyperbolic SVE are equivalent to joint local asymptotic stability. Supported incidence means give positive variance on every nonzero generalized expanding observation even with deterministic rewards. The event of any linearly unstable valuation limit is null.

- [`CQL.GenericSelection.pointwise`](../../CQL/GenericSelection/Pointwise.lean#L18)
- [`CQL.GenericSelection.variation_pos`](../../CQL/GenericSelection/Variation.lean#L82)
- [`CQL.GenericSelection.variation_nonvacuous`](../../CQL/GenericSelection/Variation.lean#L97)
- [`CQL.Avoidance.unstable_null`](../../CQL/Avoidance/FiniteUnion.lean#L50)

## Definition 2

**Strict VE** · `Main.Def2`

PDF 16 · TeX 597–600

December strictness is VE membership and exactly one maximizer on every supported menu. Distinct winners may tie across menus.

- [`CQL.veSet`](../../CQL/Core/Equilibrium.lean#L44)
- [`CQL.MenuWiseStrict`](../../CQL/Core/Equilibrium.lean#L121)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.IsStrictSelector.greedy_iff`](../../CQL/Core/Equilibrium.lean#L167)

### Main.Def2.menu-wise

Obligation · PDF 16 · TeX 599

The menu-wise predicate is equivalent to existence of a strictly winning selector. Any greedy profile must be the corresponding pure profile.

- [`CQL.veSet`](../../CQL/Core/Equilibrium.lean#L44)
- [`CQL.MenuWiseStrict`](../../CQL/Core/Equilibrium.lean#L121)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.IsStrictSelector.greedy_iff`](../../CQL/Core/Equilibrium.lean#L167)

## Main.strict

Support · PDF 16 · TeX 597–625

At a VE with per-menu uniqueness, limiting SVE membership is equivalent to the mass-weighted average on every closest set. Each winner minimizes exactly on its won menus. Separate winning labels may tie.

- [`CQL.veSet`](../../CQL/Core/Equilibrium.lean#L44)
- [`CQL.MenuWiseStrict`](../../CQL/Core/Equilibrium.lean#L121)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.IsStrictSelector.greedy_iff`](../../CQL/Core/Equilibrium.lean#L167)
- [`CQL.IsStrictSelector.closest_iff_wins_of_winner`](../../CQL/Equilibrium/TiedWinners.lean#L17)
- [`CQL.closestAssessment`](../../CQL/Core/ClosestLoss.lean#L70)
- [`CQL.IsClosestConsistent`](../../CQL/Core/ClosestLoss.lean#L74)
- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)

## Theorem 2

**Characterization and local stability** · `Main.Th2`

PDF 16 · TeX 612–632

For a menu-wise strict VE, LSVE is equivalent to closest-loss consistency. Under consistency a unique nearby SVE at every sufficiently large sensitivity has uniform exponential error, joint local exponential stability and positive capture from every prior.

- [`CQL.ObjectiveModel.strictVE_selection`](../../CQL/Probability/StrictSelection.lean#L61)
- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.ObjectiveModel.HasSelectableSVEBranch`](../../CQL/Probability/StrictSelection.lean#L37)
- [`CQL.ObjectiveModel.PositiveSelection`](../../CQL/Probability/StrictSelection.lean#L26)

### Main.Th2.necessity

Obligation · PDF 16 · TeX 614–625

An LSVE at a menu-wise strict VE satisfies the original mass-weighted payoff average on all minimizing menus of every label, including perpetual losers.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.TiedBounds.necessity`](../../CQL/Equilibrium/TiedNecessity.lean#L47)
- [`CQL.IsClosestConsistent`](../../CQL/Core/ClosestLoss.lean#L74)

### Main.Th2.sufficiency

Obligation · PDF 16 · TeX 614–625

A menu-wise strict VE satisfying the closest-loss equations for every label is an LSVE on the same reduced tree.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.IsClosestConsistent`](../../CQL/Core/ClosestLoss.lean#L74)

### Main.Th2.item1

Printed part · PDF 16 · TeX 616–625

For a menu-wise strict VE, LSVE holds exactly under equation (7) for every label. Distinct menu winners may have equal values.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.IsClosestConsistent`](../../CQL/Core/ClosestLoss.lean#L74)
- [`CQL.closestAssessment`](../../CQL/Core/ClosestLoss.lean#L70)
- [`CQL.closestMenus`](../../CQL/Core/ClosestLoss.lean#L45)

### Main.Th2.item2

Printed part · PDF 16 · TeX 626–630

Under equation (7) the same unique nearby root for each sufficiently large sensitivity has the uniform exponential error bound, locally exponentially stable joint dynamics and positive joint capture from every prior.

- [`CQL.ObjectiveModel.strictVE_selection`](../../CQL/Probability/StrictSelection.lean#L61)
- [`CQL.ObjectiveModel.HasSelectableSVEBranch`](../../CQL/Probability/StrictSelection.lean#L37)
- [`CQL.ObjectiveModel.PositiveSelection`](../../CQL/Probability/StrictSelection.lean#L26)

### Main.Th2.exponential-rate

Obligation · PDF 16 · TeX 626–629

The nearby SVE obeys the sup norm error bound C exp(−cβ) with fixed C,c &gt; 0 throughout one sensitivity tail.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)

### Main.Th2.local-uniqueness

Obligation · PDF 16 · TeX 626

One neighborhood contains exactly one SVE for each sufficiently large real sensitivity under closest-loss consistency.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)

### Main.Th2.joint-stability

Obligation · PDF 16 · TeX 630

The joint point of each such root is locally exponentially stable for the harmonic visit-count flow relative to the positive frequency simplex.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### Main.Th2.positive-capture

Obligation · PDF 16 · TeX 630

For each sufficiently large fixed sensitivity the harmonic physical pair converges to that same joint point with positive probability from every finite initial valuation and positive prior.

- [`CQL.ObjectiveModel.strictVE_selection`](../../CQL/Probability/StrictSelection.lean#L61)
- [`CQL.ObjectiveModel.HasSelectableSVEBranch`](../../CQL/Probability/StrictSelection.lean#L37)
- [`CQL.ObjectiveModel.PositiveSelection`](../../CQL/Probability/StrictSelection.lean#L26)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

## Main.capture

Support · PDF 16–17 · TeX 626–636

Every closest-loss consistent menu-wise strict VE has a nearby branch locally exponentially stable for both normalized and joint flows, with positive physical capture from every prior.

- [`CQL.ObjectiveModel.strictVE_selection`](../../CQL/Probability/StrictSelection.lean#L61)
- [`CQL.ObjectiveModel.HasSelectableSVEBranch`](../../CQL/Probability/StrictSelection.lean#L37)
- [`CQL.ObjectiveModel.PositiveSelection`](../../CQL/Probability/StrictSelection.lean#L26)
- [`CQL.ObjectiveModel.selectable_of_stable`](../../CQL/Probability/StrictSelection.lean#L50)

## Main.tied_winners

Support · PDF 16–17 · TeX 634–636

At nearby smooth equilibria the winning values are exponentially pinned. For diverging sensitivity and a strict VE limit the scaled difference of any tied winning pair tends to zero, each closest-menu logit ratio tends to one, and conditional weights approach the original masses normalized on the closest set. The equal-mass b = 3/5 vector is an SVE at every finite sensitivity and C loses both menus in the limit.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.sve_winner`](../../CQL/Equilibrium/TiedTube.lean#L39)
- [`CQL.IsStrictSelector.tied_sve_limits`](../../CQL/Equilibrium/TiedTube.lean#L64)
- [`CQL.ConflictingMenus.TiedExample.data`](../../CQL/Equilibrium/TiedExample.lean#L34)
- [`CQL.ConflictingMenus.TiedExample.footnote`](../../CQL/Equilibrium/TiedExample.lean#L115)

## Main.coverage

Support · PDF 17 · TeX 637

Every covered menu-wise strict VE satisfies closest-loss consistency and survives as an LSVE, in particular under full singleton support.

- [`CQL.veSet`](../../CQL/Core/Equilibrium.lean#L44)
- [`CQL.MenuWiseStrict`](../../CQL/Core/Equilibrium.lean#L121)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.IsStrictSelector.greedy_iff`](../../CQL/Core/Equilibrium.lean#L167)
- [`CQL.IsStrictSelector.closest_iff_wins_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L19)
- [`CQL.IsStrictSelector.closestConsistent_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L39)
- [`CQL.IsStrictSelector.stablePersistence_of_covers`](../../CQL/Equilibrium/StablePersistence.lean#L76)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)

## Main.const

Support · PDF 17 · TeX 643–655

Equation (8) on supported competitive class incidences leaves every singleton mean free. Both at most two classes and full class availability on competitive physical menus suffice. The general convergence assertion belongs to Main.Th3.

- [`CQL.ConstantCompetitivePayoffs`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L20)
- [`CQL.ConstantCompetitivePayoffs.iff_incidence`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L25)
- [`CQL.ConstantCompetitivePayoffs.of_competitive_univ`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L38)
- [`CQL.ConstantCompetitivePayoffs.of_twoClasses`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L44)
- [`CQL.ConstantCompetitivePayoffs.of_no_competitive`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L50)
- [`CQL.ObjectiveModel.competitive_univ_iff`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L56)

## Main.two

Support · PDF 17 · TeX 643–655

At most two retained classes satisfy (8) because every competitive class menu is full. Both mean fields and the physical harmonic process have the asserted point convergence in this case.

- [`CQL.ConstantCompetitivePayoffs.of_twoClasses`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L44)
- [`CQL.ConstantCompetitivePayoffs.iff_incidence`](../../CQL/Dynamics/ConstantCompetitivePayoffs.lean#L25)
- [`CQL.twoClass_pointConvergent`](../../CQL/Dynamics/TwoClassConvergence.lean#L96)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_twoClasses`](../../CQL/Probability/SmallSupportConvergence.lean#L26)

## Theorem 3

**Competitive convergence** · `Main.Th3`

PDF 18 · TeX 656–664

Under (8) every admissible joint start has a solution and every such path converges to an SVE with its propensities. The physical harmonic pair converges almost surely under the standing assumptions at each finite nonnegative sensitivity.

- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)

### Main.Th3.harmonic-convergence

Obligation · PDF 18 · TeX 658–663

Under (8) on a single full-measure event the observed retained pair tends to a possibly path-dependent stationary pair. Positive priors and the physical sampling and moment assumptions suffice.

- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)

### Main.Th3.joint-convergence

Obligation · PDF 18 · TeX 658–661

At any fixed sensitivity each joint chain set under (8) consists of one stationary pair. This gives convergence from arbitrary real scores and positive unit-sum frequencies, including singular levels.

- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.Competitive.joint_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L27)
- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)

## Main.exceptional

Support · PDF 18 · TeX 665

With classwise constant competitive payoffs, harmonic learning converges jointly almost surely at every finite sensitivity. Outside the tree-dependent finite positive set of nonhyperbolic levels, the random limit is almost surely locally asymptotically stable and each stable joint SVE has positive capture probability from every finite prior with positive counts.

- [`CQL.GenericSelection.convergence`](../../CQL/GenericSelection/Exceptional.lean#L25)
- [`CQL.GenericSelection.stable_convergence`](../../CQL/GenericSelection/Exceptional.lean#L31)
- [`CQL.GenericSelection.exceptional`](../../CQL/GenericSelection/Exceptional.lean#L40)

## Main.robust

Support · PDF 18 · TeX 667

At every regular restricted benchmark and hence generically within that family for each fixed law and β, both deterministic convergence conclusions survive all sufficiently small unrestricted payoff changes. No stochastic selection claim.

- [`CQL.Regularity.generic_robustness`](../../CQL/Dynamics/GenericRobustness.lean#L29)
- [`CQL.Regularity.robust_of_regular`](../../CQL/Dynamics/GenericRobustness.lean#L24)
- [`CQL.Regularity.RobustAt`](../../CQL/Dynamics/GenericRobustness.lean#L20)
- [`CQL.Regularity.payoff_robustness`](../../CQL/Dynamics/PayoffRobustness.lean#L36)

## Main.concavity

Support · PDF 18 · TeX 678–680

At positive sensitivity the logit policy has the predicted marginal incentive, and weakly favorable singleton premia give strict concavity on the product of supported simplex interiors. At every finite nonnegative sensitivity the unique SVE then attracts all admissible trajectories of both systems and the observed harmonic pair converges to it almost surely.

- [`CQL.Competitive.derivative_potential`](../../CQL/Dynamics/CompetitivePotential.lean#L89)
- [`CQL.Competitive.marginal_policy`](../../CQL/Dynamics/CompetitiveVariance.lean#L39)
- [`CQL.Competitive.log_policy`](../../CQL/Dynamics/CompetitiveVariance.lean#L31)
- [`CQL.Competitive.pairing_shift`](../../CQL/Dynamics/CompetitivePotential.lean#L110)
- [`CQL.Competitive.benefit_concave`](../../CQL/Dynamics/CompetitiveConcavity.lean#L30)
- [`CQL.Competitive.cost_strict`](../../CQL/Dynamics/CompetitiveEntropy.lean#L76)
- [`CQL.Competitive.potential_strictConcave`](../../CQL/Dynamics/CompetitiveConcavity.lean#L42)
- [`CQL.Regularity.unique_nonnegative`](../../CQL/Equilibrium/BenchmarkUniqueness.lean#L55)
- [`CQL.Competitive.nonnegative_convergent`](../../CQL/Dynamics/CompetitiveConvergence.lean#L58)
- [`CQL.Competitive.nonnegative_attractor`](../../CQL/Dynamics/CompetitiveConvergence.lean#L62)
- [`CQL.Probability.ObjectiveSampling.competitive_nonnegative`](../../CQL/Probability/CompetitiveConvergence.lean#L38)

## Main.wine_setup

Example · PDF 18–19 · TeX 689–737

Figure 2 with four alternatives, arbitrary real singleton mean, binary logit, both conditional means, changes in competitive exposure and both Jacobian spectra with multiplicities at every SVE.

- [`CQL.Wine.table`](../../CQL/Wine/Table.lean#L55)
- [`CQL.Wine.realization`](../../CQL/Wine/Realization.lean#L21)
- [`CQL.Wine.realized_draws`](../../CQL/Wine/Realization.lean#L39)
- [`CQL.Wine.profile_masses`](../../CQL/Wine/Table.lean#L76)
- [`CQL.Wine.setup`](../../CQL/Wine/Application.lean#L26)
- [`CQL.Wine.derivative`](../../CQL/Wine/Spectrum.lean#L30)
- [`CQL.Wine.spectra`](../../CQL/Wine/Spectrum.lean#L90)
- [`CQL.Wine.feedback`](../../CQL/Wine/Feedback.lean#L60)

## Main.wine_low

Example · PDF 19 · TeX 739

At z = 0, two attracting branches with opposite rankings and strict limits, all stable eigenvalues tending to −1, and one intermediate saddle with one expanding direction, on a common sensitivity tail. Each stable outcome has positive probability at each such sensitivity.

- [`CQL.Wine.strict_bordeaux`](../../CQL/Wine/Strict.lean#L46)
- [`CQL.Wine.strict_chianti`](../../CQL/Wine/Strict.lean#L54)
- [`CQL.Wine.low_case`](../../CQL/Wine/Application.lean#L48)
- [`CQL.Wine.low_continuity`](../../CQL/Wine/Low.lean#L28)
- [`CQL.Wine.low_limits`](../../CQL/Wine/Low.lean#L108)
- [`CQL.Wine.low_choice_limits`](../../CQL/Wine/Low.lean#L120)
- [`CQL.Wine.low_eigen_limits`](../../CQL/Wine/Low.lean#L132)
- [`CQL.Wine.spectra`](../../CQL/Wine/Spectrum.lean#L90)
- [`CQL.Wine.point_convergence`](../../CQL/Wine/Application.lean#L43)
- [`CQL.Wine.low_selection`](../../CQL/Wine/Physical.lean#L95)

## Main.wine_high

Example · PDF 19 · TeX 741–749

At z = 11/3, uniqueness and negative spectra at every finite nonnegative sensitivity, global convergence of both mean fields and almost sure harmonic convergence. The limiting valuations are (3,3) and binary shares are (2/3,1/3).

- [`CQL.Wine.feedback`](../../CQL/Wine/Feedback.lean#L60)
- [`CQL.Wine.high_case`](../../CQL/Wine/Application.lean#L61)
- [`CQL.Wine.high_eigen`](../../CQL/Wine/High.lean#L88)
- [`CQL.Wine.high_continuous`](../../CQL/Wine/Application.lean#L85)
- [`CQL.Wine.high_limits`](../../CQL/Wine/High.lean#L109)
- [`CQL.Wine.high_selection`](../../CQL/Wine/Physical.lean#L101)

## Main.cov_derivative

Support · PDF 19–20 · TeX 767–791

Focal conditional weights, rival displacement and the ambient derivative as a centered sum and covariance at every finite sensitivity. The relative-interior signs extend to the closed payoff box and yield unique SVE and global stability.

- [`CQL.Feedback.conditionalAssessment`](../../CQL/Feedback/Box.lean#L37)
- [`CQL.Feedback.proportionalDisplacement`](../../CQL/Feedback/Box.lean#L65)
- [`CQL.Feedback.derivative`](../../CQL/Feedback/Box.lean#L72)
- [`CQL.Feedback.displacement`](../../CQL/Feedback/Box.lean#L85)
- [`CQL.Feedback.continuous_covariance`](../../CQL/Feedback/Box.lean#L95)
- [`CQL.Feedback.closure_relativeInterior`](../../CQL/Feedback/Box.lean#L110)
- [`CQL.Feedback.covarianceOnBox_iff`](../../CQL/Feedback/Box.lean#L122)
- [`CQL.Feedback.dynamics`](../../CQL/Feedback/Application.lean#L29)

## Theorem 4

**Global convergence under non-positive payoff-crowding covariance** · `Main.Th4`

PDF 20 · TeX 793–809

Every fixed finite sensitivity satisfying the covariance condition on K has one SVE and globally asymptotically stable joint equilibrium from the full state domain.

- [`CQL.CovarianceOnBox.mainTheorem4`](../../CQL/Dynamics/CorrectiveFeedback.lean#L86)

### Main.Th4.unique-sve

Obligation · PDF 20 · TeX 795–804

The closed-box covariance condition suffices for uniqueness of the finite-sensitivity SVE.

- [`CQL.CovarianceOnBox.mainTheorem4`](../../CQL/Dynamics/CorrectiveFeedback.lean#L86)
- [`CQL.CovarianceOnBox.existsUnique_isSVE`](../../CQL/Dynamics/CorrectiveEquilibrium.lean#L26)

### Main.Th4.joint-global

Obligation · PDF 20 · TeX 804–808

Joint Lyapunov stability and global attraction hold for all finite valuations and relative-interior initial frequencies.

- [`CQL.CovarianceOnBox.mainTheorem4`](../../CQL/Dynamics/CorrectiveFeedback.lean#L86)
- [`CQL.CovarianceOnBox.joint_stable`](../../CQL/Dynamics/CorrectiveFeedback.lean#L61)

## Main.feedback

Support · PDF 20–21 · TeX 811–829

Weak own and rival effects on the box, exact drift row margin one, normalized contraction and joint stability from all admissible starts, with almost sure convergence of observed valuations and frequencies under the stated sampling and moment assumptions.

- [`CQL.Feedback.translation`](../../CQL/Feedback/Rows.lean#L26)
- [`CQL.Feedback.rival_nonneg`](../../CQL/Feedback/Rows.lean#L34)
- [`CQL.Feedback.own_partial`](../../CQL/Feedback/Rows.lean#L40)
- [`CQL.Feedback.rowDominance`](../../CQL/Feedback/Rows.lean#L56)
- [`CQL.Feedback.assessment_comparison`](../../CQL/Feedback/Rows.lean#L84)
- [`CQL.Feedback.covarianceOnBox_iff`](../../CQL/Feedback/Box.lean#L122)
- [`CQL.Feedback.dynamics`](../../CQL/Feedback/Application.lean#L29)
- [`CQL.Feedback.normalizedPath`](../../CQL/Feedback/Application.lean#L45)
- [`CQL.Feedback.jointPath`](../../CQL/Feedback/Application.lean#L67)
- [`CQL.Feedback.physicalConvergence`](../../CQL/Feedback/Application.lean#L97)

## Main.anchor

Support · PDF 21 · TeX 837

Every companion share at every SVE is at most exp(−βc) for its fixed positive payoff separation c from the focal class. The menu is finite.

- [`CQL.logit_le_exp_gap`](../../CQL/Equilibrium/HighSensitivity.lean#L29)
- [`CQL.sveSet_subset_payoffBox`](../../CQL/Equilibrium/Elementary.lean#L51)

## Main.shift

Context · PDF 21–22 · TeX 837–849

The constant singleton shift changes each supported singleton payoff by z and preserves support, masses and all competitive incidences under Assumption 3.1.

- [`CQL.HighSingleton.Assumptions`](../../CQL/Equilibrium/HighSingleton.lean#L22)
- [`CQL.HighSingleton.shift`](../../CQL/Equilibrium/HighSingleton.lean#L17)
- [`CQL.HighSingleton.shifted_anchor`](../../CQL/Equilibrium/HighSingleton.lean#L79)
- [`CQL.HighSingleton.shifted_competitive`](../../CQL/Equilibrium/HighSingleton.lean#L71)
- [`CQL.payoff0_singletonShift`](../../CQL/Welfare/SingletonShifts.lean#L28)

## Assumption 3.1

**Singleton support** · `Main.As3.1`

PDF 22 · TeX 838–841

The standing assumptions are exactly the class count, connectivity in the co-occurrence graph and positive singleton masses.

- [`CQL.HighSingleton.Assumptions`](../../CQL/Equilibrium/HighSingleton.lean#L22)
- [`CQL.HighSingleton.Connected`](../../CQL/Equilibrium/HighSingleton.lean#L20)
- [`CQL.mem_pairMenus`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L30)
- [`CQL.mass0_pos_iff`](../../CQL/Core/ReducedTree.lean#L91)

### Main.As3.1.class-count

Obligation · PDF 22 · TeX 840

The class set has cardinality at least two.

- [`CQL.HighSingleton.Assumptions.two`](../../CQL/Equilibrium/HighSingleton.lean#L23)

### Main.As3.1.connected

Obligation · PDF 22 · TeX 840

Every ordered pair is joined by a finite path of edges between distinct classes co-occurring in a supported menu.

- [`CQL.HighSingleton.Assumptions.connected`](../../CQL/Equilibrium/HighSingleton.lean#L24)
- [`CQL.HighSingleton.Connected`](../../CQL/Equilibrium/HighSingleton.lean#L20)
- [`CQL.mem_pairMenus`](../../CQL/Equilibrium/PrimitiveCovariance.lean#L30)

### Main.As3.1.singletons

Obligation · PDF 22 · TeX 840

Each singleton belongs to the support, equivalently it has positive probability.

- [`CQL.HighSingleton.Assumptions.singleton`](../../CQL/Equilibrium/HighSingleton.lean#L25)
- [`CQL.mass0_pos_iff`](../../CQL/Core/ReducedTree.lean#L91)

## Theorem 5

**High shifts** · `Main.Th5`

PDF 22 · TeX 857–869

One finite tree threshold works for unique SVE, joint stability and almost sure physical convergence at each β, with full path convergence and positive choice of every member of one competitive menu of global minimizers.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)

### Main.Th5.threshold

Obligation · PDF 22 · TeX 859

The explicit nonnegative maximum is computed on the unshifted tree before z and β and also controls all stochastic claims.

- [`CQL.HighSingleton.highShiftCutoff`](../../CQL/Equilibrium/HighShiftMixing.lean#L31)
- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)

### Main.Th5.item1

Printed part · PDF 22 · TeX 861–862

The same unique SVE and its propensity are globally asymptotically stable and attract the physical harmonic process almost surely at every finite sensitivity including zero.

- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)

### Main.Th5.harmonic-convergence

Obligation · PDF 22 · TeX 862

For each qualifying z and β the actual harmonic valuations and positive-prior frequencies converge almost surely to the same selected joint point, under the stated second moments.

- [`CQL.Probability.ObjectiveSampling.highShift_convergence`](../../CQL/Probability/HighShift.lean#L26)
- [`CQL.HighSingleton.undo`](../../CQL/Equilibrium/HighSingletonThreshold.lean#L90)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)

### Main.Th5.joint-global

Obligation · PDF 22 · TeX 862

The selected point is stationary, Lyapunov stable and attracting for every finite valuation and strictly positive simplex start under the joint field.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.highShift_selection`](../../CQL/Dynamics/HighShift.lean#L26)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### Main.Th5.unique-sve

Obligation · PDF 22 · TeX 862

For each finite nonnegative β the fixed point exists uniquely, and logit determines its unique choice profile.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)

### Main.Th5.item2

Printed part · PDF 22 · TeX 864–867

All real nonnegative sensitivities give one branch whose limit is a VE with strictly positive shares on a single competitive menu of global minimizers.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.selected_of_covariance`](../../CQL/Dynamics/CovarianceSelection.lean#L108)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)

### Main.Th5.whole-path

Obligation · PDF 22 · TeX 865–866

The entire valuation and logit profile converge at fixed z by continuity and a finite connected set of cluster pairs.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.selected_of_covariance`](../../CQL/Dynamics/CovarianceSelection.lean#L108)
- [`CQL.HighSingleton.covariance_cluster_eq_of_pattern`](../../CQL/Dynamics/CovarianceSelection.lean#L36)

### Main.Th5.full-row

Obligation · PDF 22 · TeX 867

All members of the same competitive minimum menu receive strictly positive limiting probability, including ties.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)

### Main.Th5.minimum-menu

Obligation · PDF 22 · TeX 867

Every member of the exhibited competitive menu attains the global minimum of the selected valuation.

- [`CQL.HighSingleton.highShift_main`](../../CQL/Dynamics/HighShift.lean#L44)
- [`CQL.HighSingleton.minimum_competitive`](../../CQL/Equilibrium/HighShiftMixing.lean#L82)
- [`CQL.HighSingleton.minimum_menu_of_limit`](../../CQL/Equilibrium/HighShiftMixing.lean#L98)

## Assumption 3.2

**Monotone masses** · `Main.As3.2`

PDF 23 · TeX 875–883

Existence of a common mass satisfying MonotoneMenus exactly captures full support, equal singleton probabilities and inclusion monotonicity on nonempty class menus.

- [`CQL.HighSingleton.MonotoneMenus`](../../CQL/Equilibrium/SingletonMassGap.lean#L15)
- [`CQL.HighSingleton.monotoneMenus_of_equal`](../../CQL/Dynamics/SingletonApplications.lean#L36)
- [`CQL.mass0_pos_iff`](../../CQL/Core/ReducedTree.lean#L91)
- [`CQL.mass0_of_notMem`](../../CQL/Core/ReducedTree.lean#L88)

### Main.As3.2.inclusion-monotone

Obligation · PDF 23 · TeX 877–882

Menu probabilities weakly increase with inclusion. Extending to the empty menu adds no restriction because its mass is zero.

- [`CQL.HighSingleton.MonotoneMenus.monotone`](../../CQL/Equilibrium/SingletonMassGap.lean#L19)
- [`CQL.mass0_of_notMem`](../../CQL/Core/ReducedTree.lean#L88)

### Main.As3.2.equal-singletons

Obligation · PDF 23 · TeX 877

There is a common positive singleton mass, equivalent under full support to equality of all singleton probabilities.

- [`CQL.HighSingleton.MonotoneMenus.mass`](../../CQL/Equilibrium/SingletonMassGap.lean#L17)
- [`CQL.HighSingleton.MonotoneMenus.positive`](../../CQL/Equilibrium/SingletonMassGap.lean#L18)

### Main.As3.2.full-support

Obligation · PDF 23 · TeX 877

Every nonempty menu has positive probability, with no exception for the grand menu or any singleton.

- [`CQL.HighSingleton.MonotoneMenus.full`](../../CQL/Equilibrium/SingletonMassGap.lean#L16)
- [`CQL.mass0_pos_iff`](../../CQL/Core/ReducedTree.lean#L91)

## Proposition 3

**Total indifference** · `Main.P3`

PDF 23 · TeX 885–892

Under the standing support conditions, common singleton mass and inclusion monotonicity give one finite threshold for equality of all ordinary VE valuations.

- [`CQL.HighSingleton.main_total_indifference`](../../CQL/Dynamics/SingletonApplications.lean#L47)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)

### Main.P3.total-indifference

Obligation · PDF 23 · TeX 887–891

Every VE at every strictly larger shift has equal valuations, with the explicit sufficient threshold 2M₀/q².

- [`CQL.HighSingleton.main_total_indifference`](../../CQL/Dynamics/SingletonApplications.lean#L47)
- [`CQL.HighSingleton.all_equal`](../../CQL/Equilibrium/HighSingletonTotal.lean#L83)

## Main.extra_cov

Example · PDF 23 · TeX 894–900

Strict-gap and group arguments for positive singleton shifts including the near-equal bound, VE indifference and full support of the selected limit above the required cutoffs. Primitive comparison, open intermediate-payoff example and exchangeable examples without singletons.

- [`CQL.Feedback.strictGap`](../../CQL/Feedback/Singleton.lean#L73)
- [`CQL.Feedback.equalMassGap`](../../CQL/Feedback/Singleton.lean#L87)
- [`CQL.Feedback.nearIndifference`](../../CQL/Feedback/Singleton.lean#L100)
- [`CQL.Feedback.nearSelection`](../../CQL/Feedback/Singleton.lean#L112)
- [`CQL.Feedback.groupAlternative`](../../CQL/Feedback/Singleton.lean#L143)
- [`CQL.Feedback.primitiveComparison`](../../CQL/Feedback/Primitives.lean#L28)
- [`CQL.Feedback.Intermediate`](../../CQL/Feedback/Primitives.lean#L44)
- [`CQL.Feedback.intermediateCenter`](../../CQL/Feedback/Primitives.lean#L74)
- [`CQL.Feedback.intermediateRobust`](../../CQL/Feedback/Primitives.lean#L92)
- [`CQL.Feedback.withoutSingletons`](../../CQL/Feedback/Primitives.lean#L119)
- [`CQL.Feedback.threeMenuWitness`](../../CQL/Feedback/Primitives.lean#L131)

## Main.priority

Support · PDF 23–24 · TeX 906–929

Sharp hitting bounds, residual priority, affine exposure and favorable feedback. For every z &lt; −R/δ each minimal hitting set is the exact competitive winner set of a strict VE, all its members above outsiders. Generic baseline tables at fixed masses give eventual strict total rankings. Without genericity each such fixed z gives a locally unique branch for every menu-wise strict VE. On a common high-sensitivity tail these are jointly exponentially stable, all other roots expand, at least h stable, h−1 unstable and 2h−1 total roots exist, and each stable root has positive joint capture probability from every admissible prior. Includes the 2^k pair example and the h stable bound with arbitrary positive sensitivity fixed first.

- [`CQL.LowPriority.minimal_data`](../../CQL/LowPriority/Priority.lean#L16)
- [`CQL.HighSingleton.hitting_assignment`](../../CQL/Equilibrium/SingletonHittingAssignment.lean#L46)
- [`CQL.HighSingleton.residual_gap`](../../CQL/Equilibrium/SingletonHittingGap.lean#L63)
- [`CQL.LowPriority.priority`](../../CQL/LowPriority/Priority.lean#L26)
- [`CQL.LowPriority.exposure`](../../CQL/LowPriority/Selector.lean#L40)
- [`CQL.LowPriority.unique_consistent`](../../CQL/LowPriority/Selector.lean#L55)
- [`CQL.LowPriority.ordered_payoffs`](../../CQL/LowPriority/Priority.lean#L38)
- [`CQL.HighSingleton.generic_payoff_ranking`](../../CQL/Dynamics/SingletonGenericTables.lean#L84)
- [`CQL.LowPriority.favorable`](../../CQL/LowPriority/Counts.lean#L17)
- [`CQL.HighSingleton.assessment_diagonal_lower`](../../CQL/Dynamics/LowTraceDiagonal.lean#L42)
- [`CQL.HighSingleton.low_trace_weighted_max`](../../CQL/Dynamics/LowTraceBounds.lean#L90)
- [`CQL.HighSingleton.low_trace_strict_subsequence`](../../CQL/Dynamics/LowTrace.lean#L79)
- [`CQL.LowPriority.simultaneous_counts`](../../CQL/LowPriority/Counts.lean#L47)
- [`CQL.ShiftGraph.menu_selection`](../../CQL/ShiftGraph/Branches.lean#L26)
- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)
- [`CQL.LowPriority.priority_learning`](../../CQL/LowPriority/Application.lean#L19)
- [`CQL.HighSingleton.paired_hitting_family`](../../CQL/Dynamics/SingletonPairs.lean#L65)
- [`CQL.LowPriority.paired`](../../CQL/LowPriority/Priority.lean#L49)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.LowPriority.beta_first`](../../CQL/LowPriority/Priority.lean#L57)
- [`CQL.HighSingleton.uniform_selection`](../../CQL/Probability/SingletonUniformLow.lean#L100)
- [`CQL.HighSingleton.generic_singleton_ranking`](../../CQL/Equilibrium/SingletonGenericPayoffs.lean#L53)
- [`CQL.Direct.finite_exceptional`](../../CQL/Direct/AllFibers.lean#L49)
- [`CQL.Regularity.signed_sum`](../../CQL/Equilibrium/EquilibriumIndex.lean#L74)
- [`CQL.HighSingleton.count_at_hyperbolic`](../../CQL/Dynamics/NegativeCounts.lean#L23)

## Theorem 6

**Low singleton payoffs and multiplicity** · `Main.Th6`

PDF 24 · TeX 911–918

Every minimal hitting set gives the specified strict VE and insider ordering. For each fixed menu law generic full baseline payoffs give total order on a common negative tail. At each qualifying fixed shift all strict branches, joint stability, expansion elsewhere, the three counts and positive harmonic selection hold together on a high-sensitivity tail.

- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)
- [`CQL.HighSingleton.genericPayoffTables_full`](../../CQL/Dynamics/SingletonGenericTables.lean#L59)
- [`CQL.HighSingleton.generic_hitting_tables`](../../CQL/Dynamics/SingletonGenericTables.lean#L115)
- [`CQL.HighSingleton.generic_payoff_ranking`](../../CQL/Dynamics/SingletonGenericTables.lean#L84)
- [`CQL.HighSingleton.menu_equilibria_finite`](../../CQL/Dynamics/SingletonMenuBranches.lean#L18)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)
- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)
- [`CQL.Direct.low_shift_selection`](../../CQL/Direct/LowShiftSelection.lean#L22)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

### Main.Th6.minimal-hitting-sets

Obligation · PDF 24 · TeX 913–915

The selector for each inclusion-minimal hitting set is fixed before z. Every z below −R/δ gives the prescribed competitive winner set and all insider versus outsider comparisons by a strict VE in the December sense.

- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)
- [`CQL.HighSingleton.hit_selector_ve`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L52)

### Main.Th6.generic-order

Obligation · PDF 24 · TeX 915

At fixed menu probabilities the admissible full baseline payoff tables contain an open dense set of full Lebesgue measure. For each such table a single negative tail orders all classes strictly for every constructed VE.

- [`CQL.HighSingleton.genericPayoffTables_full`](../../CQL/Dynamics/SingletonGenericTables.lean#L59)
- [`CQL.HighSingleton.generic_payoff_ranking`](../../CQL/Dynamics/SingletonGenericTables.lean#L84)
- [`CQL.HighSingleton.generic_hitting_tables`](../../CQL/Dynamics/SingletonGenericTables.lean#L115)
- [`CQL.separatedCoordinates_generic`](../../CQL/Math/CoordinateSeparation.lean#L44)

### Main.Th6.item1

Printed part · PDF 24 · TeX 915

The construction works without genericity for all minimal hitting sets at every z below −R/δ. At fixed p the extra total ordering holds simultaneously throughout a sufficiently negative tail for generic full payoff tables.

- [`CQL.HighSingleton.hit_selector_exists`](../../CQL/Equilibrium/SingletonHitSelector.lean#L29)
- [`CQL.HighSingleton.hitting_equilibria`](../../CQL/Equilibrium/SingletonHitEquilibria.lean#L74)
- [`CQL.HighSingleton.genericPayoffTables_full`](../../CQL/Dynamics/SingletonGenericTables.lean#L59)
- [`CQL.HighSingleton.generic_payoff_ranking`](../../CQL/Dynamics/SingletonGenericTables.lean#L84)
- [`CQL.HighSingleton.generic_hitting_tables`](../../CQL/Dynamics/SingletonGenericTables.lean#L115)

### Main.Th6.item2

Printed part · PDF 24 · TeX 916

At each fixed shift below the stated sufficient cutoff, all menu-wise strict VE have disjoint locally unique converging branches with joint exponential stability. Every other SVE is linearly unstable. A common tail gives at least h stable, h−1 unstable and 2h−1 total roots, with positive harmonic capture of each stable root from every admissible prior.

- [`CQL.HighSingleton.menu_equilibria_finite`](../../CQL/Dynamics/SingletonMenuBranches.lean#L18)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)
- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)
- [`CQL.Direct.low_shift_selection`](../../CQL/Direct/LowShiftSelection.lean#L22)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

### Main.Th6.joint-stability

Obligation · PDF 24 · TeX 916

For fixed z below −R/δ a common finite threshold gives local exponential stability of each branch at the joint state with its own choice frequencies, over the admissible joint domain.

- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)

### Main.Th6.local-branches

Obligation · PDF 24 · TeX 916

All menu-wise strict VE at a fixed shift admit disjoint neighborhoods with unique nearby SVE at every sufficiently large β. These roots vary continuously on a tail and converge to the designated VE, including when there are ties between menus.

- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)
- [`CQL.HighSingleton.menu_equilibria_finite`](../../CQL/Dynamics/SingletonMenuBranches.lean#L18)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)

### Main.Th6.others-unstable

Obligation · PDF 24 · TeX 916

Outside the contemporaneous image of the strict branches every SVE at sufficiently large β has a normalized eigenvalue with positive real part which is also a joint tangent eigenvalue. This implication gives no count of such roots.

- [`CQL.HighSingleton.low_shift_others_unstable`](../../CQL/Dynamics/LowTrace.lean#L125)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)
- [`CQL.jointTangentJacobian_complexRoots`](../../CQL/Dynamics/LocalSpectrum.lean#L53)

### Main.Th6.stable-capture

Obligation · PDF 24 · TeX 916

For any matching physical model, every branch root and every joint locally asymptotically stable SVE have strictly positive probability of joint convergence under the stipulated sampling and moment assumptions, for every initial valuation and positive prior vector.

- [`CQL.HighSingleton.stable_selection`](../../CQL/Probability/SingletonHitSelection.lean#L41)
- [`CQL.HighSingleton.low_shift_capture`](../../CQL/Probability/SingletonClassification.lean#L56)
- [`CQL.HighSingleton.menu_branch_selection`](../../CQL/Probability/SingletonHitSelection.lean#L57)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

### Main.Th6.stable-count

Obligation · PDF 24 · TeX 916

At each fixed qualifying shift every β above one finite threshold has a finite subset of h distinct SVE, all locally exponentially stable under both dynamics.

- [`CQL.HighSingleton.hitting_branches`](../../CQL/Dynamics/SingletonHitBranches.lean#L30)
- [`CQL.HighSingleton.stable_count`](../../CQL/Dynamics/SingletonHitBranches.lean#L53)
- [`CQL.HighSingleton.low_shift_classification`](../../CQL/Probability/SingletonClassification.lean#L26)

### Main.Th6.total-count

Obligation · PDF 24 · TeX 916

For each sufficiently negative fixed shift, every sufficiently high sensitivity gives at least 2h−1 distinct SVE, with no genericity premise.

- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)

### Main.Th6.unstable-count

Obligation · PDF 24 · TeX 916

For each sufficiently negative fixed shift, every sufficiently high sensitivity gives at least h−1 distinct linearly unstable SVE.

- [`CQL.Direct.low_shift_counts`](../../CQL/Direct/LowShiftCounts.lean#L22)

## Main.uniform_shift

Support · PDF 24 · TeX 924–929

The consistent pure valuation is affine in z. Priority and competitive surplus yield strict winners and the high-sensitivity concentration bound. The paired count and the fixed β&gt;0 consequence follow with the stronger simultaneous conditions t≥T and βt≥B, and the original-scale error vanishes at fixed β.

- [`CQL.HighSingleton.selectorValues_balance`](../../CQL/Equilibrium/SingletonFrozen.lean#L30)
- [`CQL.HighSingleton.hitting_assignment`](../../CQL/Equilibrium/SingletonHittingAssignment.lean#L46)
- [`CQL.HighSingleton.low_shift_assessment_surplus`](../../CQL/Dynamics/LowTraceBounds.lean#L62)
- [`CQL.HighSingleton.low_trace_weighted_max`](../../CQL/Dynamics/LowTraceBounds.lean#L90)
- [`CQL.HighSingleton.paired_stable_count`](../../CQL/Dynamics/SingletonPairs.lean#L89)
- [`CQL.HighSingleton.uniform_low`](../../CQL/Probability/SingletonUniformLow.lean#L28)
- [`CQL.HighSingleton.uniform_selector_limit`](../../CQL/Probability/SingletonUniformLow.lean#L66)
- [`CQL.HighSingleton.uniform_fixed_sensitivity`](../../CQL/Probability/SingletonUniformLow.lean#L53)
- [`CQL.HighSingleton.uniform_selection`](../../CQL/Probability/SingletonUniformLow.lean#L100)

## Main.disjoint

Support · PDF 24 · TeX 929

An equivalence with I × Bool labels disjoint pairs. Every minimal hitting set takes exactly one element of each pair. The grand menu introduces no further restriction, including for one pair. This gives h=2^|I| and at least that many stable SVE for each fixed low shift at all sufficiently high sensitivities.

- [`CQL.HighSingleton.pairPick_minimal`](../../CQL/Dynamics/SingletonPairs.lean#L56)
- [`CQL.HighSingleton.pairPick_injective`](../../CQL/Dynamics/SingletonPairs.lean#L23)
- [`CQL.HighSingleton.paired_hitting_family`](../../CQL/Dynamics/SingletonPairs.lean#L65)
- [`CQL.HighSingleton.paired_hitting_count`](../../CQL/Dynamics/SingletonPairs.lean#L81)
- [`CQL.HighSingleton.paired_stable_count`](../../CQL/Dynamics/SingletonPairs.lean#L89)

## Corollary 1

**Full binary support** · `Main.Cor1`

PDF 24 · TeX 931–934

With all binary menus present, complements of singletons give n distinct strictly ordered VE, each with its designated unique minimum for every qualifying shift. At a common high sensitivity each has a locally unique stable continuation with positive joint capture for every prior. No genericity or restriction on larger menus is needed.

- [`CQL.HighSingleton.binary_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L84)
- [`CQL.HighSingleton.binary_hitting_count`](../../CQL/Equilibrium/SingletonHitting.lean#L103)
- [`CQL.HighSingleton.binary_strict_order`](../../CQL/Dynamics/SingletonHitBranches.lean#L68)
- [`CQL.HighSingleton.binary_low_equilibria`](../../CQL/Probability/SingletonHitSelection.lean#L17)
- [`CQL.HighSingleton.binary_low_selection`](../../CQL/Probability/SingletonHitSelection.lean#L65)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

### Main.Cor1.designated-bottom

Obligation · PDF 24 · TeX 933

Every omitted class is uniquely lowest for its corresponding strict VE. The n valuations are distinct and full binary support ensures all pairwise comparisons without any exceptional payoff set.

- [`CQL.HighSingleton.binary_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L84)
- [`CQL.HighSingleton.binary_hitting_count`](../../CQL/Equilibrium/SingletonHitting.lean#L103)
- [`CQL.HighSingleton.binary_strict_order`](../../CQL/Dynamics/SingletonHitBranches.lean#L68)
- [`CQL.HighSingleton.binary_low_equilibria`](../../CQL/Probability/SingletonHitSelection.lean#L17)

### Main.Cor1.joint-stability

Obligation · PDF 24 · TeX 933

For a fixed qualifying shift the n branches converge to their assigned limits in pairwise disjoint neighborhoods, with local uniqueness and joint exponential stability for every β on the common tail.

- [`CQL.HighSingleton.binary_low_equilibria`](../../CQL/Probability/SingletonHitSelection.lean#L17)
- [`CQL.HighSingleton.binary_low_selection`](../../CQL/Probability/SingletonHitSelection.lean#L65)
- [`CQL.HighSingleton.simultaneous_menu_branches`](../../CQL/Dynamics/SingletonMenuBranches.lean#L40)
- [`CQL.HighSingleton.covered_strict_branch`](../../CQL/Dynamics/CoveredSingleton.lean#L17)

### Main.Cor1.stable-capture

Obligation · PDF 24 · TeX 933

For each of those same n distinct roots the matching physical process has positive probability of joint convergence for every finite initial valuation, every positive real prior count and every admissible reward law.

- [`CQL.HighSingleton.binary_low_selection`](../../CQL/Probability/SingletonHitSelection.lean#L65)
- [`CQL.HighSingleton.stable_selection`](../../CQL/Probability/SingletonHitSelection.lean#L41)
- [`CQL.Probability.ObjectiveSampling.positive_joint_selection`](../../CQL/Probability/StableSelection.lean#L129)

## Main.rank

Support · PDF 25 · TeX 936

Binary support identifies the hitting sets and forces a total order. With full inclusion-monotone support and common singleton mass, every order is realized for low z and there are at least n! distinct locally exponentially stable SVE at each sufficiently high β for that fixed z.

- [`CQL.HighSingleton.binary_hittingFamily`](../../CQL/Equilibrium/SingletonHitting.lean#L84)
- [`CQL.HighSingleton.binary_strict_order`](../../CQL/Dynamics/SingletonHitBranches.lean#L68)
- [`CQL.HighSingleton.equal_low_rankings`](../../CQL/Dynamics/EqualSingletonRankings.lean#L18)
- [`CQL.HighSingleton.singleton_ranking_branches`](../../CQL/Dynamics/EqualSingletonRankings.lean#L41)

## Main.cycle

Example · PDF 25–26 · TeX 950–1021

The five physical arms reduce to AB, BC, C at mass one third each with the displayed means and feedback signs. At zero shift the unique SVE is zero for every finite sensitivity and both linearizations are unstable above eight. A relative open family at shift 1/100 has a common finite tail with no asymptotically stable SVE, periodic limit sets off the stable sets of both flows and almost sure periodic limits and nonconvergence under harmonic learning.

- [`CQL.Cycling.Robust.Figure.physical_table`](../../CQL/CyclingCorner/Physical.lean#L25)
- [`CQL.Cycling.Robust.Figure.primitives`](../../CQL/CyclingCorner/Figure.lean#L27)
- [`CQL.Cycling.Robust.Figure.centered_case`](../../CQL/CyclingCorner/Physical.lean#L53)
- [`CQL.Cycling.Robust.Figure.centered_normalized`](../../CQL/CyclingCorner/Physical.lean#L42)
- [`CQL.Cycling.Robust.Figure.feedback_table`](../../CQL/CyclingCorner/Application.lean#L64)
- [`CQL.Cycling.Robust.Figure.positive_table`](../../CQL/CyclingCorner/Application.lean#L32)
- [`CQL.Cycling.Robust.Figure.positive_family`](../../CQL/CyclingCorner/Application.lean#L68)
- [`CQL.Cycling.Robust.RobustCycling.off_stable`](../../CQL/StochasticCycle/Persistent.lean#L25)
- [`CQL.Cycling.Robust.PhysicalSelection.joint`](../../CQL/StochasticCycle/Physical.lean#L48)
- [`CQL.hyperbolicLinearization`](../../CQL/Dynamics/HyperbolicStability.lean#L22)
- [`CQL.localStabilityCorrespondence`](../../CQL/Dynamics/HyperbolicStability.lean#L33)

## Theorem 7

**Persistent cycling** · `Main.Th7`

PDF 26 · TeX 1023–1033

With ε = 1/100 one relative open neighborhood and inclusive finite threshold give unique SVE, both linear instabilities, a nontrivial periodic omega-limit off each stable set, and almost surely one sampled joint cycle with no valuation or choice-profile limit for each physical law and prior.

- [`CQL.Cycling.Robust.persistent_cycling`](../../CQL/StochasticCycle/Persistent.lean#L53)
- [`CQL.Cycling.Robust.RobustCycling`](../../CQL/StochasticCycle/Robust.lean#L30)
- [`CQL.Cycling.Robust.SourceInstability.both_unstable`](../../CQL/Examples/RobustFocus.lean#L64)
- [`CQL.Cycling.Robust.RobustCycling.off_stable`](../../CQL/StochasticCycle/Persistent.lean#L25)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection.joint`](../../CQL/StochasticCycle/Physical.lean#L48)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)

### Main.Th7.uniform-uniqueness

Obligation · PDF 26 · TeX 1025–1027

Choose ε = 1/100. One relatively open neighborhood on exactly AB, BC, C and one finite positive threshold give a unique SVE for every tree there and every sensitivity on that tail.

- [`CQL.Cycling.Robust.uniform_uniqueness`](../../CQL/Examples/RobustUnique.lean#L157)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)

### Main.Th7.both-instabilities

Obligation · PDF 26 · TeX 1027

Throughout the same range the normalized and intrinsic joint Jacobians at the SVE have a common characteristic root with strictly positive real part.

- [`CQL.Cycling.Robust.uniform_both_instabilities`](../../CQL/Examples/RobustFocus.lean#L124)
- [`CQL.Cycling.Robust.SourceInstability.both_unstable`](../../CQL/Examples/RobustFocus.lean#L64)
- [`CQL.Cycling.Robust.Θ.normalized_roots`](../../CQL/Examples/RobustFocusTransport.lean#L57)
- [`CQL.Cycling.Robust.Θ.joint_roots`](../../CQL/Examples/RobustFocusTransport.lean#L69)
- [`CQL.relativeJointDrift_embedded`](../../CQL/Dynamics/RelativeJointDynamics.lean#L72)

### Main.Th7.item1

Printed part · PDF 26 · TeX 1027

At ε = 1/100, one open neighborhood in the three positive masses summing to one and five free means and one finite positive threshold give a unique SVE and both linear instabilities for all qualifying trees and finite sensitivities, including the endpoint.

- [`CQL.Cycling.Robust.uniform_both_instabilities`](../../CQL/Examples/RobustFocus.lean#L124)
- [`CQL.Cycling.Robust.uniform_source_instability`](../../CQL/Examples/RobustFocus.lean#L111)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)

### Main.Th7.item2

Printed part · PDF 26 · TeX 1029

The normalized and joint trajectories off their respective global stable sets have full nonconstant periodic omega-limit images, with one common positive-center neighborhood and sensitivity threshold.

- [`CQL.Cycling.Robust.persistent_dynamics`](../../CQL/JointCycle/Persistent.lean#L15)

### Main.Th7.periodic-limits

Obligation · PDF 26 · TeX 1029

With ε = 1/100, one relative open neighborhood and one inclusive finite sensitivity tail work for both the normalized and joint asynchronous flows. Each trajectory outside its equilibrium’s stable set has exactly one nontrivial periodic orbit as omega-limit.

- [`CQL.Cycling.Robust.persistent_dynamics`](../../CQL/JointCycle/Persistent.lean#L15)
- [`CQL.Cycling.Robust.stable_iff`](../../CQL/JointCycle/Forward.lean#L25)
- [`CQL.Cycling.Robust.Θ.stable_iff_shift`](../../CQL/Quotient/StableLine.lean#L90)

### Main.Th7.item3

Printed part · PDF 26 · TeX 1031

On the same robust range and for every finite initial valuation, positive prior counts and maintained physical law, the sampled (v,x) cluster set almost surely equals the image of one nonconstant joint solution of positive period. Valuations and current menu-choice profiles fail to converge on that event.

- [`CQL.Cycling.Robust.persistent_cycling`](../../CQL/StochasticCycle/Persistent.lean#L53)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection.joint`](../../CQL/StochasticCycle/Physical.lean#L48)
- [`CQL.Cycling.Robust.GridSelection`](../../CQL/StochasticCycle/Limits.lean#L22)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)
- [`CQL.Cycling.Robust.ObservableVariation`](../../CQL/Examples/RobustObservation.lean#L117)

### Main.Th7.nonconvergence

Obligation · PDF 26 · TeX 1031

At ε = 1/100 one relative open neighborhood and one finite positive inclusive threshold give almost sure nonconvergence of the valuation and menu-choice probability vectors for every fixed qualifying tree, β, physical law and prior.

- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.PhysicalVariation`](../../CQL/Welfare/RobustEscapeOrder.lean#L27)
- [`CQL.Cycling.Robust.ObservableVariation`](../../CQL/Examples/RobustObservation.lean#L117)
- [`CQL.Cycling.Robust.EquilibriumNonconvergence.variation`](../../CQL/Welfare/RobustEscapeOrder.lean#L37)
- [`CQL.Cycling.Robust.variation_of_no_joint_limit`](../../CQL/Examples/RobustObservedLimits.lean#L91)
- [`CQL.Cycling.Robust.plus_welfare_variation`](../../CQL/Welfare/RobustEscapeOrder.lean#L81)

### Main.Th7.stochastic-cycle

Obligation · PDF 26 · TeX 1031

At each admissible specification on the common closed tail the harmonic (v,x) limit set almost surely equals a nonconstant orbit of the asynchronous equation (5). The orbit can depend on the sample.

- [`CQL.Cycling.Robust.persistent_cycling`](../../CQL/StochasticCycle/Persistent.lean#L53)
- [`CQL.Cycling.Robust.RobustCycling.five_arm`](../../CQL/StochasticCycle/Persistent.lean#L43)
- [`CQL.Cycling.Robust.PhysicalSelection.joint`](../../CQL/StochasticCycle/Physical.lean#L48)
- [`CQL.Cycling.Robust.GridCycle`](../../CQL/StochasticCycle/Projection.lean#L51)

## Main.plane

Support · PDF 26–27 · TeX 1035–1038

On one relative neighborhood of θ+ and for every finite β at or above one threshold, the invariant plane attracts exponentially and its source repels. The three-dimensional analytic global joint stable manifold meets the plane exactly at the equilibrium. Nonstationary planar and off-manifold joint trajectories have periodic omega-limits. Under the maintained sampling and moment assumptions the stochastic limit set almost surely excludes the equilibrium. The same geometry and alternatives hold at the centered table for every β &gt; 8.

- [`CQL.Cycling.Robust.persistent_manifold`](../../CQL/StableGraph/Application.lean#L33)
- [`CQL.Cycling.Robust.centered_manifold`](../../CQL/StableGraph/Application.lean#L27)
- [`CQL.Cycling.Robust.RobustCycling.manifold`](../../CQL/StableGraph/Application.lean#L23)
- [`CQL.Cycling.Robust.SourceData.manifold`](../../CQL/StableGraph/Pullback.lean#L46)
- [`CQL.Cycling.Robust.SourceData.stable_graph`](../../CQL/StableGraph/Injection.lean#L22)
- [`CQL.Cycling.Robust.SourceData.in_plane`](../../CQL/StableGraph/Injection.lean#L30)
- [`CQL.Cycling.Robust.SourceData.normal_injective`](../../CQL/StableGraph/Injection.lean#L54)
- [`CQL.Cycling.Robust.JointManifold.parametric`](../../CQL/StableGraph/Pullback.lean#L33)
- [`CQL.Cycling.Robust.JointManifold.chart`](../../CQL/StableGraph/Pullback.lean#L25)
- [`CQL.Cycling.Robust.JointManifold.graph`](../../CQL/StableGraph/Pullback.lean#L30)
- [`CQL.Cycling.Robust.JointManifold.statistic`](../../CQL/StableGraph/Pullback.lean#L31)
- [`CQL.Cycling.Robust.JointManifold.intersection`](../../CQL/StableGraph/Pullback.lean#L36)
- [`CQL.Cycling.Robust.Θ.errors_exp`](../../CQL/Examples/RobustForward.lean#L112)
- [`CQL.Cycling.Robust.Θ.invariant_plane`](../../CQL/Examples/RobustForward.lean#L117)
- [`CQL.Cycling.Robust.Θ.attraction`](../../CQL/Examples/RobustForward.lean#L181)
- [`CQL.Cycling.Robust.Θ.project_trapped`](../../CQL/Examples/RobustForward.lean#L124)
- [`CQL.Cycling.Robust.uniform_source_instability`](../../CQL/Examples/RobustFocus.lean#L111)
- [`CQL.Cycling.Robust.SourceInstability.joint_counts`](../../CQL/Examples/RobustFocus.lean#L74)
- [`CQL.Cycling.Robust.PlanarCycle.sufficient`](../../CQL/PlaneCycle/Transport.lean#L28)
- [`CQL.Cycling.Robust.FullCycle.joint`](../../CQL/JointCycle/Assembled.lean#L39)
- [`CQL.Cycling.Robust.stable_iff`](../../CQL/JointCycle/Forward.lean#L25)
- [`CQL.Cycling.Robust.limits_iff_stable`](../../CQL/JointCycle/Forward.lean#L33)
- [`CQL.Cycling.Robust.statistic_stable_iff`](../../CQL/JointCycle/Sufficient.lean#L27)
- [`CQL.Cycling.Robust.GapSourceLine.stable`](../../CQL/Quotient/Ranges.lean#L40)
- [`CQL.Cycling.Robust.PhysicalSelection.selected`](../../CQL/StochasticCycle/Robust.lean#L23)
- [`CQL.Cycling.Robust.SelectedOrbit.exclusion`](../../CQL/Welfare/CompactCrossPhysical.lean#L69)

## Main.minimal

Support · PDF 27 · TeX 1046–1056

Persistent harmonic cycling requires at least three active classes, five available alternatives and three supported class menus. Figure 4 attains all three together with fixed-support robustness. Deletions and all two-menu overlaps converge. Both instability examples, feedback failure at positive sensitivity and the relative trace and determinant identities are included.

- [`CQL.MinimumSizes.sizes`](../../CQL/MinimumSizes/Application.lean#L24)
- [`CQL.MinimumSizes.witness`](../../CQL/MinimumSizes/Application.lean#L28)
- [`CQL.MinimumSizes.sizes_witness`](../../CQL/MinimumSizes/Application.lean#L31)
- [`CQL.MinimumSizes.least`](../../CQL/MinimumSizes/Application.lean#L35)
- [`CQL.MinimumSizes.attained`](../../CQL/MinimumSizes/Application.lean#L45)
- [`CQL.MinimumSizes.lower_harmonic`](../../CQL/MinimumSizes/Bounded.lean#L63)
- [`CQL.MinimumSizes.uniform_sharp`](../../CQL/MinimumSizes/Example.lean#L23)
- [`CQL.MinimumSizes.sharp`](../../CQL/MinimumSizes/Attainment.lean#L16)
- [`CQL.MinimumSizes.convergence_below`](../../CQL/MinimumSizes/Bounded.lean#L38)
- [`CQL.MinimumSizes.Deleted`](../../CQL/MinimumSizes/Deletion.lean#L21)
- [`CQL.MinimumSizes.deletion_size`](../../CQL/MinimumSizes/Deletion.lean#L26)
- [`CQL.MinimumSizes.deletion`](../../CQL/MinimumSizes/Deletion.lean#L42)
- [`CQL.MinimumSizes.singleton_pattern`](../../CQL/MinimumSizes/Patterns.lean#L14)
- [`CQL.MinimumSizes.ternary_pattern`](../../CQL/MinimumSizes/Patterns.lean#L22)
- [`CQL.Probability.ObjectiveSampling.size_bounds_of_nonconvergence`](../../CQL/Probability/CyclingBounds.lean#L68)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_twoMenus`](../../CQL/Probability/TwoMenuConvergence.lean#L24)
- [`CQL.ExtraCycle.singleton_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L61)
- [`CQL.ExtraCycle.ternary_table`](../../CQL/Examples/ExtraCycleDerivative.lean#L67)
- [`CQL.ExtraCycle.Objective.reduction`](../../CQL/Examples/ExtraCycleObjective.lean#L138)
- [`CQL.ExtraCycle.Objective.sampling`](../../CQL/Examples/ExtraCycleObjective.lean#L176)
- [`CQL.Cycling.Robust.Figure.feedback_table`](../../CQL/CyclingCorner/Application.lean#L64)
- [`CQL.Cycling.Robust.Figure.positive_family`](../../CQL/CyclingCorner/Application.lean#L68)
- [`CQL.ThreeClass.trace_formula`](../../CQL/Dynamics/ThreeStatistics.lean#L44)
- [`CQL.ThreeClass.split`](../../CQL/Dynamics/ThreeRoots.lean#L24)
- [`CQL.ThreeClass.two`](../../CQL/Dynamics/RelativePolynomial.lean#L35)
- [`CQL.ThreeClass.pair_trace`](../../CQL/Dynamics/RelativePolynomial.lean#L52)
- [`CQL.ThreeClass.pair_prod`](../../CQL/Dynamics/RelativePolynomial.lean#L60)

## Main.stability_math

Support · PDF 27–28 · TeX 1050–1067

For three classes the relative roots have sum T and product d. Condition (10) gives T ≤ −2. At every all-hyperbolic level a positive-determinant SVE exists, negative determinant gives one expanding direction and positive determinant with T &gt; 0 gives two. The positive-trace test on every positive-determinant SVE characterizes absence of a stable SVE and almost-sure valuation nonconvergence from every finite prior. Only finitely many levels per tree fail hyperbolicity.

- [`CQL.GenericSelection.roots`](../../CQL/GenericSelection/Spectrum.lean#L18)
- [`CQL.GenericSelection.restoring`](../../CQL/GenericSelection/Spectrum.lean#L32)
- [`CQL.GenericSelection.equilibrium_bound`](../../CQL/GenericSelection/Spectrum.lean#L45)
- [`CQL.GenericSelection.at_zero`](../../CQL/GenericSelection/Spectrum.lean#L52)
- [`CQL.GenericSelection.threshold`](../../CQL/GenericSelection/Test.lean#L18)
- [`CQL.GenericSelection.corrective`](../../CQL/GenericSelection/Test.lean#L32)
- [`CQL.GenericSelection.test`](../../CQL/GenericSelection/Test.lean#L41)
- [`CQL.GenericSelection.physical`](../../CQL/GenericSelection/Application.lean#L23)
- [`CQL.GenericSelection.every_prior`](../../CQL/GenericSelection/Application.lean#L34)
- [`CQL.ThreeClass.main_lemma`](../../CQL/Dynamics/ThreeIndex.lean#L33)
- [`CQL.ThreeArguments.fixed_range`](../../CQL/ThreeArguments/Range.lean#L32)

## Lemma 3.1

**Absence of stable SVE with three classes** · `Main.L3.1`

PDF 27 · TeX 1058–1066

For any three retained classes and finite β ≥ 0 with all SVE hyperbolic, some SVE has d &gt; 0. No joint asymptotically stable SVE exists iff every positive-determinant SVE has T &gt; 0.

- [`CQL.ThreeClass.main_lemma`](../../CQL/Dynamics/ThreeIndex.lean#L33)
- [`CQL.ThreeClass.statistic`](../../CQL/Dynamics/ThreeStatistics.lean#L26)
- [`CQL.ThreeClass.d`](../../CQL/Dynamics/ThreeStatistics.lean#L24)

### Main.L3.1.positive-determinant

Obligation · PDF 27 · TeX 1060

At least one SVE has det(I − Dg) &gt; 0 at each entirely hyperbolic fiber. No absence assumption is needed.

- [`CQL.ThreeClass.positive`](../../CQL/Dynamics/ThreeIndex.lean#L30)
- [`CQL.ThreeClass.degree`](../../CQL/Dynamics/ThreeIndex.lean#L26)

### Main.L3.1.trace-criterion

Obligation · PDF 27 · TeX 1061–1065

The equivalence uses local asymptotic stability at (v, Λ(v)) in the positive simplex and strict trace positivity at every SVE with d &gt; 0.

- [`CQL.ThreeClass.main_lemma`](../../CQL/Dynamics/ThreeIndex.lean#L33)
- [`CQL.ThreeClass.absence`](../../CQL/Dynamics/ThreeStability.lean#L59)
- [`CQL.ThreeClass.statistic`](../../CQL/Dynamics/ThreeStatistics.lean#L26)

## Main.oracle

Context · PDF 28 · TeX 1072–1087

With fixed implementation, unrestricted common scores at each positive sensitivity have the closure value as their supremum. Every strict ranking is a limit. Finite equality holds exactly when all ranking values coincide. Zero sensitivity gives uniform choice.

- [`CQL.RankingClocks.normalize`](../../CQL/RankingClocks/Benchmark.lean#L16)
- [`CQL.RankingClocks.attainable`](../../CQL/RankingClocks/Benchmark.lean#L22)
- [`CQL.RankingClocks.finite_supremum`](../../CQL/RankingClocks/Benchmark.lean#L32)
- [`CQL.RankingClocks.finite_iff`](../../CQL/RankingClocks/Benchmark.lean#L44)
- [`CQL.RankingClocks.limit_needed`](../../CQL/RankingClocks/Benchmark.lean#L49)
- [`CQL.logit_zero`](../../CQL/Core/Logit.lean#L83)
- [`CQL.logitProfile_mem_commonScoreClosure`](../../CQL/Welfare/StrictLimits.lean#L26)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)
- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)
- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)

## Proposition 4

**The informed coarse benchmark** · `Main.P4`

PDF 28 · TeX 1089–1111

With implementation fixed, ranking attainment, generic purity of the induced policy and the menu-efficiency criterion all follow from F.1.

- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)
- [`CQL.generically_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L189)
- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)
- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)

### Main.P4.maximum

Obligation · PDF 28 · TeX 1091–1099

The maximum on the common-score closure equals the largest strict-ranking payoff. Each such ranking is a closure policy.

- [`CQL.isGreatest_rankingWelfare`](../../CQL/Welfare/RankingOracle.lean#L120)
- [`CQL.rankingProfile_mem_commonScoreClosure`](../../CQL/Welfare/RankingOracle.lean#L35)
- [`CQL.welfare_rankingProfile`](../../CQL/Welfare/RankingOracle.lean#L81)
- [`CQL.isGreatest_coarseWelfare`](../../CQL/Welfare/Benchmark.lean#L75)

### Main.P4.generic-purity

Obligation · PDF 28 · TeX 1100

For generic joint masses and incidence payoffs the maximizing induced policy is uniquely pure. Orders inducing that policy may tie.

- [`CQL.generically_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L189)
- [`CQL.exists_open_dense_uniqueRankingOptimum`](../../CQL/Welfare/GenericRanking.lean#L167)

### Main.P4.efficiency

Obligation · PDF 28 · TeX 1101–1110

With unique winners, equality to the weighted menu maxima holds exactly for an acyclic efficient graph.

- [`CQL.coarseWelfare_eq_menuWelfare_iff`](../../CQL/Welfare/RankingOracle.lean#L158)

## Main.welfare_statistic

Support · PDF 29 · TeX 1127–1147

W is current logit payoff Σ Λg, H is Σ xₛvₛ and the average uses the first N physical rewards. The prior discrepancy tends to zero almost surely.

- [`CQL.welfareStatistic`](../../CQL/Welfare/Statistic.lean#L22)
- [`CQL.expectedWelfare`](../../CQL/Welfare/Statistic.lean#L26)
- [`CQL.expectedWelfare_eq_sum_propensity_mul_assessment`](../../CQL/Welfare/StatisticFlow.lean#L30)
- [`CQL.realizedWelfare`](../../CQL/Welfare/Statistic.lean#L31)
- [`CQL.Probability.ObjectiveSampling.welfareAccounting_and_accumulation`](../../CQL/Welfare/Accumulation.lean#L161)
- [`CQL.WelfareAccumulation.difference`](../../CQL/Welfare/Accumulation.lean#L86)

## Proposition 5

**Welfare without convergence** · `Main.P5`

PDF 29 · TeX 1149–1164

For fixed finite β ≥ 0, arbitrary scores and positive priors, one physical probability-one event gives the attained interval, the convergence equivalence, the coarse limsup bound and its exact equality criterion.

- [`CQL.Probability.ObjectiveSampling.welfare_main`](../../CQL/Welfare/WithoutConvergence.lean#L73)
- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L30)

### Main.P5.cluster-interval

Obligation · PDF 29 · TeX 1151–1158

The scalar cluster set equals H(L) for the sampled retained joint limit set. It fills the closed interval with both extrema attained, even when they coincide.

- [`CQL.Probability.ObjectiveSampling.welfare_main`](../../CQL/Welfare/WithoutConvergence.lean#L73)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)
- [`CQL.WelfareAccumulation.projection`](../../CQL/Welfare/Accumulation.lean#L87)
- [`CQL.WelfareAccumulation.interval`](../../CQL/Welfare/Accumulation.lean#L88)
- [`CQL.WelfareAccumulation.minimum`](../../CQL/Welfare/Accumulation.lean#L89)
- [`CQL.WelfareAccumulation.maximum`](../../CQL/Welfare/Accumulation.lean#L90)

### Main.P5.item1

Printed part · PDF 29 · TeX 1155–1160

The identical reward path and discrete joint samples determine both the full cluster interval and convergence exactly for constant expected payoff on L.

- [`CQL.Probability.ObjectiveSampling.welfare_main`](../../CQL/Welfare/WithoutConvergence.lean#L73)
- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.interval`](../../CQL/Welfare/WithoutConvergence.lean#L33)
- [`CQL.WelfareWithoutConvergence.converges`](../../CQL/Welfare/WithoutConvergence.lean#L37)

### Main.P5.convergence-criterion

Obligation · PDF 29 · TeX 1159–1160

For each real c the average tends to c iff W equals c everywhere on L. Tail bounds and the two extrema exclude escape and prove both implications.

- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.converges`](../../CQL/Welfare/WithoutConvergence.lean#L37)
- [`CQL.WelfareAccumulation.convergence`](../../CQL/Welfare/Accumulation.lean#L91)
- [`CQL.welfareStatistic_const_iff`](../../CQL/Welfare/StatisticFlow.lean#L116)

### Main.P5.item2

Printed part · PDF 29 · TeX 1161–1162

The actual limsup is bounded by the common-score oracle and attains it precisely when the payoffs of all strict class rankings coincide.

- [`CQL.Probability.ObjectiveSampling.welfare_main`](../../CQL/Welfare/WithoutConvergence.lean#L73)
- [`CQL.WelfareWithoutConvergence.upper`](../../CQL/Welfare/WithoutConvergence.lean#L38)
- [`CQL.WelfareWithoutConvergence.equality`](../../CQL/Welfare/WithoutConvergence.lean#L39)

### Main.P5.oracle-equality

Obligation · PDF 29 · TeX 1161–1162

Equality of the limsup with the oracle is equivalent to pairwise equality of all retained ranking payoffs. Full logit support includes β = 0.

- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.equality`](../../CQL/Welfare/WithoutConvergence.lean#L39)
- [`CQL.welfareStatistic_max_oracle`](../../CQL/Welfare/OracleEquality.lean#L107)
- [`CQL.expectedWelfare_eq_coarse_iff`](../../CQL/Welfare/OracleEquality.lean#L83)

### Main.P5.oracle-bound

Obligation · PDF 29 · TeX 1161

The attained maximum H on L equals the scalar limsup and is bounded above by the informed coarse benchmark without convergence of the state.

- [`CQL.Probability.ObjectiveSampling.welfareWithoutConvergence`](../../CQL/Welfare/WithoutConvergence.lean#L62)
- [`CQL.WelfareWithoutConvergence.maximum`](../../CQL/Welfare/WithoutConvergence.lean#L35)
- [`CQL.WelfareWithoutConvergence.upper`](../../CQL/Welfare/WithoutConvergence.lean#L38)
- [`CQL.welfareStatistic_max_oracle`](../../CQL/Welfare/OracleEquality.lean#L107)

## Main.welfare_interpretation

Support · PDF 29 · TeX 1166–1175

The actual last turn has positive limiting share. H′ = W − H and both constancy directions imply persistent variation when W varies on L. Periodic losses obey both bounds and the finite-β limsup is strict unless rankings tie.

- [`CQL.Probability.retainedMesh_recent_share`](../../CQL/Welfare/RealizedLimits.lean#L28)
- [`CQL.IsJointTrajectoryOn.hasDerivAt_welfareStatistic`](../../CQL/Welfare/StatisticFlow.lean#L67)
- [`CQL.Probability.ObjectiveSampling.welfare_main`](../../CQL/Welfare/WithoutConvergence.lean#L73)
- [`CQL.Probability.ObjectiveSampling.realized_welfare_and_cycle`](../../CQL/Welfare/RealizedLimits.lean#L47)
- [`CQL.welfareStatistic_strict_oracle`](../../CQL/Welfare/OracleEquality.lean#L117)
- [`CQL.expectedWelfare_plackettLuce`](../../CQL/Welfare/OracleEquality.lean#L65)

## Corollary 2

**Welfare along the cycle** · `Main.Cor2`

PDF 30 · TeX 1197–1213

At ε = 1/100 the realized liminf is below unique SVE welfare and that welfare is below the limsup. The limsup is strictly below 19/75, in turn below 7/12. On one relative neighborhood and common tail the full strict ordering holds almost surely with the perturbed benchmarks.

- [`CQL.Cycling.Robust.plus_welfare_variation`](../../CQL/Welfare/RobustEscapeOrder.lean#L81)
- [`CQL.Cycling.Robust.plus_gap`](../../CQL/Welfare/RobustComparison.lean#L84)
- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)
- [`CQL.Cycling.Robust.Θ.welfare_avoid`](../../CQL/Welfare/RobustBenchmarks.lean#L66)
- [`CQL.Cycling.Robust.Θ.coarse_eq`](../../CQL/Welfare/RobustBenchmarks.lean#L83)

### Main.Cor2.equilibrium-comparison

Obligation · PDF 30 · TeX 1199–1209

For every sufficiently large finite β and every admissible prior at θ₊, the actual observed reward averages have liminf strictly below the welfare of the unique SVE and limsup strictly above it on one full-measure event.

- [`CQL.Cycling.Robust.plus_welfare_variation`](../../CQL/Welfare/RobustEscapeOrder.lean#L81)
- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.chain_straddle`](../../CQL/Welfare/CompactCross.lean#L46)
- [`CQL.Cycling.Robust.chain_limit_order`](../../CQL/Welfare/CompactCross.lean#L79)
- [`CQL.Probability.ObjectiveSampling.welfareAccumulation`](../../CQL/Welfare/Accumulation.lean#L175)

### Main.Cor2.benchmark-comparison

Obligation · PDF 30 · TeX 1205–1209

For each finite sensitivity including zero, every maintained physical process and prior at θ₊ have realized limsup strictly below 19/75 almost surely. Avoiding B earns 19/75 and the coarse optimum is 7/12.

- [`CQL.Cycling.Robust.plus_gap`](../../CQL/Welfare/RobustComparison.lean#L84)
- [`CQL.Cycling.Robust.Θ.plus_values`](../../CQL/Welfare/RobustBenchmarks.lean#L130)
- [`CQL.Cycling.Robust.Θ.welfare_avoid`](../../CQL/Welfare/RobustBenchmarks.lean#L66)
- [`CQL.Cycling.Robust.strict_policy`](../../CQL/Welfare/RobustBenchmarks.lean#L41)

### Main.Cor2.perturbations

Obligation · PDF 30 · TeX 1210–1212

The same four strict inequalities hold on a relative neighborhood in all three positive menu masses summing to one and all five incidence means. One finite threshold works for all such perturbations with their own benchmarks.

- [`CQL.Cycling.Robust.uniform_welfare_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L74)
- [`CQL.Cycling.Robust.WelfareOrder`](../../CQL/Welfare/RobustComparison.lean#L39)
- [`CQL.Cycling.Robust.uniform_escape_order`](../../CQL/Welfare/RobustEscapeOrder.lean#L53)
- [`CQL.Cycling.Robust.Θ.welfare_avoid`](../../CQL/Welfare/RobustBenchmarks.lean#L66)
- [`CQL.Cycling.Robust.Θ.coarse_eq`](../../CQL/Welfare/RobustBenchmarks.lean#L83)
- [`CQL.Cycling.Robust.Θ.isOpen_good`](../../CQL/Welfare/RobustBenchmarks.lean#L109)
- [`CQL.Cycling.Robust.Θ.good_plus`](../../CQL/Welfare/RobustBenchmarks.lean#L119)
- [`CQL.TableRelabel.coarse_eq`](../../CQL/Welfare/RelabeledOrbits.lean#L65)

## Main.welfare_gap

Support · PDF 30 · TeX 1215–1241

One relative neighborhood and one positive threshold work for every fixed finite sensitivity at or above the threshold. For each admissible experiment and prior, one almost sure event gives an enclosing projected cycle, repeated crossings and the strict welfare order with local benchmarks. At the reference table the long-run oracle loss exceeds 33/100 at each finite sensitivity and has outer liminf at least 33/100. The drift comparison uses interior filtered records and positive sensitivity.

- [`CQL.Cycling.Robust.Record.uniform`](../../CQL/OrbitWelfare/Application.lean#L85)
- [`CQL.Cycling.Robust.Record.tracking`](../../CQL/OrbitWelfare/Coordinates.lean#L47)
- [`CQL.Cycling.Robust.Record.central_increment`](../../CQL/OrbitWelfare/Gap.lean#L54)
- [`CQL.Cycling.Robust.Record.break_even`](../../CQL/OrbitWelfare/Gap.lean#L63)
- [`CQL.Cycling.Robust.Record.derivative`](../../CQL/OrbitWelfare/Gap.lean#L28)
- [`CQL.Cycling.Robust.Record.negative_drift`](../../CQL/OrbitWelfare/Gap.lean#L44)
- [`CQL.Cycling.Robust.Record.oracle_gap`](../../CQL/OrbitWelfare/Application.lean#L99)

## Main.wine_welfare

Example · PDF 30–31 · TeX 1243–1251

Every ranking receives the same singleton contribution and the oracle chooses Bordeaux in competition. After convergence the low Chianti branch loses 1/3 and the unique high branch loses 1/9 in the sensitivity limit.

- [`CQL.Wine.ranking_law`](../../CQL/Wine/Welfare.lean#L56)
- [`CQL.Wine.singleton_shift`](../../CQL/Wine/Welfare.lean#L49)
- [`CQL.Wine.oracle`](../../CQL/Wine/Welfare.lean#L68)
- [`CQL.Wine.welfare_comparison`](../../CQL/Wine/Application.lean#L121)
- [`CQL.Wine.low_selection`](../../CQL/Wine/Physical.lean#L95)
- [`CQL.Wine.high_selection`](../../CQL/Wine/Physical.lean#L101)

## Main.mixed_limit

Support · PDF 31 · TeX 1253–1277

The b = 2/3 CQL limit chooses C with probabilities 1 and 1/2, earning 2/3 against 5/6. The positive covariance and the strict ranking from static weights 5/8 and 3/8 hold. The modified online rule has its own row Extra.F.reweight.

- [`CQL.ConflictingMenus.Mixed.equilibrium`](../../CQL/Welfare/MixedIllustration.lean#L158)
- [`CQL.ConflictingMenus.Mixed.stability`](../../CQL/Welfare/MixedIllustration.lean#L171)
- [`CQL.ConflictingMenus.Mixed.learning`](../../CQL/Welfare/MixedPhysical.lean#L98)
- [`CQL.ConflictingMenus.Mixed.selected_limits`](../../CQL/Welfare/MixedLimits.lean#L125)
- [`CQL.ConflictingMenus.Mixed.second_eq`](../../CQL/Welfare/MixedLimits.lean#L57)
- [`CQL.ConflictingMenus.Mixed.positive_covariance`](../../CQL/Welfare/MixedRanking.lean#L23)
- [`CQL.ConflictingMenus.Mixed.weighted_strict`](../../CQL/Welfare/MixedRanking.lean#L40)
- [`CQL.ConflictingMenus.Mixed.weighted_policy`](../../CQL/Welfare/MixedRanking.lean#L46)

## Main.welfare_family

Example · PDF 31–32 · TeX 1253–1308

The equal-mass benchmark holds for all real b &gt; 0. Harmonic learning uses the two worked deterministic tables and each fixed finite nonnegative sensitivity before the high-sensitivity limit. Includes the mixed recovery experiment, strict low case, calibrated realized ceiling, universal impossibility and open gap.

- [`CQL.ScoreCompletion.welfare_family`](../../CQL/ScoreCompletion/Application.lean#L129)

## Main.calibration

Context · PDF 31 · TeX 1289

Scores and a single monotone complementary binary rule precede the menu. Constant observations imply almost-sure calibration under the abstract learner restriction.

- [`CQL.OnlineWelfare.Process.ConstantPayoffCalibrated`](../../CQL/Welfare/OnlineAggregation.lean#L70)
- [`CQL.OnlineWelfare.Process.ConstantPayoffCalibrated.homogeneous`](../../CQL/Welfare/OnlineAggregation.lean#L78)
- [`CQL.OnlineWelfare.Process.UsesCommonBinary`](../../CQL/Welfare/OnlineSetting.lean#L103)
- [`CQL.OnlineWelfare.LearningRule`](../../CQL/Welfare/OnlineAggregation.lean#L100)
- [`CQL.OnlineWelfare.no_universal_calibrated_rule`](../../CQL/Welfare/OnlineImpossibility.lean#L101)

## Proposition 6

**A limit to payoff-assessment learning** · `Main.P6`

PDF 32 · TeX 1290–1299

Under pre-menu common monotone choice, the calibrated two-menu obstruction applies to actual realized averages and defeats a universal oracle guarantee.

- [`CQL.OnlineWelfare.no_universal_calibrated_rule`](../../CQL/Welfare/OnlineImpossibility.lean#L101)
- [`CQL.OnlineWelfare.illustration_bounds`](../../CQL/Welfare/OnlineImpossibility.lean#L88)

### Main.P6.example

Obligation · PDF 32 · TeX 1292–1298

On the deterministic b=2/5 tree even calibration limited to homogeneous classes implies almost-sure limsup at most 1/2 against 7/10.

- [`CQL.OnlineWelfare.illustration_bounds`](../../CQL/Welfare/OnlineImpossibility.lean#L88)
- [`CQL.OnlineWelfare.homogeneous_A`](../../CQL/Welfare/OnlineObservations.lean#L85)
- [`CQL.OnlineWelfare.homogeneous_B`](../../CQL/Welfare/OnlineObservations.lean#L91)
- [`CQL.OnlineWelfare.Process.ConstantPayoffCalibrated.homogeneous`](../../CQL/Welfare/OnlineAggregation.lean#L78)

### Main.P6.impossibility

Obligation · PDF 32 · TeX 1292

A total rule on deterministic trees satisfying the stated calibration and common binary restriction cannot guarantee the coarse benchmark even via limsup.

- [`CQL.OnlineWelfare.no_universal_calibrated_rule`](../../CQL/Welfare/OnlineImpossibility.lean#L101)
- [`CQL.OnlineWelfare.illustration_bounds`](../../CQL/Welfare/OnlineImpossibility.lean#L88)
- [`CQL.OnlineWelfare.Realization.ReachesCoarse`](../../CQL/Welfare/OnlineAggregation.lean#L93)

## Main.platform

Context · PDF 32–33 · TeX 1316–1325

The physical menu masses encode the fixed rule and uniform state draw. The active-class equilibrium and harmonic learning conclusions hold at fixed β before limiting expected profit and welfare are evaluated.

- [`CQL.Prominence.Market`](../../CQL/Prominence/Market.lean#L28)
- [`CQL.Prominence.Rule`](../../CQL/Prominence/Market.lean#L38)
- [`CQL.Prominence.Physical.menuMass_rows`](../../CQL/Prominence/PhysicalMarket.lean#L67)
- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)
- [`CQL.Probability.ObjectiveSampling`](../../CQL/Probability/ObjectiveSampling.lean#L157)
- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Prominence.Physical.sve_iff`](../../CQL/Prominence/PhysicalLearning.lean#L61)
- [`CQL.Prominence.Physical.global`](../../CQL/Prominence/PhysicalLearning.lean#L65)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)
- [`CQL.Prominence.selectedMax`](../../CQL/Prominence/SparseOptima.lean#L25)

## Main.two_state

Example · PDF 33–34 · TeX 1330–1344

High-only uniquely maximizes coarse deterministic profit, selling (1,q₂). Informed sales are invariant and no prominence wins the frequency tie. The finest partition converges to the physical means.

- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)
- [`CQL.Prominence.two_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L149)
- [`CQL.Prominence.two_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L165)
- [`CQL.Prominence.two_informed_sales`](../../CQL/Prominence/DeterministicInformed.lean#L40)
- [`CQL.Prominence.two_informed_selected`](../../CQL/Prominence/DeterministicInformed.lean#L52)
- [`CQL.ObjectiveModel.finest_stable`](../../CQL/Dynamics/ConstantTargets.lean#L90)
- [`CQL.Probability.ObjectiveSampling.constantTarget`](../../CQL/Probability/ConstantTargetLearning.lean#L40)

## Main.three_state

Example · PDF 34–35 · TeX 1346–1392

The eight deterministic policies give the stated candidates and threshold. Informed selection is medium-only. High-only welfare is μ\_C and the fixed-rule ranking gains (μ\_h−μ\_C)/J for J=2,3.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)
- [`CQL.Prominence.three_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L157)
- [`CQL.Prominence.three_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L170)
- [`CQL.Prominence.three_informed_sales`](../../CQL/Prominence/DeterministicInformed.lean#L68)
- [`CQL.Prominence.three_informed_selected`](../../CQL/Prominence/DeterministicInformed.lean#L95)
- [`CQL.Prominence.two_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L149)
- [`CQL.Prominence.two_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L165)
- [`CQL.Prominence.two_informed_sales`](../../CQL/Prominence/DeterministicInformed.lean#L40)
- [`CQL.Prominence.two_informed_selected`](../../CQL/Prominence/DeterministicInformed.lean#L52)
- [`CQL.Prominence.oracle_not_ve_of_promotedMean_gt`](../../CQL/Prominence/DeterministicOracle.lean#L116)
- [`CQL.Prominence.interiorTree_spec`](../../CQL/Prominence/Trees.lean#L99)
- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)

## Proposition 7

**Optimal deterministic prominence** · `Main.P7`

PDF 34 · TeX 1364–1386

The deterministic profit comparison gives the frequency-selected rule, uniqueness off equality and the maximum value for arbitrary positive margins.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

### Main.P7.selection

Obligation · PDF 34 · TeX 1366–1379

High-only is selected iff q₃mℓ≥(1−q₃)mₘ, including equality. Otherwise high-and-medium is selected.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)

### Main.P7.uniqueness

Obligation · PDF 34 · TeX 1379–1380

The strict optimum is the named deterministic rule on either side of the threshold. Both are primary maximizers at equality.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)

### Main.P7.value

Obligation · PDF 34 · TeX 1380–1385

The maximum is \[mₕ+max{q₃(mₘ+mℓ),mₘ}\]/3 over all eight deterministic policies.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)

## Main.random_examples

Example · PDF 35–36 · TeX 1398–1452

The low-state sales plateau includes q₂. Above q₂ the strict comparative statics hold on (q₂,t₂\*), and the three-state direct regime holds on (0,t₃\*). The left limits yield the displayed suprema. All approaching sequences have the stated welfare and competitor-share limits.

- [`CQL.Prominence.TwoSetup.initial_substitution`](../../CQL/Prominence/RandomPaths.lean#L22)
- [`CQL.Prominence.TwoSetup.promoted_mean`](../../CQL/Prominence/RandomPaths.lean#L17)
- [`CQL.Prominence.TwoSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L60)
- [`CQL.Prominence.TwoSetup.comparative_statics`](../../CQL/Prominence/RandomPaths.lean#L80)
- [`CQL.Prominence.ThreeSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L110)
- [`CQL.Prominence.TwoSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L46)
- [`CQL.Prominence.ThreeSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L105)
- [`CQL.Prominence.TwoSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L94)
- [`CQL.Prominence.ThreeSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L127)
- [`CQL.Prominence.TwoSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L78)
- [`CQL.Prominence.ThreeSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L140)
- [`CQL.Prominence.TwoSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L83)
- [`CQL.Prominence.ThreeSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L145)
- [`CQL.Prominence.TwoSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L40)
- [`CQL.Prominence.ThreeSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L103)
- [`CQL.Prominence.promotedOnly.rates`](../../CQL/Prominence/RandomRegimes.lean#L19)
- [`CQL.Prominence.promotedOnly.shares`](../../CQL/Prominence/RandomRegimes.lean#L28)
- [`CQL.Prominence.capWelfare_zero`](../../CQL/Prominence/CapOutcomes.lean#L73)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)

## Main.random_general

Support · PDF 36 · TeX 1454–1487

Finite and limiting calibration imply the single outside-surplus bound with division restricted to positive sales. Sorted binding allocations, one-coordinate recovery and the half tie give the claimed approach. Strict margins exclude attainment in the limiting problem. The finite-sensitivity maximum can be achieved with at most one randomized coordinate.

- [`CQL.Prominence.finite_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L15)
- [`CQL.Prominence.limit_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L22)
- [`CQL.Prominence.positive_purchase_valuation`](../../CQL/Prominence/RandomGeneral.lean#L29)
- [`CQL.Prominence.random_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L21)
- [`CQL.Prominence.random_supremum`](../../CQL/Prominence/RandomGeneral.lean#L38)
- [`CQL.Prominence.greedySales_exists`](../../CQL/Prominence/RandomKnapsack.lean#L87)
- [`CQL.Prominence.GreedySales.sorted`](../../CQL/Prominence/RandomKnapsack.lean#L130)
- [`CQL.Prominence.GreedySales.optimal`](../../CQL/Prominence/RandomKnapsack.lean#L139)
- [`CQL.Prominence.GreedySales.sparse`](../../CQL/Prominence/RandomKnapsack.lean#L127)
- [`CQL.Prominence.GreedySales.recovery`](../../CQL/Prominence/RandomImplementation.lean#L99)
- [`CQL.Prominence.RecoveryIndex.adjust`](../../CQL/Prominence/RandomImplementation.lean#L107)
- [`CQL.Prominence.RecoveryIndex.promoted_mean`](../../CQL/Prominence/RandomGeneral.lean#L47)
- [`CQL.Prominence.RecoveryIndex.implementation`](../../CQL/Prominence/RandomImplementation.lean#L127)
- [`CQL.Prominence.RecoveryIndex.limits`](../../CQL/Prominence/RandomImplementation.lean#L143)
- [`CQL.Prominence.tie_promoted_sales`](../../CQL/Prominence/RandomRegimes.lean#L32)
- [`CQL.Prominence.binding_policy`](../../CQL/Prominence/RandomImplementation.lean#L73)
- [`CQL.Prominence.random_implementing_sequence`](../../CQL/Prominence/RandomImplementation.lean#L162)
- [`CQL.Prominence.random_nonattainment`](../../CQL/Prominence/RandomRegimes.lean#L92)
- [`CQL.Prominence.random_finite_optimum`](../../CQL/Prominence/RandomSales.lean#L107)

## Main.hetero

Support · PDF 36–37 · TeX 1522

One rule family works for every fixed positive coarse share. It attains the fine value at each stage. Low products give zero fine sales, but promotion displaces the competitor and causes the strict fine welfare loss in both examples. More fine consumers reduce the high-only profit advantage in three states.

- [`CQL.Prominence.mixed_supremum`](../../CQL/Prominence/RandomPopulation.lean#L87)
- [`CQL.Prominence.mixed_common_sequence`](../../CQL/Prominence/RandomPopulation.lean#L68)
- [`CQL.Prominence.RecoveryIndex.fine_exact`](../../CQL/Prominence/RandomGeneral.lean#L64)
- [`CQL.Prominence.fineProfit_of_full`](../../CQL/Prominence/RandomFine.lean#L100)
- [`CQL.Prominence.fineSales_independent_below`](../../CQL/Prominence/RandomFine.lean#L47)
- [`CQL.Prominence.fineSales_below`](../../CQL/Prominence/RandomFine.lean#L42)
- [`CQL.Prominence.fine_low_rate`](../../CQL/Prominence/RandomMixedExamples.lean#L26)
- [`CQL.Prominence.TwoSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L32)
- [`CQL.Prominence.ThreeSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L95)
- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.fine_decline`](../../CQL/Prominence/RandomShares.lean#L64)
- [`CQL.Prominence.ThreeSetup.composition`](../../CQL/Prominence/RandomSelection.lean#L31)
- [`CQL.Prominence.ThreeSetup.mixed_selected`](../../CQL/Prominence/RandomSelection.lean#L84)
- [`CQL.Prominence.Uncapped.composition_switch`](../../CQL/Prominence/RandomTies.lean#L69)
- [`CQL.Prominence.TwoSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L18)
- [`CQL.Prominence.ThreeSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L79)

## Main.caps

Support · PDF 37 · TeX 1524

The all-coarse capped value, sparse approximation and test for universal welfare preservation hold. Each fixed mix admits same-frequency weak profit improvement with at most two randomized states, and a positive finest share can require two. The three-state market has a unique deterministic optimum of frequency 1/3 and a profitable same-frequency shift to the inferior higher-margin product that lowers welfare. Along every approaching sequence at each positive cap the loss tends to min(ρ,167/400)/10, vanishing as ρ decreases to zero.

- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.CapExample.population_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L67)
- [`CQL.Prominence.CapExample.population_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L85)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.main_caps_general`](../../CQL/Prominence/MainCaps.lean#L15)
- [`CQL.Prominence.CapExample.main_caps_every_positive`](../../CQL/Prominence/MainCaps.lean#L28)
- [`CQL.Prominence.CapExample.main_caps_vanishing_loss`](../../CQL/Prominence/MainCaps.lean#L37)
- [`CQL.Prominence.CapExample.main_caps_deterministic_frequency`](../../CQL/Prominence/MainCaps.lean#L43)
- [`CQL.Prominence.CapExample.main_caps_reallocation`](../../CQL/Prominence/MainCaps.lean#L58)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)
- [`CQL.Prominence.deterministicRule_limits`](../../CQL/Prominence/DeterministicRules.lean#L64)
- [`CQL.Prominence.exists_capped_sparse_sequence`](../../CQL/Prominence/CapSparse.lean#L41)
- [`CQL.Prominence.mixed_two_states_sharp`](../../CQL/Prominence/CapSparse.lean#L56)
- [`CQL.Prominence.capped_fixed_mix_replacement`](../../CQL/Prominence/CapSparse.lean#L22)
- [`CQL.Prominence.FineLimits.population_limit`](../../CQL/Prominence/FineLimits.lean#L55)
- [`CQL.Prominence.cap_all_neutral_iff`](../../CQL/Prominence/CapWelfareSharp.lean#L41)
- [`CQL.Prominence.cap_welfare_sharp_sequence`](../../CQL/Prominence/CapWelfareSharp.lean#L14)

## Main.cost_setup

Context · PDF 37 · TeX 1526–1531

For the uncapped all-coarse market, each promotion costs c independently of purchase. The fixed-rule net payoff is gross limiting profit minus c times frequency.

- [`CQL.Prominence.netProfit`](../../CQL/Prominence/CostValue.lean#L17)
- [`CQL.Prominence.frequency`](../../CQL/Prominence/Market.lean#L40)
- [`CQL.Prominence.profit`](../../CQL/Prominence/Market.lean#L80)
- [`CQL.Prominence.limitSales`](../../CQL/Prominence/FixedRuleLimits.lean#L35)
- [`CQL.Prominence.costValue_isGreatest`](../../CQL/Prominence/CostValue.lean#L71)

## Main.cost_two

Example · PDF 37–38 · TeX 1533–1563

At costs in \[4/9,8/9\] high-only wins uniquely. The same-sales comparison and the left limit at 3/5 use c=2/3 and distinguish the costless supremum from net profit.

- [`CQL.Prominence.CostExample.optimal_iff`](../../CQL/Prominence/CostExampleOptimum.lean#L148)
- [`CQL.Prominence.CostExample.unique_optimizer`](../../CQL/Prominence/CostExampleOptimum.lean#L71)
- [`CQL.Prominence.CostExample.high_sales`](../../CQL/Prominence/CostExample.lean#L85)
- [`CQL.Prominence.CostExample.high_rates`](../../CQL/Prominence/CostExample.lean#L82)
- [`CQL.Prominence.CostExample.high_net`](../../CQL/Prominence/CostExample.lean#L92)
- [`CQL.Prominence.CostExample.high_welfare`](../../CQL/Prominence/CostExample.lean#L95)
- [`CQL.Prominence.CostExample.same_sales_rule`](../../CQL/Prominence/CostExample.lean#L102)
- [`CQL.Prominence.CostExample.costless_approach`](../../CQL/Prominence/CostExampleLimits.lean#L42)
- [`CQL.Prominence.CostExample.high_frequency`](../../CQL/Prominence/CostExample.lean#L90)
- [`CQL.Prominence.CostExample.zero_welfare`](../../CQL/Prominence/CostExample.lean#L99)
- [`CQL.Prominence.CostExample.costless_value`](../../CQL/Prominence/CostExampleLimits.lean#L16)

## Main.cost_three

Example · PDF 38 · TeX 1565–1583

Equal positive margins select high-and-medium among costless deterministic rules. At c=m high-only uniquely wins on the full cube, covers its own cost, sells in both other states and yields 2mq₃/3&gt;0 with welfare μ\_C.

- [`CQL.Prominence.ThreeCost.equal_margin_comparison`](../../CQL/Prominence/ThreeCostOptimum.lean#L121)
- [`CQL.Prominence.ThreeCost.unique_high`](../../CQL/Prominence/ThreeCostOptimum.lean#L85)
- [`CQL.Prominence.ThreeCost.high_outcomes`](../../CQL/Prominence/ThreeCostOptimum.lean#L73)
- [`CQL.Prominence.ThreeCost.rate_range`](../../CQL/Prominence/ThreeCostCurve.lean#L18)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

## Main.cost_sales

Support · PDF 38 · TeX 1577–1599

At μ\_C competitive purchases reduce the required frequency to the minimum-sale formula. On the nonzero face with rates q&gt;0 and 1 the least-frequency rule is deterministic.

- [`CQL.Prominence.closure_range_limitSales`](../../CQL/Prominence/SalesClosure.lean#L80)
- [`CQL.Prominence.least_frequency_eq_infimum`](../../CQL/Prominence/SalesClosure.lean#L120)
- [`CQL.Prominence.no_prominence_implementation`](../../CQL/Prominence/SalesImplementation.lean#L14)
- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)
- [`CQL.Prominence.outside_boundary_implementation`](../../CQL/Prominence/SalesClosure.lean#L21)
- [`CQL.Prominence.faceFrequency_le_policy`](../../CQL/Prominence/SalesDomain.lean#L105)
- [`CQL.Prominence.mixed_sales_competitor_surplus`](../../CQL/Prominence/CostAttainment.lean#L16)
- [`CQL.Prominence.optimal_allocation_implementation`](../../CQL/Prominence/CostValue.lean#L94)
- [`CQL.Prominence.limitRates_of_promotedMean_le`](../../CQL/Prominence/DeterministicRules.lean#L121)
- [`CQL.Prominence.limitRates_of_promotedMean_gt`](../../CQL/Prominence/DeterministicRules.lean#L115)
- [`CQL.Prominence.ThreeCost.high_outcomes`](../../CQL/Prominence/ThreeCostOptimum.lean#L73)

## Main.cost_opt

Support · PDF 39 · TeX 1601–1615

The closed sales maximum gives the net supremum. Positive attainment requires and suffices for a maximizing allocation with positive outside surplus. Sparse optima or sequences exist and valuation μ\_C gives welfare μ\_C.

- [`CQL.Prominence.costValue_isGreatest`](../../CQL/Prominence/CostValue.lean#L71)
- [`CQL.Prominence.positive_costValue_attained_iff`](../../CQL/Prominence/CostAttainment.lean#L79)
- [`CQL.Prominence.optimal_allocation_implementation`](../../CQL/Prominence/CostValue.lean#L94)
- [`CQL.Prominence.zero_rule_optimal_at_zero_value`](../../CQL/Prominence/CostValue.lean#L88)
- [`CQL.Prominence.sparse_cost_optimum`](../../CQL/Prominence/CostSparse.lean#L39)
- [`CQL.Prominence.exists_sparse_cost_sequence`](../../CQL/Prominence/CostSparse.lean#L62)
- [`CQL.Prominence.sale_sum_pos`](../../CQL/Prominence/SalesDomain.lean#L67)
- [`CQL.Prominence.mixed_sales_competitor_surplus`](../../CQL/Prominence/CostAttainment.lean#L16)
- [`CQL.Prominence.outside_boundary_implementation`](../../CQL/Prominence/SalesClosure.lean#L21)
- [`CQL.Prominence.surplus_rule`](../../CQL/Prominence/SalesDomain.lean#L45)

## Main.gauss

Support · PDF 39–40 · TeX 1742–1770

For every supported finite menu and choice prefix and arbitrary real observations, the independent Gaussian priors and fresh class-conditioned likelihood give a normalized product posterior, exact moments, harmonic updates and strict variance decrease exactly on visits. Covers the Gaussian part of X15 only.

- [`CQL.NormalLearning.pointwise`](../../CQL/NormalLearning/Joint.lean#L58)
- [`CQL.NormalLearning.prior_product`](../../CQL/NormalLearning/Posterior.lean#L47)
- [`CQL.NormalLearning.bayes_from_prior`](../../CQL/NormalLearning/Bayes.lean#L31)
- [`CQL.NormalLearning.adaptive_bayes`](../../CQL/NormalLearning/Adaptive.lean#L76)
- [`CQL.NormalLearning.posterior_prefix`](../../CQL/NormalLearning/Adaptive.lean#L26)
- [`CQL.NormalLearning.measurable_posterior`](../../CQL/NormalLearning/Bayes.lean#L79)
- [`CQL.NormalLearning.posterior_product`](../../CQL/NormalLearning/Posterior.lean#L37)
- [`CQL.NormalLearning.posterior_probability`](../../CQL/NormalLearning/Posterior.lean#L41)
- [`CQL.NormalLearning.posterior_independent`](../../CQL/NormalLearning/Adaptive.lean#L40)
- [`CQL.NormalLearning.observed_support`](../../CQL/NormalLearning/Adaptive.lean#L101)
- [`CQL.NormalLearning.unvisited`](../../CQL/NormalLearning/Adaptive.lean#L48)
- [`CQL.NormalLearning.belief_eq`](../../CQL/NormalLearning/Posterior.lean#L62)
- [`CQL.NormalLearning.estimate_formula`](../../CQL/NormalLearning/Moments.lean#L30)
- [`CQL.NormalLearning.uncertainty_formula`](../../CQL/NormalLearning/Moments.lean#L44)
- [`CQL.NormalLearning.initial_estimate`](../../CQL/NormalLearning/Moments.lean#L36)
- [`CQL.NormalLearning.update`](../../CQL/NormalLearning/Moments.lean#L39)
- [`CQL.NormalLearning.estimate_eq`](../../CQL/NormalLearning/Moments.lean#L25)
- [`CQL.NormalLearning.observed_estimate`](../../CQL/NormalLearning/Adaptive.lean#L110)
- [`CQL.NormalLearning.uncertainty_next`](../../CQL/NormalLearning/Moments.lean#L48)

## Main.posterior_limit

Support · PDF 40 · TeX 1770–1772

For each fixed finite sensitivity, all retained variances vanish together almost surely under the objective law, with concentration about current means. Throughout the common Theorem 7 neighborhood and inclusive tail, the same event gives the entire nonconstant periodic joint limit set and nonconvergence of means and choice probabilities.

- [`CQL.NormalLearning.learning_certainty`](../../CQL/NormalLearning/Variance.lean#L54)
- [`CQL.NormalLearning.active_variance`](../../CQL/NormalLearning/Variance.lean#L64)
- [`CQL.NormalLearning.all_variances`](../../CQL/NormalLearning/Variance.lean#L70)
- [`CQL.NormalLearning.posterior_path`](../../CQL/NormalLearning/Application.lean#L37)
- [`CQL.NormalLearning.persistent_beliefs`](../../CQL/NormalLearning/Application.lean#L84)
- [`CQL.NormalLearning.CyclingBeliefs.joint`](../../CQL/NormalLearning/Application.lean#L65)

## Main.nef

Support · PDF 40 · TeX 1772

For full regular scalar natural families and independent Diaconis–Ylvisaker priors with positive real counts and interior mean parameters, every compatible history with proper posteriors gives the integrable mean statistic and its class visit average. The update uses T(r), recovering raw CQL for the identity. Includes Bernoulli–Beta, fixed positive trial count Binomial–Beta and Poisson–Gamma.

- [`CQL.ExponentialLearning.Family.law_density`](../../CQL/ExponentialLearning/Family.lean#L58)
- [`CQL.ExponentialLearning.Family.sampling`](../../CQL/ExponentialLearning/Family.lean#L64)
- [`CQL.ExponentialLearning.Family.dy_density`](../../CQL/ExponentialLearning/Application.lean#L26)
- [`CQL.ExponentialLearning.Family.dy_probability`](../../CQL/ExponentialLearning/Family.lean#L121)
- [`CQL.ExponentialLearning.Family.dy_mean`](../../CQL/ExponentialLearning/Integral.lean#L104)
- [`CQL.ExponentialLearning.Family.posterior_density`](../../CQL/ExponentialLearning/Posterior.lean#L42)
- [`CQL.ExponentialLearning.Family.conjugacy`](../../CQL/ExponentialLearning/Posterior.lean#L72)
- [`CQL.ExponentialLearning.Family.proper_iff`](../../CQL/ExponentialLearning/Posterior.lean#L81)
- [`CQL.ExponentialLearning.Family.posterior_mean`](../../CQL/ExponentialLearning/Posterior.lean#L95)
- [`CQL.ExponentialLearning.joint_density`](../../CQL/ExponentialLearning/Application.lean#L42)
- [`CQL.ExponentialLearning.joint_posterior`](../../CQL/ExponentialLearning/History.lean#L91)
- [`CQL.ExponentialLearning.properPath_iff`](../../CQL/ExponentialLearning/Application.lean#L55)
- [`CQL.ExponentialLearning.path_mean`](../../CQL/ExponentialLearning/History.lean#L118)
- [`CQL.ExponentialLearning.correspondence`](../../CQL/ExponentialLearning/Application.lean#L82)
- [`CQL.ExponentialLearning.identity_statistic`](../../CQL/ExponentialLearning/History.lean#L148)
- [`CQL.ExponentialLearning.Counts.evidence_eq`](../../CQL/ExponentialLearning/Counts.lean#L105)
- [`CQL.ExponentialLearning.trials_law`](../../CQL/ExponentialLearning/Binomial.lean#L56)
- [`CQL.ExponentialLearning.trials_mean`](../../CQL/ExponentialLearning/Binomial.lean#L60)
- [`CQL.ExponentialLearning.trials_prior`](../../CQL/ExponentialLearning/Binomial.lean#L85)
- [`CQL.ExponentialLearning.bernoulli_law`](../../CQL/ExponentialLearning/Binomial.lean#L136)
- [`CQL.ExponentialLearning.bernoulli_beta`](../../CQL/ExponentialLearning/Binomial.lean#L152)
- [`CQL.ExponentialLearning.binomial_beta`](../../CQL/ExponentialLearning/Binomial.lean#L106)
- [`CQL.ExponentialLearning.poisson_law`](../../CQL/ExponentialLearning/Poisson.lean#L36)
- [`CQL.ExponentialLearning.poisson_mean`](../../CQL/ExponentialLearning/Poisson.lean#L39)
- [`CQL.ExponentialLearning.poisson_prior`](../../CQL/ExponentialLearning/Poisson.lean#L53)
- [`CQL.ExponentialLearning.poisson_gamma`](../../CQL/ExponentialLearning/Poisson.lean#L71)

## Main.entropy

Support · PDF 40–41 · TeX 1774–1801

For every nonempty finite class menu, real current valuation vector and finite positive sensitivity, logit uniquely maximizes subjective expected payoff less relative entropy from uniform choice divided by sensitivity over the closed simplex with zero extension. The proof gives the exact gap, the fixed-row cost comparison, the right limit at zero for fixed scores and the rule on all supported menus.

- [`CQL.LogitEntropy.gibbs`](../../CQL/LogitEntropy/Simplex.lean#L72)
- [`CQL.LogitEntropy.logit_row`](../../CQL/LogitEntropy/Simplex.lean#L29)
- [`CQL.LogitEntropy.cost_nonneg`](../../CQL/LogitEntropy/Objective.lean#L33)
- [`CQL.LogitEntropy.attained`](../../CQL/LogitEntropy/Optimizer.lean#L26)
- [`CQL.LogitEntropy.loss`](../../CQL/LogitEntropy/Optimizer.lean#L31)
- [`CQL.LogitEntropy.optimal_iff`](../../CQL/LogitEntropy/Optimizer.lean#L36)
- [`CQL.LogitEntropy.unique_optimizer`](../../CQL/LogitEntropy/Optimizer.lean#L48)
- [`CQL.LogitEntropy.cost_comparison`](../../CQL/LogitEntropy/Optimizer.lean#L56)
- [`CQL.LogitEntropy.uniform_limit`](../../CQL/LogitEntropy/Application.lean#L30)
- [`CQL.LogitEntropy.choice_rule`](../../CQL/LogitEntropy/Application.lean#L45)

## Main.menu_scores

Support · PDF 41 · TeX 1807–1823

Each supported cell learns its physical conditional mean almost surely at each fixed finite sensitivity. Expected and realized calendar welfare have the same limit, tending to menu welfare as sensitivity increases. Direct ranking evaluation attains the coarse oracle with ties allowed. Includes the state, feedback, pooling, full support and factorial comparisons.

- [`CQL.MenuScores.cell_realization`](../../CQL/MenuScores/Observed.lean#L66)
- [`CQL.MenuScores.cell_event`](../../CQL/MenuScores/Disintegration.lean#L71)
- [`CQL.MenuScores.cellPeriod_eq`](../../CQL/MenuScores/Disintegration.lean#L56)
- [`CQL.MenuScores.separate_moments`](../../CQL/MenuScores/Mixtures.lean#L69)
- [`CQL.MenuScores.mean_cellPeriod`](../../CQL/MenuScores/Expectations.lean#L46)
- [`CQL.MenuScores.cell_learning`](../../CQL/MenuScores/Observed.lean#L105)
- [`CQL.MenuScores.efficient`](../../CQL/MenuScores/Efficiency.lean#L38)
- [`CQL.MenuScores.observation_updates`](../../CQL/MenuScores/Observed.lean#L85)
- [`CQL.MenuScores.memory_succ`](../../CQL/MenuScores/State.lean#L31)
- [`CQL.MenuScores.feedback_bound`](../../CQL/MenuScores/State.lean#L71)
- [`CQL.MenuScores.pooled`](../../CQL/MenuScores/State.lean#L78)
- [`CQL.MenuScores.pooled_weights`](../../CQL/MenuScores/State.lean#L85)
- [`CQL.MenuScores.sizes`](../../CQL/MenuScores/Application.lean#L24)
- [`CQL.MenuScores.full_iff`](../../CQL/MenuScores/Application.lean#L49)
- [`CQL.MenuScores.maximum_storage`](../../CQL/MenuScores/Application.lean#L34)
- [`CQL.MenuScores.best_available`](../../CQL/MenuScores/Direct.lean#L25)
- [`CQL.MenuScores.plan_law`](../../CQL/MenuScores/Direct.lean#L37)
- [`CQL.MenuScores.plan_realization`](../../CQL/MenuScores/Direct.lean#L76)
- [`CQL.MenuScores.plan_learning`](../../CQL/MenuScores/Direct.lean#L93)
- [`CQL.MenuScores.mean_rankingPeriod`](../../CQL/MenuScores/Expectations.lean#L53)
- [`CQL.MenuScores.welfare_limits`](../../CQL/MenuScores/Application.lean#L73)
- [`CQL.MenuScores.direct_oracle`](../../CQL/MenuScores/Application.lean#L114)

## Main.infinite

Support · PDF 41–42 · TeX 1825–1832

For arbitrary measurable states and alternatives with a fixed supported implementation kernel, the measurable finite class image of the effective menu induces the supported finite tree. Its incidence laws preserve the mean fields and the entire observed harmonic history under the maintained sampling and second moments. Consideration may vary under the same exogeneity conditions. Further results retain their individual hypotheses.

- [`CQL.InfiniteMenus.Data.available`](../../CQL/InfiniteMenus/Application.lean#L26)
- [`CQL.InfiniteMenus.Data.supported_mix`](../../CQL/InfiniteMenus/Application.lean#L34)
- [`CQL.InfiniteMenus.Data.total`](../../CQL/InfiniteMenus/Mixture.lean#L62)
- [`CQL.InfiniteMenus.Data.mix_apply`](../../CQL/InfiniteMenus/Mixture.lean#L103)
- [`CQL.InfiniteMenus.Data.bayes`](../../CQL/InfiniteMenus/Application.lean#L47)
- [`CQL.InfiniteMenus.Data.active`](../../CQL/InfiniteMenus/Fields.lean#L26)
- [`CQL.InfiniteMenus.Data.finite_mix`](../../CQL/InfiniteMenus/Fields.lean#L33)
- [`CQL.InfiniteMenus.Data.mass_reduction`](../../CQL/InfiniteMenus/Fields.lean#L44)
- [`CQL.InfiniteMenus.Data.mean_reduction`](../../CQL/InfiniteMenus/Fields.lean#L52)
- [`CQL.InfiniteMenus.Data.moments_of_primitive`](../../CQL/InfiniteMenus/Moments.lean#L63)
- [`CQL.InfiniteMenus.Data.Moments.mean`](../../CQL/InfiniteMenus/Moments.lean#L99)
- [`CQL.InfiniteMenus.Data.Moments.finite`](../../CQL/InfiniteMenus/Moments.lean#L113)
- [`CQL.InfiniteMenus.Data.rates`](../../CQL/InfiniteMenus/Fields.lean#L130)
- [`CQL.InfiniteMenus.Data.fields`](../../CQL/InfiniteMenus/Fields.lean#L139)
- [`CQL.InfiniteMenus.Data.physical_apply`](../../CQL/InfiniteMenus/Transition.lean#L73)
- [`CQL.InfiniteMenus.Data.incidence`](../../CQL/InfiniteMenus/Application.lean#L86)
- [`CQL.InfiniteMenus.Data.reduction`](../../CQL/InfiniteMenus/Transition.lean#L105)
- [`CQL.InfiniteMenus.Data.staged_step`](../../CQL/InfiniteMenus/Stages.lean#L76)
- [`CQL.InfiniteMenus.Data.staged_history`](../../CQL/InfiniteMenus/History.lean#L48)
- [`CQL.InfiniteMenus.Data.conditional_iff`](../../CQL/InfiniteMenus/History.lean#L104)
- [`CQL.InfiniteMenus.Data.Conditional.history`](../../CQL/InfiniteMenus/History.lean#L113)
- [`CQL.InfiniteMenus.Data.Conditional.transfer`](../../CQL/InfiniteMenus/History.lean#L121)
- [`CQL.InfiniteMenus.Data.realize`](../../CQL/InfiniteMenus/Application.lean#L96)
- [`CQL.InfiniteMenus.Data.path`](../../CQL/InfiniteMenus/Application.lean#L71)
- [`CQL.InfiniteMenus.Data.clock`](../../CQL/InfiniteMenus/Application.lean#L79)
- [`CQL.InfiniteMenus.Data.Conditional.feedback`](../../CQL/InfiniteMenus/Application.lean#L109)
- [`CQL.InfiniteMenus.Data.Conditional.approximation`](../../CQL/InfiniteMenus/Application.lean#L118)

## Main.aversion

Support · PDF 42 · TeX 1834–1849

For finite physical menus with a fixed supported implementation kernel and arbitrary menu-dependent means, common adjustments preserve within-menu differences and alter pooled assessments by the conditional fiber average. The represented-class singleton bonus or penalty induces exactly (11). Under Assumption 3.1 the high-shift SVE path mixes on a supported competitive menu of global minima in the limit. Each fixed sufficiently negative shift admits a distinct jointly locally exponentially stable SVE per inclusion-minimal hitting set on a common high-sensitivity tail.

- [`CQL.SingletonAversion.alternative_difference`](../../CQL/SingletonAversion/Physical.lean#L24)
- [`CQL.SingletonAversion.physical_mean`](../../CQL/SingletonAversion/Physical.lean#L30)
- [`CQL.SingletonAversion.class_difference`](../../CQL/SingletonAversion/Physical.lean#L36)
- [`CQL.SingletonAversion.stationary`](../../CQL/SingletonAversion/Physical.lean#L51)
- [`CQL.SingletonAversion.fiber_mean_original`](../../CQL/SingletonAversion/Physical.lean#L57)
- [`CQL.SingletonAversion.incidence_change`](../../CQL/SingletonAversion/Physical.lean#L67)
- [`CQL.SingletonAversion.payoff_change`](../../CQL/SingletonAversion/Physical.lean#L80)
- [`CQL.SingletonAversion.reduced_difference`](../../CQL/SingletonAversion/Physical.lean#L85)
- [`CQL.SingletonAversion.profile_reward`](../../CQL/SingletonAversion/Assessment.lean#L16)
- [`CQL.SingletonAversion.pooled_change`](../../CQL/SingletonAversion/Assessment.lean#L29)
- [`CQL.SingletonAversion.assessment_change`](../../CQL/SingletonAversion/Assessment.lean#L41)
- [`CQL.SingletonAversion.assessment_shift`](../../CQL/SingletonAversion/Assessment.lean#L53)
- [`CQL.SingletonAversion.assessment_signs`](../../CQL/SingletonAversion/Assessment.lean#L59)
- [`CQL.SingletonAversion.assessment_unchanged`](../../CQL/SingletonAversion/Assessment.lean#L69)
- [`CQL.SingletonAversion.physical_adjustment`](../../CQL/SingletonAversion/Singleton.lean#L22)
- [`CQL.SingletonAversion.singleton_fiber`](../../CQL/SingletonAversion/Singleton.lean#L37)
- [`CQL.SingletonAversion.singleton_tree`](../../CQL/SingletonAversion/Singleton.lean#L51)
- [`CQL.SingletonAversion.menu_law`](../../CQL/SingletonAversion/Singleton.lean#L67)
- [`CQL.SingletonAversion.competitive_payoff`](../../CQL/SingletonAversion/Singleton.lean#L70)
- [`CQL.SingletonAversion.singleton_payoff`](../../CQL/SingletonAversion/Singleton.lean#L79)
- [`CQL.SingletonAversion.singleton_difference`](../../CQL/SingletonAversion/Singleton.lean#L86)
- [`CQL.SingletonAversion.singleton_assessment`](../../CQL/SingletonAversion/Singleton.lean#L93)
- [`CQL.SingletonAversion.positive_shifts`](../../CQL/SingletonAversion/Application.lean#L45)
- [`CQL.SingletonAversion.negative_shift`](../../CQL/SingletonAversion/Application.lean#L52)
- [`CQL.SingletonAversion.predictions`](../../CQL/SingletonAversion/Application.lean#L76)
- [`CQL.SingletonAversion.physical_predictions`](../../CQL/SingletonAversion/Application.lean#L84)

## Main.bayes

Support · PDF 42–43 · TeX 1859

Gaussian and positive product-Dirichlet posteriors recover harmonic learning valuations at each observed prefix. In the finite argmax model with singleton support, VE correspond to strongly uniform Berk–Nash plan lotteries. Strict plans stabilize from concentrated priors. For each fixed positive bonus every VE has an independent finite purification with joint valuation and conditional share limits. Logit refinement is outside scope.

- [`CQL.BayesianConnections.gaussian`](../../CQL/BayesianConnections/History.lean#L28)
- [`CQL.BayesianConnections.finite_mean`](../../CQL/BayesianConnections/History.lean#L63)
- [`CQL.BayesianConnections.common_history`](../../CQL/BayesianConnections/History.lean#L75)
- [`CQL.BayesianConnections.adaptive`](../../CQL/BayesianConnections/Coupling.lean#L26)
- [`CQL.BayesianConnections.logit_factor`](../../CQL/BayesianConnections/Coupling.lean#L55)
- [`CQL.BayesianConnections.arbitrary_initial_values`](../../CQL/BayesianConnections/Coupling.lean#L72)
- [`CQL.BayesianConnections.observed_choice`](../../CQL/BayesianConnections/Decision.lean#L35)
- [`CQL.BayesianConnections.path_eq`](../../CQL/BayesianConnections/Decision.lean#L53)
- [`CQL.BayesianConnections.argmax_iff`](../../CQL/BayesianConnections/Decision.lean#L58)
- [`CQL.BayesianConnections.plan_at_prefix`](../../CQL/BayesianConnections/Decision.lean#L66)
- [`CQL.BayesianConnections.implementation`](../../CQL/BayesianConnections/Decision.lean#L77)
- [`CQL.BayesianConnections.observed_posterior`](../../CQL/BayesianConnections/Decision.lean#L86)
- [`CQL.BayesianConnections.identification`](../../CQL/BayesianConnections/Equilibrium.lean#L40)
- [`CQL.BayesianConnections.mixture`](../../CQL/BayesianConnections/Equilibrium.lean#L53)
- [`CQL.BayesianConnections.correspondence`](../../CQL/BayesianConnections/Equilibrium.lean#L66)
- [`CQL.BayesianConnections.converse`](../../CQL/BayesianConnections/Equilibrium.lean#L82)
- [`CQL.BayesianConnections.adherence`](../../CQL/BayesianConnections/Strict.lean#L27)
- [`CQL.BayesianConnections.strict_stability`](../../CQL/BayesianConnections/Strict.lean#L44)
- [`CQL.BayesianConnections.plan_observation`](../../CQL/BayesianConnections/Signal.lean#L30)
- [`CQL.BayesianConnections.contingent_observation`](../../CQL/BayesianConnections/Signal.lean#L41)
- [`CQL.BayesianConnections.signal_process`](../../CQL/BayesianConnections/Signal.lean#L78)
- [`CQL.BayesianConnections.purification`](../../CQL/BayesianConnections/Application.lean#L32)

## Standing.App

Context · PDF 49 · TeX 1917–1932

The reduction retains exactly positive-availability classes, positive supported masses and conditional incidence means. The harmonic recursion fixes sensitivity along each path. High-sensitivity comparisons vary the fixed parameter between environments. The separate online welfare bound admits pre-menu adapted sensitivities under its own hypotheses. Periodic limits refer to learning time.

- [`CQL.StandingModel.realization`](../../CQL/StandingModel/Standing.lean#L25)
- [`CQL.StandingModel.observations_only`](../../CQL/StandingModel/Standing.lean#L39)
- [`CQL.StandingModel.reduction`](../../CQL/StandingModel/Application.lean#L19)
- [`CQL.StandingModel.reduced`](../../CQL/StandingModel/Visits.lean#L19)
- [`CQL.StandingModel.finite_choice`](../../CQL/StandingModel/Choice.lean#L19)
- [`CQL.StandingModel.experiment`](../../CQL/StandingModel/Visits.lean#L28)
- [`CQL.StandingModel.retained`](../../CQL/StandingModel/Standing.lean#L49)
- [`CQL.StandingModel.learning_time`](../../CQL/StandingModel/Standing.lean#L66)
- [`CQL.StandingModel.welfare_exception`](../../CQL/StandingModel/Application.lean#L48)
