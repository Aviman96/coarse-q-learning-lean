# Appendix H

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

1 named statement · 18 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Proposition H.1](#proposition-h1)

## Setup.H

Context · PDF 144–145 · TeX 9076–9180

Finite reward laws allow different supports. Positive singleton menus give well-defined pooling and the VE and strictness tests. With positive product priors and arbitrary full-support subjective menu weights, maximizing plans implement posterior argmax choices and each recorded history gives the harmonic update. Two zero-mass rewards suffice for arbitrary initial values.

- [`CQL.Bayesian.Model.objective`](../../CQL/Bayesian/LogLikelihood.lean#L31)
- [`CQL.Bayesian.Model.subjectiveLaw`](../../CQL/Bayesian/LogLikelihood.lean#L35)
- [`CQL.Bayesian.Law.iid`](../../CQL/Bayesian/LawStream.lean#L60)
- [`CQL.Bayesian.Law.stream_map`](../../CQL/Bayesian/LawStream.lean#L63)
- [`CQL.Bayesian.Law.product_eval`](../../CQL/Bayesian/FiniteLaws.lean#L67)
- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.Model.selection_floor`](../../CQL/Bayesian/PooledModel.lean#L34)
- [`CQL.Bayesian.Model.pool`](../../CQL/Bayesian/PooledModel.lean#L63)
- [`CQL.Bayesian.Model.pool_mass`](../../CQL/Bayesian/PooledModel.lean#L70)
- [`CQL.Bayesian.Model.equilibrium`](../../CQL/Bayesian/PooledModel.lean#L113)
- [`CQL.Bayesian.Model.menu_strict`](../../CQL/Bayesian/Recommendations.lean#L24)
- [`CQL.Bayesian.ProductPrior.exists_prior`](../../CQL/Bayesian/DirichletProduct.lean#L56)
- [`CQL.Bayesian.ProductPrior.probability`](../../CQL/Bayesian/DirichletProduct.lean#L62)
- [`CQL.Bayesian.ProductPrior.interior`](../../CQL/Bayesian/DirichletProduct.lean#L69)
- [`CQL.Bayesian.initial_values`](../../CQL/Bayesian/Bracketing.lean#L83)
- [`CQL.Bayesian.Law.pad_preserves`](../../CQL/Bayesian/Bracketing.lean#L39)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.Model.posterior_optimal`](../../CQL/Bayesian/Priors.lean#L89)

## Extra.H.posterior

Support · PDF 144 · TeX 9096–9128

Every finite policy-consistent history has finite positive subjective evidence. Its normalized posterior is the product of Dirichlet laws with each shape increased by the corresponding count. The posterior payoff means equal the pre-date harmonic valuations, including after padding the reward alphabet for arbitrary initial values.

- [`CQL.Bayesian.ProductPrior.exists_prior`](../../CQL/Bayesian/DirichletProduct.lean#L56)
- [`CQL.Bayesian.ProductPrior.probability`](../../CQL/Bayesian/DirichletProduct.lean#L62)
- [`CQL.Bayesian.ProductPrior.interior`](../../CQL/Bayesian/DirichletProduct.lean#L69)
- [`CQL.Bayesian.ProductPrior.update`](../../CQL/Bayesian/DirichletProduct.lean#L76)
- [`CQL.Bayesian.ProductPrior.normalized`](../../CQL/Bayesian/Products.lean#L92)
- [`CQL.Bayesian.ProductPrior.posterior`](../../CQL/Bayesian/RewardUpdate.lean#L77)
- [`CQL.Bayesian.ProductPrior.expected`](../../CQL/Bayesian/RewardUpdate.lean#L67)
- [`CQL.Bayesian.Model.likelihood_split`](../../CQL/Bayesian/Priors.lean#L49)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.Model.posterior_optimal`](../../CQL/Bayesian/Priors.lean#L89)
- [`CQL.Bayesian.initial_values`](../../CQL/Bayesian/Bracketing.lean#L83)
- [`CQL.Bayesian.Law.pad_preserves`](../../CQL/Bayesian/Bracketing.lean#L39)
- [`CQL.learningValuation_eq_sampleAverage`](../../CQL/Core/HarmonicIdentities.lean#L91)

## Proposition H.1

**Argmax learning and Berk–Nash equilibrium** · `H.1`

PDF 145–146 · TeX 9182–9225 · Proof 9227–9391

All three items and nonempty concentration neighborhoods, including boundary pooled laws. Direct finite-model proofs establish the stated results independently of the external FLS theorems.

- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.Model.equilibrium`](../../CQL/Bayesian/PooledModel.lean#L113)
- [`CQL.Bayesian.Model.any_mixture`](../../CQL/Bayesian/BerkNash.lean#L120)
- [`CQL.Bayesian.Model.equilibrium_iff`](../../CQL/Bayesian/BerkNash.lean#L110)
- [`CQL.Bayesian.Model.strong_uniformity`](../../CQL/Bayesian/BerkNash.lean#L95)
- [`CQL.Bayesian.Model.eventual_plan`](../../CQL/Bayesian/Deviation.lean#L59)
- [`CQL.Bayesian.pure_marginals`](../../CQL/Bayesian/PlanMixture.lean#L50)
- [`CQL.Bayesian.Model.Typical.learn`](../../CQL/Bayesian/Traces.lean#L43)
- [`CQL.Bayesian.Model.menu_strict`](../../CQL/Bayesian/Recommendations.lean#L24)
- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)
- [`CQL.Bayesian.Model.myopic_policy`](../../CQL/Bayesian/Stability.lean#L50)
- [`CQL.Bayesian.Model.no_lookahead`](../../CQL/Bayesian/Stability.lean#L65)
- [`CQL.Bayesian.Model.measurable_policy`](../../CQL/Bayesian/Stability.lean#L70)
- [`CQL.Bayesian.Model.mixed_learning`](../../CQL/Bayesian/Argmax.lean#L51)
- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.value_unique`](../../CQL/Bayesian/PooledModel.lean#L117)
- [`CQL.Bayesian.Model.experiment_eval`](../../CQL/Bayesian/Experiment.lean#L39)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

### H.1.equivalence

Obligation · PDF 145 · TeX 9184–9189 · Proof 9227–9391

At the pooled valuation the menu support condition is equivalent to mixed Berk–Nash equilibrium for every feasible plan distribution with those marginals. The product distribution witnesses existence. The static result is independent of the prior.

- [`CQL.Bayesian.Model.equilibrium`](../../CQL/Bayesian/PooledModel.lean#L113)
- [`CQL.Bayesian.Model.equilibrium_iff`](../../CQL/Bayesian/BerkNash.lean#L110)
- [`CQL.Bayesian.Model.any_mixture`](../../CQL/Bayesian/BerkNash.lean#L120)
- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.Model.minimizer`](../../CQL/Bayesian/LogLikelihood.lean#L154)
- [`CQL.Bayesian.Model.belief_payoff`](../../CQL/Bayesian/BerkNash.lean#L85)

### H.1.item1

Printed part · PDF 145 · TeX 9187–9193 · Proof 9227–9391

For every plan law with the prescribed marginals, Berk–Nash equilibrium is equivalent to VE and implies strong uniformity. Positive-probability eventual pure adherence implies VE.

- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.Model.equilibrium`](../../CQL/Bayesian/PooledModel.lean#L113)
- [`CQL.Bayesian.Model.any_mixture`](../../CQL/Bayesian/BerkNash.lean#L120)
- [`CQL.Bayesian.Model.equilibrium_iff`](../../CQL/Bayesian/BerkNash.lean#L110)
- [`CQL.Bayesian.Model.strong_uniformity`](../../CQL/Bayesian/BerkNash.lean#L95)
- [`CQL.Bayesian.Model.eventual_plan`](../../CQL/Bayesian/Deviation.lean#L59)
- [`CQL.Bayesian.pure_marginals`](../../CQL/Bayesian/PlanMixture.lean#L50)
- [`CQL.Bayesian.Model.Typical.learn`](../../CQL/Bayesian/Traces.lean#L43)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)

### H.1.strong-uniformity

Obligation · PDF 145 · TeX 9190–9191 · Proof 9227–9391

Every positive-weight plan in such an equilibrium maximizes subjective expected utility at every KL minimizer. The common minimizing parameter can have zero coordinates.

- [`CQL.Bayesian.Model.strong_uniformity`](../../CQL/Bayesian/BerkNash.lean#L95)
- [`CQL.Bayesian.Model.belief_payoff`](../../CQL/Bayesian/BerkNash.lean#L85)
- [`CQL.Bayesian.Model.minimizer`](../../CQL/Bayesian/LogLikelihood.lean#L154)
- [`CQL.Bayesian.Model.optimal_iff`](../../CQL/Bayesian/BerkNash.lean#L51)

### H.1.limit-plan

Obligation · PDF 145 · TeX 9191–9193 · Proof 9227–9391

Positive probability of eventual realized agreement with an unperturbed pure plan implies VE for that plan, for every positive product-Dirichlet prior and fixed myopic tie rule.

- [`CQL.Bayesian.Model.eventual_plan`](../../CQL/Bayesian/Deviation.lean#L59)
- [`CQL.Bayesian.pure_marginals`](../../CQL/Bayesian/PlanMixture.lean#L50)
- [`CQL.Bayesian.Model.Typical.learn`](../../CQL/Bayesian/Traces.lean#L43)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)

### H.1.item2

Printed part · PDF 145 · TeX 9195–9203 · Proof 9227–9391

The open joint sup-norm concentration test gives adherence in every menu and convergence together for every myopic resolution, with positive priors in the neighborhood.

- [`CQL.Bayesian.Model.menu_strict`](../../CQL/Bayesian/Recommendations.lean#L24)
- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)
- [`CQL.Bayesian.Model.myopic_policy`](../../CQL/Bayesian/Stability.lean#L50)
- [`CQL.Bayesian.Model.no_lookahead`](../../CQL/Bayesian/Stability.lean#L65)
- [`CQL.Bayesian.Model.measurable_policy`](../../CQL/Bayesian/Stability.lean#L70)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

### H.1.strict-stability

Obligation · PDF 145 · TeX 9195–9203 · Proof 9227–9391

Every menu-wise strict VE plan admits one positive radius for all qualifying product-Dirichlet priors. With probability strictly above the required level the choices agree from the start, every menu is eventually strict and valuations converge.

- [`CQL.Bayesian.Model.menu_strict`](../../CQL/Bayesian/Recommendations.lean#L24)
- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)
- [`CQL.Bayesian.Model.myopic_policy`](../../CQL/Bayesian/Stability.lean#L50)
- [`CQL.Bayesian.Model.no_lookahead`](../../CQL/Bayesian/Stability.lean#L65)
- [`CQL.Bayesian.Model.measurable_policy`](../../CQL/Bayesian/Stability.lean#L70)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

### H.1.item3

Printed part · PDF 145 · TeX 9205–9220 · Proof 9227–9391

Every VE has a finite iid recommendation law chosen before the confidence level. With the fixed binary bonus, the base valuations and all conditional shares converge jointly for every qualifying prior with the stated probability.

- [`CQL.Bayesian.Model.mixed_learning`](../../CQL/Bayesian/Argmax.lean#L51)
- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.value_unique`](../../CQL/Bayesian/PooledModel.lean#L117)
- [`CQL.Bayesian.Model.experiment_eval`](../../CQL/Bayesian/Experiment.lean#L39)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)
- [`CQL.Bayesian.Model.myopic_policy`](../../CQL/Bayesian/Stability.lean#L50)
- [`CQL.Bayesian.Model.no_lookahead`](../../CQL/Bayesian/Stability.lean#L65)
- [`CQL.Bayesian.Model.measurable_policy`](../../CQL/Bayesian/Stability.lean#L70)
- [`CQL.Bayesian.Model.base_reward`](../../CQL/Bayesian/ContingentPlans.lean#L32)
- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

### H.1.signal

Obligation · PDF 145 · TeX 9205–9207 · Proof 9227–9391

For any VE and fixed positive bonus size, construct the finite iid recommendation on a product extension independent of the exogenous environment. Paying τ for following the recommendation and zero otherwise makes compliance uniquely optimal at the pooled model. The learning limits are separate.

- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.signal_marginals`](../../CQL/Bayesian/Recommendations.lean#L47)
- [`CQL.Bayesian.Model.bonus_values`](../../CQL/Bayesian/ContingentPlans.lean#L27)
- [`CQL.Bayesian.Model.recorded_minimizer`](../../CQL/Bayesian/SignalLaw.lean#L78)
- [`CQL.Bayesian.Model.contingent_gap`](../../CQL/Bayesian/ContingentPlans.lean#L107)
- [`CQL.Bayesian.Model.separable`](../../CQL/Bayesian/ContingentPlans.lean#L67)

### H.1.perturbed-limits

Obligation · PDF 145 · TeX 9207–9218 · Proof 9227–9391

For each fixed positive bonus and confidence level a single radius works for every qualifying prior. One event above the prescribed confidence gives convergence of base valuations and every realized menu-conditional choice share, including zero target shares.

- [`CQL.Bayesian.Model.mixed_learning`](../../CQL/Bayesian/Argmax.lean#L51)
- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.value_unique`](../../CQL/Bayesian/PooledModel.lean#L117)
- [`CQL.Bayesian.Model.experiment_eval`](../../CQL/Bayesian/Experiment.lean#L39)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.values_eq`](../../CQL/Bayesian/Plan.lean#L77)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

### H.1.base-rewards

Obligation · PDF 145 · TeX 9219–9220 · Proof 9227–9391

For each realized supported recommendation, the known bonus enters the choice score separately. Menu and signal factors cancel from the normalized likelihood. Valuations use the selected base reward alone, equivalently total utility less its known bonus.

- [`CQL.Bayesian.Model.proposedLaw`](../../CQL/Bayesian/SignalLaw.lean#L74)
- [`CQL.Bayesian.Model.separable`](../../CQL/Bayesian/ContingentPlans.lean#L67)
- [`CQL.Bayesian.Model.separate_bonus`](../../CQL/Bayesian/Priors.lean#L96)
- [`CQL.Bayesian.Model.base_reward`](../../CQL/Bayesian/ContingentPlans.lean#L32)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.Model.likelihood_split`](../../CQL/Bayesian/Priors.lean#L49)
- [`CQL.learningValuation_eq_sampleAverage`](../../CQL/Core/HarmonicIdentities.lean#L91)

### H.1.prior-existence

Obligation · PDF 145–146 · TeX 9222–9224 · Proof 9227–9391

Every open joint sup ball of positive radius δ about either pooled target admits a product prior with strictly positive Dirichlet shapes and mass strictly greater than 1−δ in the ball, including boundary centers. The radius may depend on the fixed bonus.

- [`CQL.Bayesian.Model.pool`](../../CQL/Bayesian/PooledModel.lean#L63)
- [`CQL.Bayesian.ProductPrior.probability`](../../CQL/Bayesian/DirichletProduct.lean#L62)
- [`CQL.Bayesian.ProductPrior.interior`](../../CQL/Bayesian/DirichletProduct.lean#L69)
- [`CQL.Bayesian.approximating_pos`](../../CQL/Bayesian/Prior.lean#L25)
- [`CQL.Bayesian.totalRisk_tendsto`](../../CQL/Bayesian/Prior.lean#L66)
- [`CQL.Bayesian.approximating_concentration`](../../CQL/Bayesian/Concentration.lean#L76)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

## Extra.H.kl

Argument step · PDF 146–147 · TeX 9227–9315

Selected-data updating, identification, dense positivity by arbitrarily small convex mixtures, the exact uniform product and induced-law bound, both extended KL identities, the unique minimizer, strong uniformity, limit-plan necessity and finite strict stability. No unrestricted mixing coefficient above one is asserted.

- [`CQL.Bayesian.Model.likelihood_split`](../../CQL/Bayesian/Priors.lean#L49)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.Thickness.identified_laws`](../../CQL/Bayesian/Thickness.lean#L40)
- [`CQL.Bayesian.Thickness.uniform_mixing`](../../CQL/Bayesian/Approximation.lean#L21)
- [`CQL.Bayesian.Thickness.near_ball`](../../CQL/Bayesian/LawBalls.lean#L23)
- [`CQL.Bayesian.Thickness.product_thickness`](../../CQL/Bayesian/ProductVolume.lean#L40)
- [`CQL.Bayesian.Thickness.lawMap_eq`](../../CQL/Bayesian/LawBalls.lean#L53)
- [`CQL.Bayesian.Thickness.lawMap_lipschitz`](../../CQL/Bayesian/LawBalls.lean#L64)
- [`CQL.Bayesian.Thickness.thick_laws`](../../CQL/Bayesian/InducedPrior.lean#L56)
- [`CQL.Bayesian.Thickness.subexponential`](../../CQL/Bayesian/Subexponential.lean#L20)
- [`CQL.Bayesian.Thickness.Induced.uniform`](../../CQL/Bayesian/InducedPrior.lean#L28)
- [`CQL.Bayesian.independent_marginals`](../../CQL/Bayesian/PlanMixture.lean#L33)
- [`CQL.Bayesian.Model.loss_formula`](../../CQL/Bayesian/LikelihoodSplit.lean#L79)
- [`CQL.Bayesian.Model.pooled_formula`](../../CQL/Bayesian/LikelihoodSplit.lean#L127)
- [`CQL.Bayesian.Model.minimizer`](../../CQL/Bayesian/LogLikelihood.lean#L154)
- [`CQL.Bayesian.Model.equilibrium_iff`](../../CQL/Bayesian/BerkNash.lean#L110)
- [`CQL.Bayesian.Model.strong_uniformity`](../../CQL/Bayesian/BerkNash.lean#L95)
- [`CQL.Bayesian.Model.eventual_plan`](../../CQL/Bayesian/Deviation.lean#L59)
- [`CQL.Bayesian.Model.strict_unique`](../../CQL/Bayesian/Recommendations.lean#L37)
- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)

## Extra.H.prior

Argument step · PDF 147 · TeX 9316–9342

Strict open-ball concentration transfers to law neighborhoods. All qualifying positive product priors and all myopic tie rules give the finite strict-plan conclusion. The iid laws and finite-prefix estimates yield class reward distributions and values on adherence. Independent recommendations affect choice utility separately.

- [`CQL.Bayesian.Thickness.law_neighborhood`](../../CQL/Bayesian/Thickness.lean#L59)
- [`CQL.Bayesian.Thickness.near_inherits`](../../CQL/Bayesian/UniformTransfer.lean#L24)
- [`CQL.Bayesian.Model.exact_posterior`](../../CQL/Bayesian/Priors.lean#L65)
- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)
- [`CQL.Bayesian.Model.typical`](../../CQL/Bayesian/LargeNumbers.lean#L47)
- [`CQL.Bayesian.Model.experiment_arm`](../../CQL/Bayesian/Experiment.lean#L62)
- [`CQL.Bayesian.Law.tracks`](../../CQL/Bayesian/Sampling.lean#L32)
- [`CQL.Bayesian.limit_sum_change`](../../CQL/Bayesian/Traces.lean#L18)
- [`CQL.Bayesian.Model.Typical.learn`](../../CQL/Bayesian/Traces.lean#L43)
- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.approximating_concentration`](../../CQL/Bayesian/Concentration.lean#L76)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

## Extra.H.signal

Argument step · PDF 147 · TeX 9343–9391

Live iid recommendations, contingent laws and separability, selected base rewards, pooled KL optimum, positive utility gap, dense positivity and quantitative thickness. At fixed positive bonus the direct finite proof gives adherence, values and menu shares jointly. Positive priors concentrate at all targets, including boundary points.

- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
- [`CQL.Bayesian.Model.experiment_eval`](../../CQL/Bayesian/Experiment.lean#L39)
- [`CQL.Bayesian.Model.recorded_minimizer`](../../CQL/Bayesian/SignalLaw.lean#L78)
- [`CQL.Bayesian.Model.separable`](../../CQL/Bayesian/ContingentPlans.lean#L67)
- [`CQL.Bayesian.Model.separate_bonus`](../../CQL/Bayesian/Priors.lean#L96)
- [`CQL.Bayesian.Model.base_reward`](../../CQL/Bayesian/ContingentPlans.lean#L32)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.Model.contingent_gap`](../../CQL/Bayesian/ContingentPlans.lean#L107)
- [`CQL.Bayesian.Thickness.identified_signals`](../../CQL/Bayesian/Thickness.lean#L46)
- [`CQL.Bayesian.Thickness.signalMap_eq`](../../CQL/Bayesian/LawBalls.lean#L56)
- [`CQL.Bayesian.Thickness.signalMap_lipschitz`](../../CQL/Bayesian/LawBalls.lean#L75)
- [`CQL.Bayesian.Thickness.thick_signals`](../../CQL/Bayesian/InducedPrior.lean#L62)
- [`CQL.Bayesian.Thickness.Induced.uniform`](../../CQL/Bayesian/InducedPrior.lean#L28)
- [`CQL.Bayesian.Thickness.signal_neighborhood`](../../CQL/Bayesian/Thickness.lean#L62)
- [`CQL.Bayesian.Model.mixed_learning`](../../CQL/Bayesian/Argmax.lean#L51)
- [`CQL.Bayesian.Model.strictPlan.eventual_strict`](../../CQL/Bayesian/LongRun.lean#L41)
- [`CQL.Bayesian.Model.Typical.conditional`](../../CQL/Bayesian/LargeNumbers.lean#L73)
- [`CQL.Bayesian.Model.Typical.learn`](../../CQL/Bayesian/Traces.lean#L43)
- [`CQL.Bayesian.Model.selected`](../../CQL/Bayesian/PooledModel.lean#L46)
- [`CQL.Bayesian.approximating_concentration`](../../CQL/Bayesian/Concentration.lean#L76)
- [`CQL.Bayesian.concentrated_exists`](../../CQL/Bayesian/Concentration.lean#L90)

## Extra.H.scope

Support · PDF 148 · TeX 9393–9406

The claims concern finite outcomes, joint prior concentration, one-sided strict stability and target-specific perturbations at fixed positive bonus. No converse, zero-bonus mixed stability or logit conclusion is inferred.

- [`CQL.Bayesian.Model.pure_learning`](../../CQL/Bayesian/Argmax.lean#L23)
- [`CQL.Bayesian.Model.mixed_learning`](../../CQL/Bayesian/Argmax.lean#L51)
- [`CQL.Bayesian.Model.Myopic.posterior`](../../CQL/Bayesian/Bonuses.lean#L33)
- [`CQL.Bayesian.prior_control`](../../CQL/Bayesian/Beliefs.lean#L82)
- [`CQL.Bayesian.Model.signal`](../../CQL/Bayesian/Recommendations.lean#L52)
