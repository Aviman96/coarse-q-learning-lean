# Appendix G

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

17 named statements · 122 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Proposition G.1](#proposition-g1) · [Lemma G.2](#lemma-g2) · [Lemma G.3](#lemma-g3) · [Proposition G.4](#proposition-g4) · [Proposition G.5](#proposition-g5) · [Corollary G.6](#corollary-g6) · [Proposition G.7](#proposition-g7) · [Corollary G.8](#corollary-g8) · [Proposition G.9](#proposition-g9) · [Proposition G.10](#proposition-g10) · [Proposition G.11](#proposition-g11) · [Lemma G.12](#lemma-g12) · [Corollary G.13](#corollary-g13) · [Lemma G.14](#lemma-g14) · [Proposition G.15](#proposition-g15) · [Proposition G.16](#proposition-g16) · [Proposition G.17](#proposition-g17)

## Setup.G

Context · PDF 116–117 · TeX 6902–6935

The uniform-state stationary product market has the maintained mean and margin restrictions, active labels, fresh physical menu law, and ordered fixed-rule learning and sensitivity limits. Frequency breaks attained profit ties.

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

## Extra.G.menu

Support · PDF 117 · TeX 6940–6980

Actual physical masses and conditional means give the two moments, weighted and closed scalar targets, derivative, bounds and unique root with the correct endpoint active classes.

- [`CQL.Prominence.Physical.menuMass_rows`](../../CQL/Prominence/PhysicalMarket.lean#L67)
- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)
- [`CQL.Prominence.Physical.reduced_mass`](../../CQL/Prominence/PhysicalMarket.lean#L161)
- [`CQL.Prominence.Physical.reduced_payoff`](../../CQL/Prominence/PhysicalReduction.lean#L38)
- [`CQL.Prominence.promoted_conditional_state`](../../CQL/Prominence/StateMass.lean#L51)
- [`CQL.Prominence.competitive_conditional_state`](../../CQL/Prominence/StateMass.lean#L57)
- [`CQL.Prominence.promoted_moment`](../../CQL/Prominence/Market.lean#L141)
- [`CQL.Prominence.competitive_moment`](../../CQL/Prominence/Market.lean#L146)
- [`CQL.Prominence.ratio_mem`](../../CQL/Prominence/Scalar.lean#L50)
- [`CQL.Prominence.target_weighted`](../../CQL/Prominence/Scalar.lean#L101)
- [`CQL.Prominence.target_eq_moment`](../../CQL/Prominence/Scalar.lean#L120)
- [`CQL.Prominence.target_bounds`](../../CQL/Prominence/Scalar.lean#L126)
- [`CQL.Prominence.deriv_target_moment`](../../CQL/Prominence/Scalar.lean#L218)
- [`CQL.Prominence.target_endpoint`](../../CQL/Prominence/Scalar.lean#L114)
- [`CQL.Prominence.existsUnique_fixed`](../../CQL/Prominence/Scalar.lean#L193)

## Proposition G.1

**Learning under a fixed prominence rule** · `G.1`

PDF 117 · TeX 6982–6990 · Proof 6991–7030

Every fixed stationary rule and finite β≥0 admits a unique active-class SVE with global asymptotic and local exponential joint stability and almost-sure harmonic convergence.

- [`CQL.Prominence.Physical.sve_iff`](../../CQL/Prominence/PhysicalLearning.lean#L61)
- [`CQL.Prominence.Physical.global`](../../CQL/Prominence/PhysicalLearning.lean#L65)
- [`CQL.Prominence.Physical.local_exponential`](../../CQL/Prominence/PhysicalLearning.lean#L70)
- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)

### G.1.unique

Obligation · PDF 117 · TeX 6984–6985 · Proof 6991–7030

The physical active-class SVE is unique even at T=0 or T=1. Universal promotion removes the competitor.

- [`CQL.Prominence.Physical.sve_iff`](../../CQL/Prominence/PhysicalLearning.lean#L61)
- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)

### G.1.stability

Obligation · PDF 117 · TeX 6985–6987 · Proof 6991–7030

The joint equilibrium on the retained positive-frequency domain is globally asymptotically and locally exponentially stable, including endpoint rules.

- [`CQL.Prominence.Physical.global`](../../CQL/Prominence/PhysicalLearning.lean#L65)
- [`CQL.Prominence.Physical.local_exponential`](../../CQL/Prominence/PhysicalLearning.lean#L70)

### G.1.learning

Obligation · PDF 117 · TeX 6987–6989 · Proof 6991–7030

For the actual objective model, fixed reward laws with the maintained second moments and harmonic updates give almost-sure convergence of active values and frequencies.

- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Probability.ConvergesTo`](../../CQL/Probability/ConstantTargetLearning.lean#L33)

## Extra.G.longrun

Support · PDF 118 · TeX 7032–7063

For each fixed finite sensitivity, including zero, and each rule, including both promotion endpoints, harmonic sampling with the stated reward moments gives simultaneous almost-sure realized limits. State frequency tends to 1/J, joint state and brand frequency to dᵢ/J and conditional brand sales to dᵢ using eventually positive state counts. Unconditional competitor and outside shares, margin revenue and sampled reward averages converge to the specified equilibrium shares, profit and consumer payoff.

- [`CQL.Prominence.state_brand_mass`](../../CQL/Prominence/StateMass.lean#L47)
- [`CQL.Prominence.share_sum`](../../CQL/Prominence/Scalar.lean#L93)
- [`CQL.Prominence.IsBranch.other_shares_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L94)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.Physical.longrun`](../../CQL/Prominence/PhysicalStateSales.lean#L85)
- [`CQL.Prominence.Physical.realized`](../../CQL/Prominence/PhysicalOutcomes.lean#L64)
- [`CQL.Prominence.Physical.expected_arm`](../../CQL/Prominence/PhysicalOutcomes.lean#L20)
- [`CQL.Prominence.Physical.state_frequency`](../../CQL/Prominence/PhysicalStateSales.lean#L69)
- [`CQL.Prominence.Physical.menuMass_rows`](../../CQL/Prominence/PhysicalMarket.lean#L67)
- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)
- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Probability.ObjectiveSampling.arm_condExp`](../../CQL/Probability/ArmCalendar.lean#L63)
- [`CQL.Probability.ObjectiveSampling.arm_average`](../../CQL/Probability/ArmCalendar.lean#L103)
- [`CQL.Probability.ObjectiveSampling.reward_arm_average`](../../CQL/Probability/ArmCalendar.lean#L136)
- [`CQL.Probability.ObjectiveSampling.menu_average`](../../CQL/Probability/MenuCalendar.lean#L29)
- [`CQL.Probability.ObjectiveSampling.positiveMenus`](../../CQL/Probability/MenuCalendar.lean#L47)
- [`CQL.Probability.ObjectiveSampling.implemented`](../../CQL/Probability/MenuCalendar.lean#L63)
- [`CQL.Probability.ObjectiveSampling.physicalStepLaw`](../../CQL/Probability/ObjectiveTransition.lean#L88)
- [`CQL.Probability.ObjectiveSampling.selectedRewardMoments`](../../CQL/Probability/SelectedRewardMoments.lean#L72)
- [`CQL.Cycling.Robust.Attainment.Sampling.exists_sampling`](../../CQL/Examples/CycleAttainmentSampling.lean#L129)

## Lemma G.2

**Fixed-rule purchase limits** · `G.2`

PDF 119 · TeX 7068–7098 · Proof 7099–7146

For each fixed rule the canonical finite-SVE branch gives the four interior limits, both endpoint limits, the mixing formula, sales and payoffs.

- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.IsBranch.promoted_tendsto_half`](../../CQL/Prominence/RateLimits.lean#L172)
- [`CQL.Prominence.mixingRate_mem`](../../CQL/Prominence/RateLimits.lean#L202)
- [`CQL.Prominence.mixingRate_eq_sums`](../../CQL/Prominence/RateLimits.lean#L210)
- [`CQL.Prominence.IsBranch.endpoint`](../../CQL/Prominence/ValuationLimit.lean#L118)
- [`CQL.Prominence.limitSales_endpoint`](../../CQL/Prominence/DeterministicRules.lean#L103)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.limits

Obligation · PDF 119 · TeX 7070–7083 · Proof 7099–7146

For 0&lt;T&lt;1 the limiting valuation and both purchase rates follow the entire four-case table, with separate cutoffs at μ\_O and μ\_C.

- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.below-outside

Obligation · PDF 119 · TeX 7077 · Proof 7099–7146

Below μ\_O the limiting triple is (a,0,0) and every state has zero brand sales.

- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.outside-tie

Obligation · PDF 119 · TeX 7078 · Proof 7099–7146

At a=μ\_O the scaled gap vanishes, giving promoted share 1/2, competitive share zero and sales τ/2.

- [`CQL.Prominence.IsBranch.promoted_tendsto_half`](../../CQL/Prominence/RateLimits.lean#L172)
- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.direct

Obligation · PDF 119 · TeX 7079 · Proof 7099–7146

For μ\_O&lt;a≤μ\_C the triple is (a,1,0) and sales equal τ, even at equality with the competitor.

- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.mixing

Obligation · PDF 119 · TeX 7080 · Proof 7099–7146

For a&gt;μ\_C valuation tends to μ\_C, promoted purchases to one and competitive purchases to qτ. State sales tend to τ\_i+(1−τ\_i)qτ.

- [`CQL.Prominence.IsBranch.rate_table`](../../CQL/Prominence/FixedRuleLimits.lean#L45)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.mixing-rate

Obligation · PDF 119 · TeX 7084–7091 · Proof 7099–7146

Strictly above μ\_C the promoted-surplus ratio equals the two-sum formula, and lies strictly between zero and one.

- [`CQL.Prominence.mixingRate_mem`](../../CQL/Prominence/RateLimits.lean#L202)
- [`CQL.Prominence.mixingRate_eq_sums`](../../CQL/Prominence/RateLimits.lean#L210)

### G.2.endpoints

Obligation · PDF 119 · TeX 7093–7094 · Proof 7099–7146

At either endpoint frequency the brand valuation equals the unconditional product mean below μ\_O. All limiting brand sales vanish.

- [`CQL.Prominence.IsBranch.endpoint`](../../CQL/Prominence/ValuationLimit.lean#L118)
- [`CQL.Prominence.limitSales_endpoint`](../../CQL/Prominence/DeterministicRules.lean#L103)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.2.payoffs

Obligation · PDF 119 · TeX 7094–7097 · Proof 7099–7146

For every fixed stationary rule the canonical equilibrium branch gives well-defined limiting profit and consumer welfare.

- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.IsBranch.other_shares_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L94)

## Lemma G.3

**Two-state prominence and welfare** · `G.3`

PDF 120 · TeX 7154–7170 · Proof 7171–7195

High-only uniquely maximizes deterministic profit in two states with the printed mixing rate, welfare μ\_C and larger same-rule oracle welfare.

- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)
- [`CQL.Prominence.two_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L149)
- [`CQL.Prominence.interiorTree_spec`](../../CQL/Prominence/Trees.lean#L99)

### G.3.unique

Obligation · PDF 120 · TeX 7156–7162 · Proof 7171–7195

Every other deterministic policy has zero limiting brand sales, while high-only strictly wins under both positive margins.

- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)

### G.3.outcome

Obligation · PDF 120 · TeX 7162–7167 · Proof 7171–7195

High-only has valuation μ\_C, sales (1,q₂), q₂=(μ\_h−μ\_C)/(μ\_C−μℓ) in (0,1) and profit (m\_h+q₂mℓ)/2.

- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)

### G.3.welfare

Obligation · PDF 120 · TeX 7165 · Proof 7171–7195

High-only limiting welfare equals μ\_C, the value under no prominence.

- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)

### G.3.oracle

Obligation · PDF 120 · TeX 7168–7169 · Proof 7171–7195

On the same high-only interior tree the common-score oracle attains (μ\_h+μ\_C)/2. A canonical tree discharges the representation premise.

- [`CQL.Prominence.two_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L149)
- [`CQL.Prominence.interiorTree_spec`](../../CQL/Prominence/Trees.lean#L99)
- [`CQL.Prominence.two_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L165)

## Proposition G.4

**Optimal deterministic prominence** · `G.4`

PDF 120–121 · TeX 7204–7236 · Proof 7237–7275

Only high-only and high-and-medium can maximize deterministic profit. The exact outcome vectors give both strict comparisons and the equality tie-break.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

### G.4.candidates

Obligation · PDF 120 · TeX 7206–7219 · Proof 7237–7275

All primary maximizers are among the two stated candidates, including the boundary where the high-medium average equals μ\_C.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

### G.4.outcomes

Obligation · PDF 120 · TeX 7213–7227 · Proof 7237–7275

The high-only and pair vectors are (1,q₃,q₃) and (1,1,0), with the corresponding weighted profits and 0&lt;q₃&lt;1.

- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

### G.4.strict-threshold

Obligation · PDF 121 · TeX 7228–7232 · Proof 7237–7275

High-only is strictly optimal exactly when q₃mℓ&gt;(1−q₃)mₘ.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)

### G.4.tie-break

Obligation · PDF 121 · TeX 7233–7235 · Proof 7237–7275

The opposite strict inequality uniquely selects the pair. Equality gives exactly two primary optima and least frequency selects high-only.

- [`CQL.Prominence.three_optimum`](../../CQL/Prominence/DeterministicOptimum.lean#L34)

## Extra.G.oracle

Example · PDF 121 · TeX 7277–7299

Informed deterministic selection is no prominence for two states and medium-only for three. High-only welfare is μ\_C and the fixed-rule ranking gains (μ\_h−μ\_C)/J but cannot be a VE.

- [`CQL.Prominence.two_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L149)
- [`CQL.Prominence.two_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L165)
- [`CQL.Prominence.two_informed_sales`](../../CQL/Prominence/DeterministicInformed.lean#L40)
- [`CQL.Prominence.two_informed_selected`](../../CQL/Prominence/DeterministicInformed.lean#L52)
- [`CQL.Prominence.three_oracle`](../../CQL/Prominence/DeterministicOracle.lean#L157)
- [`CQL.Prominence.three_oracle_gap`](../../CQL/Prominence/DeterministicOracle.lean#L170)
- [`CQL.Prominence.three_informed_sales`](../../CQL/Prominence/DeterministicInformed.lean#L68)
- [`CQL.Prominence.three_informed_selected`](../../CQL/Prominence/DeterministicInformed.lean#L95)
- [`CQL.Prominence.oracle_not_ve_of_promotedMean_gt`](../../CQL/Prominence/DeterministicOracle.lean#L116)
- [`CQL.Prominence.interiorTree_spec`](../../CQL/Prominence/Trees.lean#L99)
- [`CQL.Prominence.two_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L34)
- [`CQL.Prominence.three_outcome`](../../CQL/Prominence/DeterministicOutcomes.lean#L112)

## Proposition G.5

**Optimal randomized prominence** · `G.5`

PDF 122 · TeX 7305–7324 · Proof 7325–7427

At nonnegative margins the full one-constraint sales maximum equals the stationary profit supremum. A fixed deficit coordinate suffices for promoted-only recovery from above. Strict margins force nonattainment. The pointwise replacement can change frequency.

- [`CQL.Prominence.randomSales`](../../CQL/Prominence/RandomSales.lean#L15)
- [`CQL.Prominence.random_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L21)
- [`CQL.Prominence.random_program_maximum`](../../CQL/Prominence/RandomSales.lean#L85)
- [`CQL.Prominence.random_value_lub`](../../CQL/Prominence/RandomSales.lean#L95)
- [`CQL.Prominence.random_supremum`](../../CQL/Prominence/RandomGeneral.lean#L38)
- [`CQL.Prominence.random_implementing_sequence`](../../CQL/Prominence/RandomImplementation.lean#L162)
- [`CQL.Prominence.GreedySales.recovery`](../../CQL/Prominence/RandomImplementation.lean#L99)
- [`CQL.Prominence.RecoveryIndex.implementation`](../../CQL/Prominence/RandomImplementation.lean#L127)
- [`CQL.Prominence.promotedOnly.rates`](../../CQL/Prominence/RandomRegimes.lean#L19)
- [`CQL.Prominence.promotedOnly.sales_eq`](../../CQL/Prominence/RandomRegimes.lean#L23)
- [`CQL.Prominence.random_optimizer_binds`](../../CQL/Prominence/RandomSales.lean#L119)
- [`CQL.Prominence.random_optimizer_full`](../../CQL/Prominence/RandomRegimes.lean#L71)
- [`CQL.Prominence.random_nonattainment`](../../CQL/Prominence/RandomRegimes.lean#L92)
- [`CQL.Prominence.random_replacement`](../../CQL/Prominence/RandomSales.lean#L100)
- [`CQL.Prominence.finite_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L15)
- [`CQL.Prominence.limit_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L22)
- [`CQL.Prominence.positive_purchase_valuation`](../../CQL/Prominence/RandomGeneral.lean#L29)

### G.5.supremum

Obligation · PDF 122 · TeX 7307–7315 · Proof 7325–7427

Every fixed-rule sales vector belongs to the box with nonnegative outside surplus. Extending other feasible vectors to binding without decreasing any coordinate proves the maximum on this larger set equals the least upper bound over all rules.

- [`CQL.Prominence.randomSales`](../../CQL/Prominence/RandomSales.lean#L15)
- [`CQL.Prominence.random_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L21)
- [`CQL.Prominence.random_program_maximum`](../../CQL/Prominence/RandomSales.lean#L85)
- [`CQL.Prominence.random_value_lub`](../../CQL/Prominence/RandomSales.lean#L95)
- [`CQL.Prominence.random_supremum`](../../CQL/Prominence/RandomGeneral.lean#L38)
- [`CQL.Prominence.extend_to_binding`](../../CQL/Prominence/RandomSales.lean#L40)
- [`CQL.Prominence.binding_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L74)

### G.5.approach

Obligation · PDF 122 · TeX 7316–7319 · Proof 7325–7427

One fixed included deficit coordinate is reduced by positive amounts tending to zero. At each retained step both menus occur, rates equal one and zero, and valuation lies strictly above O and tends to O while profit tends to the bound.

- [`CQL.Prominence.random_implementing_sequence`](../../CQL/Prominence/RandomImplementation.lean#L162)
- [`CQL.Prominence.GreedySales.recovery`](../../CQL/Prominence/RandomImplementation.lean#L99)
- [`CQL.Prominence.RecoveryIndex.implementation`](../../CQL/Prominence/RandomImplementation.lean#L127)
- [`CQL.Prominence.promotedOnly.rates`](../../CQL/Prominence/RandomRegimes.lean#L19)
- [`CQL.Prominence.promotedOnly.sales_eq`](../../CQL/Prominence/RandomRegimes.lean#L23)
- [`CQL.Prominence.RecoveryIndex.adjust`](../../CQL/Prominence/RandomImplementation.lean#L107)
- [`CQL.Prominence.RecoveryIndex.promoted_mean`](../../CQL/Prominence/RandomGeneral.lean#L47)
- [`CQL.Prominence.RecoveryIndex.limits`](../../CQL/Prominence/RandomImplementation.lean#L143)

### G.5.nonattainment

Obligation · PDF 122 · TeX 7319–7320 · Proof 7325–7427

For strictly positive margins all optimal sales fill every product at least as good as O and bind. Such sales cannot come from a fixed rule, since the outside tie gives at most half sales.

- [`CQL.Prominence.random_optimizer_binds`](../../CQL/Prominence/RandomSales.lean#L119)
- [`CQL.Prominence.random_optimizer_full`](../../CQL/Prominence/RandomRegimes.lean#L71)
- [`CQL.Prominence.random_nonattainment`](../../CQL/Prominence/RandomRegimes.lean#L92)
- [`CQL.Prominence.binding_policy`](../../CQL/Prominence/RandomImplementation.lean#L73)
- [`CQL.Prominence.tie_promoted_sales`](../../CQL/Prominence/RandomRegimes.lean#L32)

### G.5.replacement

Obligation · PDF 122 · TeX 7321–7323 · Proof 7325–7427

For every rule the limiting coarse objective is weakly increased by a rule with at most one fractional entry. No prescribed frequency is imposed.

- [`CQL.Prominence.random_replacement`](../../CQL/Prominence/RandomSales.lean#L100)

## Extra.G.knapsack

Argument step · PDF 122–123 · TeX 7326–7427

Payoff and ratio ties and zero margins are allowed. A cutoff multiplier certifies the binding ratio fill, including integral exhaustion. Lowering the selected coordinate gives the exact surplus, mean and eventual profit gap. Calibration, half sales at the boundary and strict-margin nonattainment complete the argument.

- [`CQL.Prominence.finite_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L15)
- [`CQL.Prominence.limit_purchase_calibration`](../../CQL/Prominence/RandomGeneral.lean#L22)
- [`CQL.Prominence.positive_purchase_valuation`](../../CQL/Prominence/RandomGeneral.lean#L29)
- [`CQL.Prominence.extend_to_binding`](../../CQL/Prominence/RandomSales.lean#L40)
- [`CQL.Prominence.binding_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L74)
- [`CQL.Prominence.favorableSurplus_pos`](../../CQL/Prominence/RandomKnapsack.lean#L73)
- [`CQL.Prominence.surplus_knapsack`](../../CQL/Prominence/RandomKnapsack.lean#L78)
- [`CQL.Prominence.greedySales_exists`](../../CQL/Prominence/RandomKnapsack.lean#L87)
- [`CQL.Prominence.GreedySales.optimal`](../../CQL/Prominence/RandomKnapsack.lean#L139)
- [`CQL.Prominence.GreedySales.sorted`](../../CQL/Prominence/RandomKnapsack.lean#L130)
- [`CQL.Prominence.GreedySales.sparse`](../../CQL/Prominence/RandomKnapsack.lean#L127)
- [`CQL.Prominence.GreedySales.recovery`](../../CQL/Prominence/RandomImplementation.lean#L99)
- [`CQL.Prominence.RecoveryIndex.adjust`](../../CQL/Prominence/RandomImplementation.lean#L107)
- [`CQL.Prominence.RecoveryIndex.promoted_mean`](../../CQL/Prominence/RandomGeneral.lean#L47)
- [`CQL.Prominence.RecoveryIndex.implementation`](../../CQL/Prominence/RandomImplementation.lean#L127)
- [`CQL.Prominence.RecoveryIndex.limits`](../../CQL/Prominence/RandomImplementation.lean#L143)
- [`CQL.Prominence.binding_policy`](../../CQL/Prominence/RandomImplementation.lean#L73)
- [`CQL.Prominence.random_sales_feasible`](../../CQL/Prominence/RandomSales.lean#L21)
- [`CQL.Prominence.random_program_maximum`](../../CQL/Prominence/RandomSales.lean#L85)
- [`CQL.Prominence.random_optimizer_binds`](../../CQL/Prominence/RandomSales.lean#L119)
- [`CQL.Prominence.random_optimizer_full`](../../CQL/Prominence/RandomRegimes.lean#L71)
- [`CQL.Prominence.random_nonattainment`](../../CQL/Prominence/RandomRegimes.lean#L92)
- [`CQL.Prominence.random_replacement`](../../CQL/Prominence/RandomSales.lean#L100)
- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)

## Corollary G.6

**Two and three states under randomized prominence** · `G.6`

PDF 123–124 · TeX 7432–7461 · Proof 7462–7513

Both strict-margin examples have the specified unique sales optimum, strict gain over all deterministic policies and one-sided implementation. Arbitrary profit-approaching sequences give the valuation, welfare and positive competitor-share limits.

- [`CQL.Prominence.TwoSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L46)
- [`CQL.Prominence.TwoSetup.allocation`](../../CQL/Prominence/RandomExamples.lean#L62)
- [`CQL.Prominence.TwoSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L78)
- [`CQL.Prominence.TwoSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L60)
- [`CQL.Prominence.TwoSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L94)
- [`CQL.Prominence.UniqueRandomSales.unique`](../../CQL/Prominence/RandomLimits.lean#L18)
- [`CQL.Prominence.ThreeSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L105)
- [`CQL.Prominence.ThreeSetup.allocation`](../../CQL/Prominence/RandomExamples.lean#L121)
- [`CQL.Prominence.ThreeSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L140)
- [`CQL.Prominence.ThreeSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L110)
- [`CQL.Prominence.ThreeSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L127)
- [`CQL.Prominence.TwoSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L83)
- [`CQL.Prominence.ThreeSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L145)
- [`CQL.Prominence.TwoSetup.sequence_limits`](../../CQL/Prominence/RandomExamples.lean#L86)
- [`CQL.Prominence.ThreeSetup.sequence_limits`](../../CQL/Prominence/RandomExamples.lean#L148)
- [`CQL.Prominence.TwoSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L40)
- [`CQL.Prominence.ThreeSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L103)
- [`CQL.Prominence.random_value_lub`](../../CQL/Prominence/RandomSales.lean#L95)
- [`CQL.Prominence.capWelfare_zero`](../../CQL/Prominence/CapOutcomes.lean#L73)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)

### G.6.two-state

Obligation · PDF 123 · TeX 7434–7440 · Proof 7462–7513

The cutoff (μₕ−O)/(O−μℓ) lies strictly between q₂ and one. The sole optimal allocation is (1,t₂\*), giving (mₕ+t₂\*mℓ)/2. Profits along (1,t) tend to this bound as t approaches t₂\* from below.

- [`CQL.Prominence.TwoSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L46)
- [`CQL.Prominence.TwoSetup.allocation`](../../CQL/Prominence/RandomExamples.lean#L62)
- [`CQL.Prominence.TwoSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L78)
- [`CQL.Prominence.TwoSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L60)
- [`CQL.Prominence.TwoSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L94)
- [`CQL.Prominence.UniqueRandomSales.unique`](../../CQL/Prominence/RandomLimits.lean#L18)

### G.6.three-state

Obligation · PDF 123 · TeX 7442–7448 · Proof 7462–7513

With (μₕ+μₘ)/2 ≤ C, the cutoff (μₕ+μₘ−2O)/(O−μℓ) lies in (q₃,1). The unique optimizer is (1,1,t₃\*) with value (mₕ+mₘ+t₃\*mℓ)/3, approached from below along (1,1,t).

- [`CQL.Prominence.ThreeSetup.cut_mem`](../../CQL/Prominence/RandomExamples.lean#L105)
- [`CQL.Prominence.ThreeSetup.allocation`](../../CQL/Prominence/RandomExamples.lean#L121)
- [`CQL.Prominence.ThreeSetup.random_value`](../../CQL/Prominence/RandomExamples.lean#L140)
- [`CQL.Prominence.ThreeSetup.direct_interval`](../../CQL/Prominence/RandomPaths.lean#L110)
- [`CQL.Prominence.ThreeSetup.approach`](../../CQL/Prominence/RandomPaths.lean#L127)
- [`CQL.Prominence.UniqueRandomSales.unique`](../../CQL/Prominence/RandomLimits.lean#L18)

### G.6.strict-gain

Obligation · PDF 123 · TeX 7449 · Proof 7462–7513

Strict nonattainment at positive margins applies to each promoted subset in both examples, including the empty and universal subsets.

- [`CQL.Prominence.TwoSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L83)
- [`CQL.Prominence.ThreeSetup.strict_gain`](../../CQL/Prominence/RandomExamples.lean#L145)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)

### G.6.sequence-limits

Obligation · PDF 123 · TeX 7451–7458 · Proof 7462–7513

For each example any sequence with limiting profits tending to the supremum has welfare tending to C−(C−O)(J−1+t\*)/J and competitor share tending to the strictly positive (1−t\*)/J.

- [`CQL.Prominence.TwoSetup.sequence_limits`](../../CQL/Prominence/RandomExamples.lean#L86)
- [`CQL.Prominence.ThreeSetup.sequence_limits`](../../CQL/Prominence/RandomExamples.lean#L148)
- [`CQL.Prominence.TwoSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L40)
- [`CQL.Prominence.ThreeSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L103)

### G.6.valuation

Obligation · PDF 124 · TeX 7459–7460 · Proof 7462–7513

Under the same unrestricted sequence hypothesis the limiting valuation tends to O and the welfare limit is strictly below actual no-promotion welfare C.

- [`CQL.Prominence.TwoSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L40)
- [`CQL.Prominence.ThreeSetup.welfare_limits`](../../CQL/Prominence/RandomWelfare.lean#L103)
- [`CQL.Prominence.capWelfare_zero`](../../CQL/Prominence/CapOutcomes.lean#L73)

## Extra.G.fine

Context · PDF 124–125 · TeX 7539–7581

The identity partition has product availabilities 1/J and omits the competitor exactly at full promotion. Under a common rule the fixed-sensitivity brand rates tend to the O and C comparisons with half ties. The resulting population profit uses the stipulated weights and the fine value includes half the O-tie margins.

- [`CQL.Prominence.Uncapped.fineMarket`](../../CQL/Prominence/RandomPhysicalFine.lean#L21)
- [`CQL.Prominence.Uncapped.fine_availability`](../../CQL/Prominence/RandomPhysicalFine.lean#L29)
- [`CQL.Prominence.Uncapped.fine_active`](../../CQL/Prominence/RandomPartitions.lean#L19)
- [`CQL.Prominence.fineRates`](../../CQL/Prominence/PolicyData.lean#L30)
- [`CQL.Prominence.fineLimitRate`](../../CQL/Prominence/PolicyData.lean#L28)
- [`CQL.Prominence.FineLimits.fine_promoted_limit`](../../CQL/Prominence/FineLimits.lean#L28)
- [`CQL.Prominence.FineLimits.fine_competitive_limit`](../../CQL/Prominence/FineLimits.lean#L37)
- [`CQL.Prominence.Uncapped.fine_arm_expectation`](../../CQL/Prominence/RandomPhysicalFine.lean#L81)
- [`CQL.Prominence.Uncapped.fine_evaluation_limits`](../../CQL/Prominence/RandomCalendar.lean#L84)
- [`CQL.Prominence.fineValue_formula`](../../CQL/Prominence/RandomFine.lean#L29)
- [`CQL.Prominence.fineProfit_eq_iff`](../../CQL/Prominence/RandomFine.lean#L86)
- [`CQL.Prominence.mixedProfit_eq`](../../CQL/Prominence/RandomPopulation.lean#L21)
- [`CQL.Prominence.mixedProfit_limit`](../../CQL/Prominence/RandomPopulation.lean#L32)

## Proposition G.7

**Randomized prominence with heterogeneous consumers** · `G.7`

PDF 125 · TeX 7583–7608 · Proof 7609–7668

Both active joint equilibria are unique and globally asymptotically stable with almost-sure harmonic convergence. Individual profit bounds yield the affine common-rule supremum for all shares via one recovery family. Replacement, strict nonattainment and the unique least-frequency all-fine maximizer all hold.

- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)
- [`CQL.Prominence.Uncapped.fine_active`](../../CQL/Prominence/RandomPartitions.lean#L19)
- [`CQL.Prominence.Uncapped.coarse_stability`](../../CQL/Prominence/RandomPartitions.lean#L44)
- [`CQL.Prominence.Uncapped.fine_stability`](../../CQL/Prominence/RandomPhysicalFine.lean#L50)
- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Prominence.Uncapped.fine_learning`](../../CQL/Prominence/RandomCalendar.lean#L23)
- [`CQL.Prominence.Physical.longrun`](../../CQL/Prominence/PhysicalStateSales.lean#L85)
- [`CQL.Prominence.Uncapped.fine_longrun`](../../CQL/Prominence/RandomCalendar.lean#L28)
- [`CQL.Prominence.Uncapped.population_longrun`](../../CQL/Prominence/RandomPartitions.lean#L66)
- [`CQL.Prominence.Uncapped.population_evaluation`](../../CQL/Prominence/RandomPartitions.lean#L59)
- [`CQL.Prominence.random_program_maximum`](../../CQL/Prominence/RandomSales.lean#L85)
- [`CQL.Prominence.fineValue_formula`](../../CQL/Prominence/RandomFine.lean#L29)
- [`CQL.Prominence.mixedProfit_eq`](../../CQL/Prominence/RandomPopulation.lean#L21)
- [`CQL.Prominence.mixed_value_lub`](../../CQL/Prominence/RandomPopulation.lean#L81)
- [`CQL.Prominence.mixed_supremum`](../../CQL/Prominence/RandomPopulation.lean#L87)
- [`CQL.Prominence.mixed_common_sequence`](../../CQL/Prominence/RandomPopulation.lean#L68)
- [`CQL.Prominence.RecoveryIndex.fine_exact`](../../CQL/Prominence/RandomGeneral.lean#L64)
- [`CQL.Prominence.RecoveryIndex.mixed_limits`](../../CQL/Prominence/RandomGeneral.lean#L76)
- [`CQL.Prominence.mixed_replacement`](../../CQL/Prominence/RandomPopulation.lean#L52)
- [`CQL.Prominence.mixed_gap`](../../CQL/Prominence/RandomPopulation.lean#L37)
- [`CQL.Prominence.mixed_nonattainment`](../../CQL/Prominence/RandomPopulation.lean#L57)
- [`CQL.Prominence.fineGain_sign`](../../CQL/Prominence/RandomFine.lean#L55)
- [`CQL.Prominence.fineProfit_eq_iff`](../../CQL/Prominence/RandomFine.lean#L86)
- [`CQL.Prominence.fineSelector`](../../CQL/Prominence/RandomFine.lean#L23)
- [`CQL.Prominence.fine_selected_iff`](../../CQL/Prominence/RandomFine.lean#L126)
- [`CQL.Prominence.mixed_all_fine`](../../CQL/Prominence/RandomPopulation.lean#L62)

### G.7.equilibria

Obligation · PDF 125 · TeX 7585–7587 · Proof 7609–7668

For each finite sensitivity and rule the active joint zero is unique and globally asymptotically stable for each partition. At frequency one C is absent from both domains.

- [`CQL.Prominence.Physical.active`](../../CQL/Prominence/PhysicalReduction.lean#L16)
- [`CQL.Prominence.Uncapped.fine_active`](../../CQL/Prominence/RandomPartitions.lean#L19)
- [`CQL.Prominence.Uncapped.coarse_stability`](../../CQL/Prominence/RandomPartitions.lean#L44)
- [`CQL.Prominence.Uncapped.fine_stability`](../../CQL/Prominence/RandomPhysicalFine.lean#L50)

### G.7.learning

Obligation · PDF 125 · TeX 7587–7588 · Proof 7609–7668

For each partition, prior, fixed rule and finite sensitivity the observed retained valuation-frequency pair converges almost surely. Calendar averages use actual choices and noisy rewards with the standing second moments. Sensitivity varies only after the fixed-rule limit.

- [`CQL.Prominence.Physical.learning`](../../CQL/Prominence/PhysicalLearning.lean#L81)
- [`CQL.Prominence.Uncapped.fine_learning`](../../CQL/Prominence/RandomCalendar.lean#L23)
- [`CQL.Prominence.Physical.longrun`](../../CQL/Prominence/PhysicalStateSales.lean#L85)
- [`CQL.Prominence.Uncapped.fine_longrun`](../../CQL/Prominence/RandomCalendar.lean#L28)
- [`CQL.Prominence.Uncapped.population_longrun`](../../CQL/Prominence/RandomPartitions.lean#L66)
- [`CQL.Prominence.Uncapped.population_evaluation`](../../CQL/Prominence/RandomPartitions.lean#L59)

### G.7.affine-value

Obligation · PDF 125 · TeX 7588–7593 · Proof 7609–7668

For every λ in \[0,1\] the least upper bound over all common stationary rules is λV\_c+(1−λ)V\_f using the single-constraint coarse maximum and the half-weighted outside ties for fine consumers.

- [`CQL.Prominence.random_program_maximum`](../../CQL/Prominence/RandomSales.lean#L85)
- [`CQL.Prominence.fineValue_formula`](../../CQL/Prominence/RandomFine.lean#L29)
- [`CQL.Prominence.mixedProfit_eq`](../../CQL/Prominence/RandomPopulation.lean#L21)
- [`CQL.Prominence.mixed_value_lub`](../../CQL/Prominence/RandomPopulation.lean#L81)
- [`CQL.Prominence.mixed_supremum`](../../CQL/Prominence/RandomPopulation.lean#L87)

### G.7.common-sequence

Obligation · PDF 125 · TeX 7594–7597 · Proof 7609–7668

The allocation, index and perturbation sequence precede the quantifier over λ. Every stage uses at most one fractional coordinate and attains V\_f exactly. Each share has the required limiting mixed value.

- [`CQL.Prominence.mixed_common_sequence`](../../CQL/Prominence/RandomPopulation.lean#L68)
- [`CQL.Prominence.RecoveryIndex.fine_exact`](../../CQL/Prominence/RandomGeneral.lean#L64)
- [`CQL.Prominence.RecoveryIndex.mixed_limits`](../../CQL/Prominence/RandomGeneral.lean#L76)
- [`CQL.Prominence.RecoveryIndex.adjust`](../../CQL/Prominence/RandomImplementation.lean#L107)
- [`CQL.Prominence.GreedySales.recovery`](../../CQL/Prominence/RandomImplementation.lean#L99)

### G.7.replacement

Obligation · PDF 125 · TeX 7597–7600 · Proof 7609–7668

For each fixed share and policy a weakly improving common replacement uses at most one randomized state. The choice may depend on the share and may change frequency.

- [`CQL.Prominence.mixed_replacement`](../../CQL/Prominence/RandomPopulation.lean#L52)

### G.7.nonattainment

Obligation · PDF 125 · TeX 7600–7601 · Proof 7609–7668

Both component shortfalls are nonnegative. At any positive coarse share including one, the strict coarse shortfall for positive margins forces a strict mixed shortfall for every stationary rule.

- [`CQL.Prominence.mixed_gap`](../../CQL/Prominence/RandomPopulation.lean#L37)
- [`CQL.Prominence.mixed_nonattainment`](../../CQL/Prominence/RandomPopulation.lean#L57)

### G.7.all-fine

Obligation · PDF 125 · TeX 7601–7607 · Proof 7609–7668

At zero coarse share profit reaches the bound exactly when every positive-margin state in \[O,C\] is fully promoted. Setting all other entries to zero uniquely minimizes frequency, including threshold ties and zero margins.

- [`CQL.Prominence.fineGain_sign`](../../CQL/Prominence/RandomFine.lean#L55)
- [`CQL.Prominence.fineProfit_eq_iff`](../../CQL/Prominence/RandomFine.lean#L86)
- [`CQL.Prominence.fineSelector`](../../CQL/Prominence/RandomFine.lean#L23)
- [`CQL.Prominence.fine_selected_iff`](../../CQL/Prominence/RandomFine.lean#L126)
- [`CQL.Prominence.mixed_all_fine`](../../CQL/Prominence/RandomPopulation.lean#L62)
- [`CQL.Prominence.fineSelector_unique`](../../CQL/Prominence/RandomFine.lean#L118)

## Corollary G.8

**Heterogeneous consumers in the illustrations** · `G.8`

PDF 126–127 · TeX 7683–7754 · Proof 7755–7828

At fixed positive coarse share both markets have the printed deterministic comparison, randomized suprema and strict gains. Every approaching sequence gives the actual policy, share, welfare and loss limits. The all-fine selections are treated separately.

- [`CQL.Prominence.TwoSetup.mixed_deterministic`](../../CQL/Prominence/RandomMixedExamples.lean#L85)
- [`CQL.Prominence.ThreeSetup.mixed_candidates`](../../CQL/Prominence/RandomMixedExamples.lean#L133)
- [`CQL.Prominence.ThreeSetup.other_lt_pair`](../../CQL/Prominence/RandomSelection.lean#L37)
- [`CQL.Prominence.ThreeSetup.mixed_primary`](../../CQL/Prominence/RandomSelection.lean#L55)
- [`CQL.Prominence.ThreeSetup.mixed_selected`](../../CQL/Prominence/RandomSelection.lean#L84)
- [`CQL.Prominence.ThreeSetup.candidate_gap`](../../CQL/Prominence/RandomSelection.lean#L23)
- [`CQL.Prominence.ThreeSetup.composition`](../../CQL/Prominence/RandomSelection.lean#L31)
- [`CQL.Prominence.TwoSetup.all_fine`](../../CQL/Prominence/RandomSelection.lean#L12)
- [`CQL.Prominence.ThreeSetup.all_fine`](../../CQL/Prominence/RandomSelection.lean#L19)
- [`CQL.Prominence.TwoSetup.fine_policy`](../../CQL/Prominence/RandomMixedExamples.lean#L75)
- [`CQL.Prominence.ThreeSetup.fine_policy`](../../CQL/Prominence/RandomMixedExamples.lean#L113)
- [`CQL.Prominence.TwoSetup.mixed_value`](../../CQL/Prominence/RandomMixedExamples.lean#L80)
- [`CQL.Prominence.ThreeSetup.mixed_value`](../../CQL/Prominence/RandomMixedExamples.lean#L122)
- [`CQL.Prominence.TwoSetup.mixed_randomized`](../../CQL/Prominence/RandomMixedExamples.lean#L95)
- [`CQL.Prominence.ThreeSetup.mixed_randomized`](../../CQL/Prominence/RandomMixedExamples.lean#L127)
- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.coarse`](../../CQL/Prominence/RandomShares.lean#L57)
- [`CQL.Prominence.coarse_of_mixed`](../../CQL/Prominence/RandomPopulation.lean#L100)
- [`CQL.Prominence.CoarseConvergence.eventually_direct`](../../CQL/Prominence/RandomLimits.lean#L54)
- [`CQL.Prominence.CoarseConvergence.policy`](../../CQL/Prominence/RandomLimits.lean#L55)
- [`CQL.Prominence.promotedOnly.sales_eq`](../../CQL/Prominence/RandomRegimes.lean#L23)
- [`CQL.Prominence.Uncapped.MixedOutcomes.brand_limit`](../../CQL/Prominence/RandomShares.lean#L58)
- [`CQL.Prominence.Uncapped.MixedOutcomes.competitor_limit`](../../CQL/Prominence/RandomShares.lean#L59)
- [`CQL.Prominence.Uncapped.MixedOutcomes.outside_limit`](../../CQL/Prominence/RandomShares.lean#L60)
- [`CQL.Prominence.TwoSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L18)
- [`CQL.Prominence.ThreeSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L79)
- [`CQL.Prominence.Uncapped.MixedOutcomes.welfare`](../../CQL/Prominence/RandomShares.lean#L62)
- [`CQL.Prominence.Uncapped.MixedOutcomes.fine_welfare`](../../CQL/Prominence/RandomShares.lean#L61)
- [`CQL.Prominence.TwoSetup.fine_payoff`](../../CQL/Prominence/RandomWelfare.lean#L25)
- [`CQL.Prominence.ThreeSetup.fine_payoff`](../../CQL/Prominence/RandomWelfare.lean#L87)
- [`CQL.Prominence.Uncapped.MixedOutcomes.gap`](../../CQL/Prominence/RandomShares.lean#L65)
- [`CQL.Prominence.Uncapped.MixedOutcomes.strict`](../../CQL/Prominence/RandomShares.lean#L66)
- [`CQL.Prominence.Uncapped.MixedOutcomes.fine_decline`](../../CQL/Prominence/RandomShares.lean#L64)
- [`CQL.Prominence.TwoSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L32)
- [`CQL.Prominence.ThreeSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L95)
- [`CQL.Prominence.mixed_value_lub`](../../CQL/Prominence/RandomPopulation.lean#L81)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)

### G.8.deterministic

Obligation · PDF 126 · TeX 7685–7702 · Proof 7755–7828

For λ &gt; 0 high-only is uniquely optimal in two states with (mₕ+λq₂mℓ)/2. In three states all other policies lose to the pair except high-only. The two candidate profits are \[mₕ+λq₃(mₘ+mℓ)\]/3 and (mₕ+mₘ)/3.

- [`CQL.Prominence.TwoSetup.mixed_deterministic`](../../CQL/Prominence/RandomMixedExamples.lean#L85)
- [`CQL.Prominence.ThreeSetup.mixed_candidates`](../../CQL/Prominence/RandomMixedExamples.lean#L133)
- [`CQL.Prominence.ThreeSetup.other_lt_pair`](../../CQL/Prominence/RandomSelection.lean#L37)
- [`CQL.Prominence.ThreeSetup.mixed_primary`](../../CQL/Prominence/RandomSelection.lean#L55)
- [`CQL.Prominence.deterministicRule_iff`](../../CQL/Prominence/DeterministicRules.lean#L32)

### G.8.selection

Obligation · PDF 126 · TeX 7703–7712 · Proof 7755–7828

For λ &gt; 0 high-only is selected exactly when λq₃(mₘ+mℓ) ≥ mₘ, including the primary tie. Otherwise the pair is selected. At λ = 0 the unique least-frequency maximizers are empty and medium-only.

- [`CQL.Prominence.ThreeSetup.mixed_selected`](../../CQL/Prominence/RandomSelection.lean#L84)
- [`CQL.Prominence.ThreeSetup.candidate_gap`](../../CQL/Prominence/RandomSelection.lean#L23)
- [`CQL.Prominence.ThreeSetup.composition`](../../CQL/Prominence/RandomSelection.lean#L31)
- [`CQL.Prominence.TwoSetup.all_fine`](../../CQL/Prominence/RandomSelection.lean#L12)
- [`CQL.Prominence.ThreeSetup.all_fine`](../../CQL/Prominence/RandomSelection.lean#L19)
- [`CQL.Prominence.TwoSetup.fine_policy`](../../CQL/Prominence/RandomMixedExamples.lean#L75)
- [`CQL.Prominence.ThreeSetup.fine_policy`](../../CQL/Prominence/RandomMixedExamples.lean#L113)

### G.8.randomized

Obligation · PDF 126–127 · TeX 7714–7720 · Proof 7755–7828

For every fixed λ &gt; 0 the policy least upper bounds are (mₕ+λt₂\*mℓ)/2 and (mₕ+mₘ+λt₃\*mℓ)/3. Every deterministic policy has strictly smaller profit.

- [`CQL.Prominence.TwoSetup.mixed_value`](../../CQL/Prominence/RandomMixedExamples.lean#L80)
- [`CQL.Prominence.ThreeSetup.mixed_value`](../../CQL/Prominence/RandomMixedExamples.lean#L122)
- [`CQL.Prominence.TwoSetup.mixed_randomized`](../../CQL/Prominence/RandomMixedExamples.lean#L95)
- [`CQL.Prominence.ThreeSetup.mixed_randomized`](../../CQL/Prominence/RandomMixedExamples.lean#L127)

### G.8.policies

Obligation · PDF 127 · TeX 7720–7726 · Proof 7755–7828

For any maximizing sequence at fixed λ &gt; 0 the coarse profit also tends to its bound. Sales approach the unique optimizer and eventually coincide with the policy, giving (1,t₂\*) or (1,1,t₃\*) in the limit.

- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.coarse`](../../CQL/Prominence/RandomShares.lean#L57)
- [`CQL.Prominence.coarse_of_mixed`](../../CQL/Prominence/RandomPopulation.lean#L100)
- [`CQL.Prominence.CoarseConvergence.eventually_direct`](../../CQL/Prominence/RandomLimits.lean#L54)
- [`CQL.Prominence.CoarseConvergence.policy`](../../CQL/Prominence/RandomLimits.lean#L55)
- [`CQL.Prominence.promotedOnly.sales_eq`](../../CQL/Prominence/RandomRegimes.lean#L23)
- [`CQL.Prominence.mixed_value_lub`](../../CQL/Prominence/RandomPopulation.lean#L81)

### G.8.shares

Obligation · PDF 127 · TeX 7727–7734 · Proof 7755–7828

Along every such sequence at fixed λ &gt; 0, the weighted brand, competitor and outside shares tend respectively to (J−1+λt\*)/J, (1−t\*)/J and (1−λ)t\*/J.

- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.coarse`](../../CQL/Prominence/RandomShares.lean#L57)
- [`CQL.Prominence.Uncapped.MixedOutcomes.brand_limit`](../../CQL/Prominence/RandomShares.lean#L58)
- [`CQL.Prominence.Uncapped.MixedOutcomes.competitor_limit`](../../CQL/Prominence/RandomShares.lean#L59)
- [`CQL.Prominence.Uncapped.MixedOutcomes.outside_limit`](../../CQL/Prominence/RandomShares.lean#L60)
- [`CQL.Prominence.TwoSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L18)
- [`CQL.Prominence.ThreeSetup.fine_shares`](../../CQL/Prominence/RandomWelfare.lean#L79)

### G.8.welfare

Obligation · PDF 127 · TeX 7735–7744 · Proof 7755–7828

At fixed λ &gt; 0 the welfare limit is the population average of the G.6 limit and the fine payoff \[μₕ + (μₘ in three states) + t\*O + (1−t\*)C\]/J. This holds for every profit-approaching sequence.

- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.coarse`](../../CQL/Prominence/RandomShares.lean#L57)
- [`CQL.Prominence.Uncapped.MixedOutcomes.welfare`](../../CQL/Prominence/RandomShares.lean#L62)
- [`CQL.Prominence.Uncapped.MixedOutcomes.fine_welfare`](../../CQL/Prominence/RandomShares.lean#L61)
- [`CQL.Prominence.TwoSetup.fine_payoff`](../../CQL/Prominence/RandomWelfare.lean#L25)
- [`CQL.Prominence.ThreeSetup.fine_payoff`](../../CQL/Prominence/RandomWelfare.lean#L87)

### G.8.loss

Obligation · PDF 127 · TeX 7745–7753 · Proof 7755–7828

Subtracting the population limit from actual no-promotion welfare gives the strictly positive (C−O)(λ+t₂\*)/2 or \[(C−O)(2λ+t₃\*)+(1−λ)(C−μₘ)\]/3. Each fine-type loss is itself positive.

- [`CQL.Prominence.TwoSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L50)
- [`CQL.Prominence.ThreeSetup.mixed_limits`](../../CQL/Prominence/RandomWelfare.lean#L113)
- [`CQL.Prominence.Uncapped.MixedOutcomes.coarse`](../../CQL/Prominence/RandomShares.lean#L57)
- [`CQL.Prominence.Uncapped.MixedOutcomes.gap`](../../CQL/Prominence/RandomShares.lean#L65)
- [`CQL.Prominence.Uncapped.MixedOutcomes.strict`](../../CQL/Prominence/RandomShares.lean#L66)
- [`CQL.Prominence.Uncapped.MixedOutcomes.fine_decline`](../../CQL/Prominence/RandomShares.lean#L64)
- [`CQL.Prominence.TwoSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L32)
- [`CQL.Prominence.ThreeSetup.fine_loss`](../../CQL/Prominence/RandomWelfare.lean#L95)

## Setup.G.cap

Context · PDF 128 · TeX 7831–7849

In the all-coarse stationary market, permitted rules have frequency at most ρ∈\[0,1\]. Limiting equilibrium profit is evaluated before taking suprema or policy-sequence limits.

- [`CQL.Prominence.permitted`](../../CQL/Prominence/SparseOptima.lean#L19)
- [`CQL.Prominence.Fraction`](../../CQL/Prominence/SparseOptima.lean#L17)
- [`CQL.Prominence.frequency`](../../CQL/Prominence/Market.lean#L40)
- [`CQL.Prominence.policyValue`](../../CQL/Prominence/SparseOptima.lean#L31)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)

## Proposition G.9

**Optimal randomized prominence under a cap** · `G.9`

PDF 128–129 · TeX 7851–7901 · Proof 7903–8000

For every cap in \[0,1\] the all-coarse stationary limiting profit supremum is max(A,B). Exact competitor recovery, direct implementation and approximation, the nonattainment equivalence and zero-cap conclusion hold. Two-state sparsity holds for replacements and for attained or approaching policies. The replacement extends to every fixed consumer mix and is sharp with both types present.

- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)
- [`CQL.Prominence.sale_sum_pos`](../../CQL/Prominence/SalesDomain.lean#L67)
- [`CQL.Prominence.outside_surplus_eq`](../../CQL/Prominence/SalesDomain.lean#L62)
- [`CQL.Prominence.minSale_lt_one`](../../CQL/Prominence/SalesDomain.lean#L82)
- [`CQL.Prominence.minSale_zero`](../../CQL/Prominence/SalesDomain.lean#L77)
- [`CQL.Prominence.limitSales_endpoint`](../../CQL/Prominence/DeterministicRules.lean#L103)
- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.attained_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L140)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.direct_maximum`](../../CQL/Prominence/CapProgramValues.lean#L61)
- [`CQL.Prominence.competitor_maximum`](../../CQL/Prominence/CapProgramValues.lean#L64)
- [`CQL.Prominence.cap_value_lub`](../../CQL/Prominence/CapProgramValues.lean#L67)
- [`CQL.Prominence.cap_value_eq_max`](../../CQL/Prominence/CapProgramValues.lean#L111)
- [`CQL.Prominence.capped_actual_sales`](../../CQL/Prominence/CapPrograms.lean#L58)
- [`CQL.Prominence.capped_competitor_recovery`](../../CQL/Prominence/CapPrograms.lean#L73)
- [`CQL.Prominence.capped_direct_implementation`](../../CQL/Prominence/CapDirectRecovery.lean#L13)
- [`CQL.Prominence.capped_direct_approximation`](../../CQL/Prominence/CapDirectRecovery.lean#L88)
- [`CQL.Prominence.nonattainment_iff`](../../CQL/Prominence/CapAttainment.lean#L78)
- [`CQL.Prominence.rule_zero_cap`](../../CQL/Prominence/CapProgramValues.lean#L81)
- [`CQL.Prominence.cap_zero_values`](../../CQL/Prominence/CapProgramValues.lean#L106)
- [`CQL.Prominence.capped_sparse_replacement`](../../CQL/Prominence/CapSparse.lean#L28)
- [`CQL.Prominence.exists_capped_sparse_sequence`](../../CQL/Prominence/CapSparse.lean#L41)
- [`CQL.Prominence.cap_exact_sparse`](../../CQL/Prominence/CapSparse.lean#L49)
- [`CQL.Prominence.capped_fixed_mix_replacement`](../../CQL/Prominence/CapSparse.lean#L22)
- [`CQL.Prominence.mixed_two_states_sharp`](../../CQL/Prominence/CapSparse.lean#L56)
- [`CQL.Prominence.FineLimits.population_limit`](../../CQL/Prominence/FineLimits.lean#L55)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)

### G.9.value

Obligation · PDF 128 · TeX 7853–7876 · Proof 7903–8000

Both displayed programs have maxima. Their larger value is the least upper bound of all-coarse limiting profits over actual stationary rules at every frequency cap, including zero and one.

- [`CQL.Prominence.cappedDirect`](../../CQL/Prominence/CapPrograms.lean#L15)
- [`CQL.Prominence.cappedCompetitor`](../../CQL/Prominence/CapPrograms.lean#L19)
- [`CQL.Prominence.direct_maximum`](../../CQL/Prominence/CapProgramValues.lean#L61)
- [`CQL.Prominence.competitor_maximum`](../../CQL/Prominence/CapProgramValues.lean#L64)
- [`CQL.Prominence.capped_actual_sales`](../../CQL/Prominence/CapPrograms.lean#L58)
- [`CQL.Prominence.cap_value_lub`](../../CQL/Prominence/CapProgramValues.lean#L67)
- [`CQL.Prominence.cap_value_eq_max`](../../CQL/Prominence/CapProgramValues.lean#L111)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.IsBranch.profit_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L112)

### G.9.competitor

Obligation · PDF 128 · TeX 7877–7883 · Proof 7903–8000

Every B-feasible allocation has q = min d &lt; 1 and is implemented at the minimum feasible frequency by τᵢ = (dᵢ−q)/(1−q) within the cap. The unpromoted rate equals q. Zero sales give the zero rule and nonzero sales allow both zero and positive minima.

- [`CQL.Prominence.cappedCompetitor`](../../CQL/Prominence/CapPrograms.lean#L19)
- [`CQL.Prominence.capped_competitor_recovery`](../../CQL/Prominence/CapPrograms.lean#L73)
- [`CQL.Prominence.face_cap_iff`](../../CQL/Prominence/CapPrograms.lean#L34)
- [`CQL.Prominence.competitor_feasibleSales`](../../CQL/Prominence/CapPrograms.lean#L28)
- [`CQL.Prominence.zero_sales_at_endpoints`](../../CQL/Prominence/CapPrograms.lean#L67)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.IsBranch.sales_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L81)
- [`CQL.Prominence.minSale_lt_one`](../../CQL/Prominence/SalesDomain.lean#L82)
- [`CQL.Prominence.minSale_zero`](../../CQL/Prominence/SalesDomain.lean#L77)
- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)
- [`CQL.Prominence.limitSales_feasible_and_frequency`](../../CQL/Prominence/SalesFeasibility.lean#L65)

### G.9.direct

Obligation · PDF 128 · TeX 7884–7887 · Proof 7903–8000

For any A-feasible allocation with strictly positive outside surplus the direct rule implements the allocation under the cap, including equality at the competitor mean. For every positive cap, every feasible A allocation, including zero and outside ties, is a limit of sales of feasible rules with strict outside surplus.

- [`CQL.Prominence.open_sales_implementation`](../../CQL/Prominence/SalesImplementation.lean#L22)
- [`CQL.Prominence.outside_boundary_implementation`](../../CQL/Prominence/SalesClosure.lean#L21)
- [`CQL.Prominence.capped_direct_implementation`](../../CQL/Prominence/CapDirectRecovery.lean#L13)
- [`CQL.Prominence.capped_direct_seed`](../../CQL/Prominence/CapDirectRecovery.lean#L47)
- [`CQL.Prominence.capped_direct_approximation`](../../CQL/Prominence/CapDirectRecovery.lean#L88)

### G.9.attainment

Obligation · PDF 128–129 · TeX 7887–7892 · Proof 7903–8000

Nonattainment is equivalent to A &gt; B and zero outside surplus at every A optimizer. An exact tie with the outside payoff bounds profit by A/2. Program ties and zero value are covered. At cap zero the only rule is no promotion and both programs and the supremum have value zero.

- [`CQL.Prominence.nonattainment_iff`](../../CQL/Prominence/CapAttainment.lean#L78)
- [`CQL.Prominence.at_outside_profit_le_half`](../../CQL/Prominence/CapAttainment.lean#L35)
- [`CQL.Prominence.positive_surplus_of_near_profit`](../../CQL/Prominence/CapAttainment.lean#L56)
- [`CQL.Prominence.neutral_attainment_iff`](../../CQL/Prominence/CapOutcomes.lean#L109)
- [`CQL.Prominence.capped_direct_implementation`](../../CQL/Prominence/CapDirectRecovery.lean#L13)
- [`CQL.Prominence.rule_zero_cap`](../../CQL/Prominence/CapProgramValues.lean#L81)
- [`CQL.Prominence.direct_zero_cap`](../../CQL/Prominence/CapProgramValues.lean#L88)
- [`CQL.Prominence.competitor_zero_cap`](../../CQL/Prominence/CapProgramValues.lean#L97)
- [`CQL.Prominence.cap_zero_values`](../../CQL/Prominence/CapProgramValues.lean#L106)

### G.9.sparsity

Obligation · PDF 129 · TeX 7894–7897 · Proof 7903–8000

Every stationary rule has a replacement with unchanged frequency and coarse welfare, weakly higher all-coarse limiting profit and at most two fractional states. Such rules can attain any attained capped value and approach every capped value.

- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.attained_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L140)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.capped_sparse_replacement`](../../CQL/Prominence/CapSparse.lean#L28)
- [`CQL.Prominence.cap_approach_sparse`](../../CQL/Prominence/CapSparse.lean#L34)
- [`CQL.Prominence.cap_exact_sparse`](../../CQL/Prominence/CapSparse.lean#L49)
- [`CQL.Prominence.exists_capped_sparse_sequence`](../../CQL/Prominence/CapSparse.lean#L41)

### G.9.mixtures

Obligation · PDF 129 · TeX 7897–7900 · Proof 7903–8000

Every fixed composition, including the endpoints, admits a same-frequency replacement with at most two fractional states and weakly higher limiting population profit. A strict one-state supremum gap occurs with both shares positive. The two-program formula is for the all-coarse population.

- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.attained_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L140)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.capped_fixed_mix_replacement`](../../CQL/Prominence/CapSparse.lean#L22)
- [`CQL.Prominence.mixed_two_states_sharp`](../../CQL/Prominence/CapSparse.lean#L56)
- [`CQL.Prominence.FineLimits.population_limit`](../../CQL/Prominence/FineLimits.lean#L55)

## Proposition G.10

**Welfare under a prominence cap** · `G.10`

PDF 130 · TeX 8002–8029 · Proof 8031–8091

Every rule is bounded by no-promotion welfare. A neutral exact maximizer exists iff B ≥ A and can be chosen sparse. For positive cap and value the sharp lower bound μ\_C−G holds along all profit-approaching sequences with sparse attainment in the limit. Universal welfare preservation is equivalent to G = 0. Strict program comparisons imply preservation or a common positive eventual loss as stated.

- [`CQL.Prominence.capWelfare_formula`](../../CQL/Prominence/CapOutcomes.lean#L54)
- [`CQL.Prominence.capWelfare_le`](../../CQL/Prominence/CapOutcomes.lean#L68)
- [`CQL.Prominence.capWelfare_zero`](../../CQL/Prominence/CapOutcomes.lean#L73)
- [`CQL.Prominence.neutral_attainment_iff`](../../CQL/Prominence/CapOutcomes.lean#L109)
- [`CQL.Prominence.maximum_optimalSalesGap`](../../CQL/Prominence/CapWelfareLimits.lean#L24)
- [`CQL.Prominence.optimalSalesGap_empty`](../../CQL/Prominence/CapWelfareLimits.lean#L30)
- [`CQL.Prominence.cap_welfare_liminf`](../../CQL/Prominence/CapWelfareLimits.lean#L88)
- [`CQL.Prominence.cap_welfare_sharp_sequence`](../../CQL/Prominence/CapWelfareSharp.lean#L14)
- [`CQL.Prominence.cap_exact_sparse`](../../CQL/Prominence/CapSparse.lean#L49)
- [`CQL.Prominence.cap_all_neutral_iff`](../../CQL/Prominence/CapWelfareSharp.lean#L41)
- [`CQL.Prominence.cap_neutral_of_competitor_wins`](../../CQL/Prominence/CapWelfareSharp.lean#L53)
- [`CQL.Prominence.cap_uniform_loss_of_direct_wins`](../../CQL/Prominence/CapWelfareSharp.lean#L64)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)

### G.10.ceiling

Obligation · PDF 130 · TeX 8004–8005 · Proof 8031–8091

The welfare deficit equals the sales gap plus the outside share times μ\_C−μ\_O. Both terms are nonnegative, so limiting welfare never exceeds no-promotion welfare μ\_C for any rule.

- [`CQL.Prominence.capWelfare_formula`](../../CQL/Prominence/CapOutcomes.lean#L54)
- [`CQL.Prominence.capWelfare_le`](../../CQL/Prominence/CapOutcomes.lean#L68)
- [`CQL.Prominence.capWelfare_zero`](../../CQL/Prominence/CapOutcomes.lean#L73)
- [`CQL.Prominence.limitOutside_nonnegative`](../../CQL/Prominence/CapOutcomes.lean#L49)
- [`CQL.Prominence.salesGap_nonnegative`](../../CQL/Prominence/CapOutcomes.lean#L24)
- [`CQL.Prominence.limitSales_feasible_and_frequency`](../../CQL/Prominence/SalesFeasibility.lean#L65)
- [`CQL.Prominence.IsBranch.welfare_tendsto`](../../CQL/Prominence/FixedRuleLimits.lean#L116)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.10.neutrality

Obligation · PDF 130 · TeX 8005–8006 · Proof 8031–8091

A neutral exact profit maximizer exists exactly when B ≥ A, including equal program values, zero value and zero cap. Every neutral feasible rule has B-feasible sales and every B allocation has a neutral implementation.

- [`CQL.Prominence.neutral_sales_in_competitor`](../../CQL/Prominence/CapOutcomes.lean#L82)
- [`CQL.Prominence.calibrated_actual_in_competitor`](../../CQL/Prominence/CapOutcomes.lean#L76)
- [`CQL.Prominence.competitor_neutral_implementation`](../../CQL/Prominence/CapOutcomes.lean#L90)
- [`CQL.Prominence.neutral_attainment_iff`](../../CQL/Prominence/CapOutcomes.lean#L109)

### G.10.lower-bound

Obligation · PDF 130 · TeX 8008–8021 · Proof 8031–8091

G maximizes the mean competitor deficit on A-feasible sales with profit equal to the full capped value, with zero for the empty set. At positive value every feasible profit-approaching sequence has welfare liminf at least μ\_C−G.

- [`CQL.Prominence.salesGap`](../../CQL/Prominence/CapOutcomes.lean#L14)
- [`CQL.Prominence.optimalDirectSales`](../../CQL/Prominence/CapWelfareLimits.lean#L14)
- [`CQL.Prominence.optimalSalesGap`](../../CQL/Prominence/CapWelfareLimits.lean#L17)
- [`CQL.Prominence.maximum_optimalSalesGap`](../../CQL/Prominence/CapWelfareLimits.lean#L24)
- [`CQL.Prominence.optimalSalesGap_empty`](../../CQL/Prominence/CapWelfareLimits.lean#L30)
- [`CQL.Prominence.eventually_in_optimal_neighborhood`](../../CQL/Prominence/CapWelfareLimits.lean#L49)
- [`CQL.Prominence.eventually_welfare_identity`](../../CQL/Prominence/CapWelfareLimits.lean#L66)
- [`CQL.Prominence.eventual_welfare_lower`](../../CQL/Prominence/CapWelfareLimits.lean#L71)
- [`CQL.Prominence.cap_welfare_liminf`](../../CQL/Prominence/CapWelfareLimits.lean#L88)

### G.10.sharpness

Obligation · PDF 130 · TeX 8022–8025 · Proof 8031–8091

For each positive cap a feasible profit-approaching sequence with at most two fractional states per rule has welfare converging to μ\_C−G. Any exact neutral maximizer can be replaced by an exact neutral maximizer with at most two fractional states.

- [`CQL.Prominence.cap_welfare_sharp_sequence`](../../CQL/Prominence/CapWelfareSharp.lean#L14)
- [`CQL.Prominence.cap_approach_sparse`](../../CQL/Prominence/CapSparse.lean#L34)
- [`CQL.Prominence.cap_exact_sparse`](../../CQL/Prominence/CapSparse.lean#L49)
- [`CQL.Prominence.neutral_attainment_iff`](../../CQL/Prominence/CapOutcomes.lean#L109)

### G.10.all-neutral

Obligation · PDF 130 · TeX 8025–8026 · Proof 8031–8091

For positive cap and positive value, welfare converges to μ\_C along every feasible profit-approaching sequence iff G = 0, including the case A = B.

- [`CQL.Prominence.cap_all_neutral_iff`](../../CQL/Prominence/CapWelfareSharp.lean#L41)
- [`CQL.Prominence.cap_welfare_sharp_sequence`](../../CQL/Prominence/CapWelfareSharp.lean#L14)
- [`CQL.Prominence.eventual_welfare_lower`](../../CQL/Prominence/CapWelfareLimits.lean#L71)
- [`CQL.Prominence.capWelfare_le`](../../CQL/Prominence/CapOutcomes.lean#L68)

### G.10.comparison

Obligation · PDF 130 · TeX 8026–8028 · Proof 8031–8091

Under the stated positive cap and value assumptions, B &gt; A forces every approaching sequence to preserve welfare. For A &gt; B one common δ &gt; 0 bounds welfare by μ\_C−δ eventually along every such sequence.

- [`CQL.Prominence.cap_neutral_of_competitor_wins`](../../CQL/Prominence/CapWelfareSharp.lean#L53)
- [`CQL.Prominence.cap_uniform_loss_of_direct_wins`](../../CQL/Prominence/CapWelfareSharp.lean#L64)
- [`CQL.Prominence.compact_optimalDirectSales`](../../CQL/Prominence/CapWelfareLimits.lean#L21)
- [`CQL.Prominence.optimalDirect_nonempty_iff`](../../CQL/Prominence/CapWelfareLimits.lean#L39)

## Extra.G.neutral

Example · PDF 131 · TeX 8093–8112

For the stated two-state market at ρ = 1/10 the exact program maxima are 401/5000 and 401/3200 at (4/25,1/25) and (1/4,1/16). The rule (1/5,0) attains the latter value with unpromoted purchase probability 1/16 and welfare 6/5. Every profit-approaching sequence preserves welfare.

- [`CQL.Prominence.NeutralCapExample.market`](../../CQL/Prominence/NeutralCapExample.lean#L14)
- [`CQL.Prominence.NeutralCapExample.cap`](../../CQL/Prominence/NeutralCapExample.lean#L24)
- [`CQL.Prominence.NeutralCapExample.direct`](../../CQL/Prominence/NeutralCapExample.lean#L25)
- [`CQL.Prominence.NeutralCapExample.calibrated`](../../CQL/Prominence/NeutralCapExample.lean#L26)
- [`CQL.Prominence.NeutralCapExample.rule`](../../CQL/Prominence/NeutralCapExample.lean#L27)
- [`CQL.Prominence.NeutralCapExample.direct_program`](../../CQL/Prominence/NeutralCapExample.lean#L35)
- [`CQL.Prominence.NeutralCapExample.competitor_program`](../../CQL/Prominence/NeutralCapExample.lean#L50)
- [`CQL.Prominence.NeutralCapExample.program_values`](../../CQL/Prominence/NeutralCapExample.lean#L66)
- [`CQL.Prominence.NeutralCapExample.physical_outcomes`](../../CQL/Prominence/NeutralCapExample.lean#L71)
- [`CQL.Prominence.NeutralCapExample.preserves_welfare`](../../CQL/Prominence/NeutralCapExample.lean#L84)

## Extra.G.sharp

Example · PDF 131–135 · TeX 8115–8383

In the three-state cap example both programs give the stated comparison. Every approaching sequence has the specified policy and welfare limits, with strict two-state sharpness for interior caps and every positive coarse share.

- [`CQL.Prominence.CapExample.profit_supremum`](../../CQL/Prominence/CapExampleLimits.lean#L92)
- [`CQL.Prominence.CapExample.nonattainment`](../../CQL/Prominence/CapExamplePolicies.lean#L94)
- [`CQL.Prominence.CapExample.policy_limit`](../../CQL/Prominence/CapExampleLimits.lean#L122)
- [`CQL.Prominence.CapExample.coarse_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L40)
- [`CQL.Prominence.CapExample.coarse_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L51)
- [`CQL.Prominence.CapExample.real_parameter_implementation`](../../CQL/Prominence/CapExampleBoundary.lean#L31)
- [`CQL.Prominence.CapExample.zero_cap_policy`](../../CQL/Prominence/CapExampleLimits.lean#L82)
- [`CQL.Prominence.CapExample.eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L14)
- [`CQL.Prominence.CapExample.restricted_gap`](../../CQL/Prominence/CapExampleSharpness.lean#L40)
- [`CQL.Prominence.CapExample.population_supremum`](../../CQL/Prominence/CapExampleSharpness.lean#L72)
- [`CQL.Prominence.CapExample.population_nonattainment`](../../CQL/Prominence/CapExampleSharpness.lean#L88)
- [`CQL.Prominence.CapExample.population_policy_limit`](../../CQL/Prominence/CapExampleSharpness.lean#L110)
- [`CQL.Prominence.CapExample.population_eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L117)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.CapExample.baseline_welfare`](../../CQL/Prominence/CapExampleWelfare.lean#L62)
- [`CQL.Prominence.CapExample.population_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L67)
- [`CQL.Prominence.CapExample.population_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L85)
- [`CQL.Prominence.CapExample.fine_profit`](../../CQL/Prominence/CapExample.lean#L96)
- [`CQL.Prominence.CapExample.all_fine_selected`](../../CQL/Prominence/CapExampleSharpness.lean#L136)
- [`CQL.Prominence.CapExample.first_program`](../../CQL/Prominence/CapExample.lean#L50)
- [`CQL.Prominence.CapExample.competitive_bound`](../../CQL/Prominence/CapExample.lean#L68)
- [`CQL.Prominence.CapExample.competitiveValue_lt`](../../CQL/Prominence/CapExample.lean#L84)
- [`CQL.Prominence.CapExample.limiting_rule_tie`](../../CQL/Prominence/CapExampleBoundary.lean#L63)
- [`CQL.Prominence.CapExample.population_gap_eq`](../../CQL/Prominence/CapExampleSharpness.lean#L125)

## Proposition G.11

**The optimal response to a prominence cap** · `G.11`

PDF 131–132 · TeX 8136–8189 · Proof 8191–8369

At every cap the printed supremum, attainment distinction, all-sequence policy and welfare limits, explicit family, sharpness and composition endpoints hold.

- [`CQL.Prominence.CapExample.profit_supremum`](../../CQL/Prominence/CapExampleLimits.lean#L92)
- [`CQL.Prominence.CapExample.nonattainment`](../../CQL/Prominence/CapExamplePolicies.lean#L94)
- [`CQL.Prominence.CapExample.policy_limit`](../../CQL/Prominence/CapExampleLimits.lean#L122)
- [`CQL.Prominence.CapExample.coarse_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L40)
- [`CQL.Prominence.CapExample.coarse_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L51)
- [`CQL.Prominence.CapExample.real_parameter_implementation`](../../CQL/Prominence/CapExampleBoundary.lean#L31)
- [`CQL.Prominence.CapExample.zero_cap_policy`](../../CQL/Prominence/CapExampleLimits.lean#L82)
- [`CQL.Prominence.CapExample.eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L14)
- [`CQL.Prominence.CapExample.restricted_gap`](../../CQL/Prominence/CapExampleSharpness.lean#L40)
- [`CQL.Prominence.CapExample.population_supremum`](../../CQL/Prominence/CapExampleSharpness.lean#L72)
- [`CQL.Prominence.CapExample.population_nonattainment`](../../CQL/Prominence/CapExampleSharpness.lean#L88)
- [`CQL.Prominence.CapExample.population_policy_limit`](../../CQL/Prominence/CapExampleSharpness.lean#L110)
- [`CQL.Prominence.CapExample.population_eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L117)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.CapExample.baseline_welfare`](../../CQL/Prominence/CapExampleWelfare.lean#L62)
- [`CQL.Prominence.CapExample.population_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L67)
- [`CQL.Prominence.CapExample.population_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L85)
- [`CQL.Prominence.CapExample.fine_profit`](../../CQL/Prominence/CapExample.lean#L96)
- [`CQL.Prominence.CapExample.all_fine_selected`](../../CQL/Prominence/CapExampleSharpness.lean#L136)
- [`CQL.Prominence.CapExample.population_gap_eq`](../../CQL/Prominence/CapExampleSharpness.lean#L125)
- [`CQL.Prominence.CapExample.implementing_sequence`](../../CQL/Prominence/CapExampleLimits.lean#L57)

### G.11.cap-value

Obligation · PDF 131–132 · TeX 8138–8148 · Proof 8191–8369

For every ρ∈\[0,1\] the all-coarse supremum equals 169 min{ρ,167/400}/835.

- [`CQL.Prominence.CapExample.profit_supremum`](../../CQL/Prominence/CapExampleLimits.lean#L92)

### G.11.limits

Obligation · PDF 132 · TeX 8149–8160 · Proof 8191–8369

At positive cap every approaching sequence tends to (400r/167,0,101r/167), and its welfare tends to 11/10−r/10&lt;11/10.

- [`CQL.Prominence.CapExample.policy_limit`](../../CQL/Prominence/CapExampleLimits.lean#L122)
- [`CQL.Prominence.CapExample.coarse_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L40)
- [`CQL.Prominence.CapExample.coarse_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L51)

### G.11.nonattainment

Obligation · PDF 132 · TeX 8149 · Proof 8191–8369

Every individual rule feasible under a positive cap earns strictly less than the supremum.

- [`CQL.Prominence.CapExample.nonattainment`](../../CQL/Prominence/CapExamplePolicies.lean#L94)
- [`CQL.Prominence.CapExample.profit_supremum`](../../CQL/Prominence/CapExampleLimits.lean#L92)
- [`CQL.Prominence.CapExample.limiting_rule_tie`](../../CQL/Prominence/CapExampleBoundary.lean#L63)

### G.11.implementation

Obligation · PDF 132 · TeX 8161–8164 · Proof 8191–8369

A decreasing positive ε sequence scales the low coordinate by 1−ε and approaches the value. At zero cap only no prominence is feasible, with zero profit and welfare 11/10.

- [`CQL.Prominence.CapExample.real_parameter_implementation`](../../CQL/Prominence/CapExampleBoundary.lean#L31)
- [`CQL.Prominence.CapExample.zero_cap_policy`](../../CQL/Prominence/CapExampleLimits.lean#L82)
- [`CQL.Prominence.CapExample.implementing_sequence`](../../CQL/Prominence/CapExampleLimits.lean#L57)

### G.11.sharpness

Obligation · PDF 132 · TeX 8166–8168 · Proof 8191–8369

For 0&lt;ρ&lt;167/400 all approaching sequences eventually randomize in high and low. The one-fractional-state supremum is strictly smaller.

- [`CQL.Prominence.CapExample.eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L14)
- [`CQL.Prominence.CapExample.restricted_gap`](../../CQL/Prominence/CapExampleSharpness.lean#L40)

### G.11.population

Obligation · PDF 132 · TeX 8170–8177 · Proof 8191–8369

The supremum is λ169r/835+(1−λ)/3000. At each fixed λ&gt;0, nonattainment and policy convergence hold for ρ&gt;0 and sharp two-state randomization for 0&lt;ρ&lt;167/400.

- [`CQL.Prominence.CapExample.population_supremum`](../../CQL/Prominence/CapExampleSharpness.lean#L72)
- [`CQL.Prominence.CapExample.population_nonattainment`](../../CQL/Prominence/CapExampleSharpness.lean#L88)
- [`CQL.Prominence.CapExample.population_policy_limit`](../../CQL/Prominence/CapExampleSharpness.lean#L110)
- [`CQL.Prominence.CapExample.population_eventual_randomization`](../../CQL/Prominence/CapExampleSharpness.lean#L117)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.CapExample.population_gap_eq`](../../CQL/Prominence/CapExampleSharpness.lean#L125)
- [`CQL.Prominence.CapExample.population_profit`](../../CQL/Prominence/CapExample.lean#L100)

### G.11.population-welfare

Obligation · PDF 132 · TeX 8177–8186 · Proof 8191–8369

At positive cap and λ&gt;0 the limiting welfare of each approaching sequence is λ11/10+(1−λ)567/500 minus the strictly positive r\[λ/10+(1−λ)101/5010\].

- [`CQL.Prominence.CapExample.baseline_welfare`](../../CQL/Prominence/CapExampleWelfare.lean#L62)
- [`CQL.Prominence.CapExample.population_welfare_limit`](../../CQL/Prominence/CapExampleWelfare.lean#L67)
- [`CQL.Prominence.CapExample.population_welfare_lt_baseline`](../../CQL/Prominence/CapExampleWelfare.lean#L85)
- [`CQL.Prominence.CapExample.fine_welfare`](../../CQL/Prominence/CapExampleWelfare.lean#L54)

### G.11.all-fine

Obligation · PDF 132 · TeX 8187–8188 · Proof 8191–8369

At λ=0 every policy earns 1/3000 and the least-frequency optimum is no prominence at every cap.

- [`CQL.Prominence.CapExample.fine_profit`](../../CQL/Prominence/CapExample.lean#L96)
- [`CQL.Prominence.CapExample.all_fine_selected`](../../CQL/Prominence/CapExampleSharpness.lean#L136)

## Lemma G.12

**Reduction of stationary prominence policies** · `G.12`

PDF 135 · TeX 8407–8429 · Proof 8430–8523

For every fixed mix and evaluation there is a two-state improvement preserving both moments, or a one-state improvement allowing frequency to vary. All-coarse two-state improvement can be simultaneous.

- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.preserved_of_moments`](../../CQL/Prominence/PolicyMoments.lean#L99)
- [`CQL.Prominence.all_coarse_simultaneous`](../../CQL/Prominence/PolicyReduction.lean#L42)
- [`CQL.Prominence.one_state_improvement`](../../CQL/Prominence/PolicyFibers.lean#L112)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.two-states

Obligation · PDF 135 · TeX 8409–8418 · Proof 8430–8523

With λ and the finite or limiting evaluation fixed, one replacement preserves T and U, randomizes in at most two states and weakly raises population profit.

- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.item1

Printed part · PDF 135 · TeX 8413–8423 · Proof 8430–8523

The two-state choice preserves the moments and the full coarse comparisons at every sensitivity. At λ=1 a single replacement also improves every profit evaluation.

- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.preserved_of_moments`](../../CQL/Prominence/PolicyMoments.lean#L99)
- [`CQL.Prominence.all_coarse_simultaneous`](../../CQL/Prominence/PolicyReduction.lean#L42)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.preservation

Obligation · PDF 135 · TeX 8419–8422 · Proof 8430–8523

Equality of moments preserves normalized, joint and sufficient drifts, all active coarse valuations, aggregate shares and welfare across finite and limiting evaluations.

- [`CQL.Prominence.preserved_of_moments`](../../CQL/Prominence/PolicyMoments.lean#L99)
- [`CQL.Prominence.two_state_improvement`](../../CQL/Prominence/PolicyReduction.lean#L25)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.simultaneous

Obligation · PDF 135 · TeX 8422–8423 · Proof 8430–8523

For λ=1 one two-state replacement works simultaneously for every finite sensitivity and the limiting evaluation.

- [`CQL.Prominence.all_coarse_simultaneous`](../../CQL/Prominence/PolicyReduction.lean#L42)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.item2

Printed part · PDF 135 · TeX 8424–8427 · Proof 8430–8523

With frequency free, the fixed-mix fixed-evaluation improvement needs at most one randomized state.

- [`CQL.Prominence.one_state_improvement`](../../CQL/Prominence/PolicyFibers.lean#L112)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.12.one-state

Obligation · PDF 135 · TeX 8424–8427 · Proof 8430–8523

At each specified mix and evaluation the new rule weakly increases profit and randomizes in at most one state. Its frequency may change.

- [`CQL.Prominence.one_state_improvement`](../../CQL/Prominence/PolicyFibers.lean#L112)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

## Extra.G.box

Argument step · PDF 135 · TeX 8430–8437

Every extreme point of a box fiber has at most rank(A) fractional coordinates, also for redundant rows. Lexicographic maximization supplies the required extreme maximizer.

- [`CQL.Prominence.fractionalCoordinates_card_le_rank`](../../CQL/Prominence/BoxExtremes.lean#L61)
- [`CQL.Prominence.exists_lexicographic_extreme`](../../CQL/Prominence/BoxExtremes.lean#L82)
- [`CQL.Prominence.exists_sparse_box_max`](../../CQL/Prominence/BoxExtremes.lean#L98)

## Extra.G.law

Support · PDF 136–137 · TeX 8525–8530

Equal policy moments preserve coarse feedback, mean fields and outcomes. Actual infinite reward, observation, valuation and joint path laws and a noise covariance differ at zero sensitivity. The same sparse replacement raises profit and changes fine and population welfare at coarse share 11/12 in the fixed-rule limit and at sufficiently large finite sensitivities. The preferred replacement can depend on both parameters, with the all-coarse simultaneous exception. The relaxed conclusion permits changes to frequency and welfare.

- [`CQL.Prominence.PolicyLaw.expected_feedback`](../../CQL/PolicyLaws/Application.lean#L28)
- [`CQL.Prominence.PolicyLaw.class_feedback`](../../CQL/PolicyLaws/Application.lean#L41)
- [`CQL.Prominence.PolicyLaw.example_with_laws`](../../CQL/PolicyLaws/Application.lean#L111)
- [`CQL.Prominence.PolicyLaw.realize`](../../CQL/PolicyLaws/Sampling.lean#L49)
- [`CQL.Prominence.PolicyLaw.moments`](../../CQL/PolicyLaws/Sampling.lean#L37)
- [`CQL.Prominence.PolicyLaw.state_probabilities`](../../CQL/PolicyLaws/States.lean#L34)
- [`CQL.Prominence.PolicyLaw.first_purchase`](../../CQL/PolicyLaws/States.lean#L82)
- [`CQL.Prominence.PolicyLaw.brand_statistic`](../../CQL/PolicyLaws/Statistics.lean#L29)
- [`CQL.Prominence.PolicyLaw.cylinder_probabilities`](../../CQL/PolicyLaws/Paths.lean#L69)
- [`CQL.Prominence.PolicyLaw.law_changes`](../../CQL/PolicyLaws/Application.lean#L54)
- [`CQL.Prominence.PolicyLaw.different_first_laws`](../../CQL/PolicyLaws/Application.lean#L68)
- [`CQL.Prominence.PolicyLaw.different_laws`](../../CQL/PolicyLaws/Application.lean#L85)
- [`CQL.Prominence.PolicyLaw.full_laws`](../../CQL/PolicyLaws/Application.lean#L98)
- [`CQL.Prominence.PolicyLaw.first_statistics`](../../CQL/PolicyLaws/Statistics.lean#L125)
- [`CQL.Prominence.PolicyLaw.covariance_change`](../../CQL/PolicyLaws/Statistics.lean#L117)
- [`CQL.Prominence.PolicyLaw.zero_differences`](../../CQL/PolicyLaws/Choices.lean#L77)
- [`CQL.Prominence.PolicyLaw.improves_limit_iff`](../../CQL/PolicyLaws/Choices.lean#L109)
- [`CQL.Prominence.PolicyLaw.must_vary`](../../CQL/PolicyLaws/Choices.lean#L124)
- [`CQL.Prominence.PolicyLaw.evaluation_limits`](../../CQL/PolicyLaws/Comparisons.lean#L29)
- [`CQL.Prominence.PolicyLaw.finite_comparisons`](../../CQL/PolicyLaws/Comparisons.lean#L45)
- [`CQL.Prominence.PolicyLaw.simultaneous`](../../CQL/PolicyLaws/Choices.lean#L135)
- [`CQL.Prominence.PolicyLaw.without_frequency`](../../CQL/PolicyLaws/Choices.lean#L143)

## Corollary G.13

**Randomization bounds for optimal policies** · `G.13`

PDF 137 · TeX 8532–8542 · Proof 8543–8569

Finite maxima, sparse attained optima and sparse approaching sequences have the claimed counts. All-fine needs at most one state and every positive coarse share admits a sharp capped example.

- [`CQL.Prominence.finite_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L153)
- [`CQL.Prominence.attained_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L140)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.fine_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L107)
- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.replace_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L48)

### G.13.existence

Obligation · PDF 137 · TeX 8534–8535 · Proof 8543–8569

For every fixed mix and finite β≥0 a global frequency-selected maximizer exists on the full cube or any closed cap.

- [`CQL.Prominence.finite_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L153)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.13.finite-sparsity

Obligation · PDF 137 · TeX 8535–8536 · Proof 8543–8569

A finite-sensitivity maximizer can be chosen with at most one randomized state when uncapped and at most two under any cap.

- [`CQL.Prominence.finite_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L153)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)

### G.13.limiting-sparsity

Obligation · PDF 137 · TeX 8536–8538 · Proof 8543–8569

At high sensitivity these bounds apply to every attained optimum by replacement and to sequences approaching the supremum even without attainment.

- [`CQL.Prominence.attained_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L140)
- [`CQL.Prominence.exists_sparse_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L61)
- [`CQL.Prominence.equilibriumBranch_isBranch`](../../CQL/Prominence/ValuationLimit.lean#L32)
- [`CQL.Prominence.replace_supremizing_sequence`](../../CQL/Prominence/SparseLimits.lean#L48)

### G.13.all-fine

Obligation · PDF 137 · TeX 8538–8539 · Proof 8543–8569

At zero coarse share a least-frequency maximizing rule exists with at most one randomized state under any cap at every evaluation.

- [`CQL.Prominence.fine_sparse_optimum`](../../CQL/Prominence/SparseOptima.lean#L107)

### G.13.sharpness

Obligation · PDF 137 · TeX 8539–8541 · Proof 8543–8569

For each λ&gt;0 the G.11 market has a strict loss under a one-state restriction, for example at cap 1/3.

- [`CQL.Prominence.CapExample.sharp_cap`](../../CQL/Prominence/CapExampleSharpness.lean#L78)
- [`CQL.Prominence.CapExample.population_gap_eq`](../../CQL/Prominence/CapExampleSharpness.lean#L125)

## Extra.G.cost

Context · PDF 137–138 · TeX 8571–8612

Every realized prominence incurs the charge, including rejection. For each fixed all-coarse uncapped rule, offer and net-profit averages converge almost surely at fixed finite sensitivity, then the net objective has the stated sensitivity limit. Lower frequency breaks net ties. The feasible domain, both frequency formulas and denominator positivity hold.

- [`CQL.Prominence.Physical.offered_promoted`](../../CQL/ProminencePaths/Calendar.lean#L29)
- [`CQL.Prominence.Physical.offered_competitive`](../../CQL/ProminencePaths/Calendar.lean#L32)
- [`CQL.Prominence.Physical.offer_mass`](../../CQL/ProminencePaths/Calendar.lean#L35)
- [`CQL.Prominence.Physical.charge_on_rejection`](../../CQL/ProminencePaths/Calendar.lean#L48)
- [`CQL.Prominence.Physical.offer_dates`](../../CQL/ProminencePaths/Calendar.lean#L54)
- [`CQL.Prominence.Physical.calendar`](../../CQL/ProminencePaths/Calendar.lean#L63)
- [`CQL.Prominence.Physical.evaluation`](../../CQL/ProminencePaths/Calendar.lean#L75)
- [`CQL.Prominence.Physical.costly`](../../CQL/ProminencePaths/Application.lean#L25)
- [`CQL.Prominence.Physical.tie_break`](../../CQL/ProminencePaths/Application.lean#L45)
- [`CQL.Prominence.Physical.domain`](../../CQL/ProminencePaths/Application.lean#L54)

## Lemma G.14

**Feasible sales and least prominence frequency** · `G.14`

PDF 138 · TeX 8614–8635 · Proof 8636–8703

The two-surplus polytope is exactly the sales closure. The sequence infimum has the two printed branches with exact and outside-boundary implementations.

- [`CQL.Prominence.closure_range_limitSales`](../../CQL/Prominence/SalesClosure.lean#L80)
- [`CQL.Prominence.least_frequency_eq_infimum`](../../CQL/Prominence/SalesClosure.lean#L120)
- [`CQL.Prominence.no_prominence_implementation`](../../CQL/Prominence/SalesImplementation.lean#L14)
- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)
- [`CQL.Prominence.outside_boundary_implementation`](../../CQL/Prominence/SalesClosure.lean#L21)
- [`CQL.Prominence.minimumFrequency_le_liminf`](../../CQL/Prominence/SalesClosure.lean#L109)
- [`CQL.Prominence.exists_least_frequency_sequence`](../../CQL/Prominence/SalesClosure.lean#L67)

### G.14.sales-closure

Obligation · PDF 138 · TeX 8616–8617 · Proof 8636–8703

The closure of actual limiting sales is precisely the unit box with L\_O≥0 and L\_C≤0.

- [`CQL.Prominence.closure_range_limitSales`](../../CQL/Prominence/SalesClosure.lean#L80)
- [`CQL.Prominence.limitSales_feasible_and_frequency`](../../CQL/Prominence/SalesFeasibility.lean#L65)

### G.14.least-frequency

Obligation · PDF 138 · TeX 8617–8624 · Proof 8636–8703

The infimum over all frequency liminfs equals mean sales below the competitor face and (mean−minimum)/(1−minimum) on it. A converging sequence realizes this bound.

- [`CQL.Prominence.least_frequency_eq_infimum`](../../CQL/Prominence/SalesClosure.lean#L120)
- [`CQL.Prominence.minimumFrequency_le_liminf`](../../CQL/Prominence/SalesClosure.lean#L109)
- [`CQL.Prominence.exists_least_frequency_sequence`](../../CQL/Prominence/SalesClosure.lean#L67)
- [`CQL.Prominence.minSale_lt_one`](../../CQL/Prominence/SalesDomain.lean#L82)

### G.14.implementation

Obligation · PDF 138 · TeX 8625–8632 · Proof 8636–8703

Zero sales use no promotion. With positive outside surplus the rule (d\_i−q)/(1−q) implements d at minimum frequency, using q=0 below the competitor face and min d on it.

- [`CQL.Prominence.no_prominence_implementation`](../../CQL/Prominence/SalesImplementation.lean#L14)
- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)

### G.14.boundary

Obligation · PDF 138 · TeX 8633–8634 · Proof 8636–8703

For nonzero sales on L\_O=0 the approximating rules have promoted means strictly between μ\_O and μ\_C throughout, and frequency tends to the minimum.

- [`CQL.Prominence.outside_boundary_implementation`](../../CQL/Prominence/SalesClosure.lean#L21)

## Proposition G.15

**Optimal costly stationary prominence** · `G.15`

PDF 139 · TeX 8707–8722 · Proof 8723–8802

At every nonnegative promotion cost the closed sales program gives the supremum, positive attainment criterion, exact implementations, zero case and one-state sparsity.

- [`CQL.Prominence.costValue_isGreatest`](../../CQL/Prominence/CostValue.lean#L71)
- [`CQL.Prominence.positive_costValue_attained_iff`](../../CQL/Prominence/CostAttainment.lean#L79)
- [`CQL.Prominence.optimal_allocation_implementation`](../../CQL/Prominence/CostValue.lean#L94)
- [`CQL.Prominence.zero_rule_optimal_at_zero_value`](../../CQL/Prominence/CostValue.lean#L88)
- [`CQL.Prominence.sparse_cost_optimum`](../../CQL/Prominence/CostSparse.lean#L39)
- [`CQL.Prominence.exists_sparse_cost_sequence`](../../CQL/Prominence/CostSparse.lean#L62)
- [`CQL.Prominence.lowerSemicontinuousOn_minimumFrequency`](../../CQL/Prominence/SalesClosure.lean#L88)
- [`CQL.Prominence.exists_allocationNet_sequence`](../../CQL/Prominence/CostValue.lean#L49)

### G.15.value

Obligation · PDF 139 · TeX 8709–8714 · Proof 8723–8802

For m\_i≥0 and c≥0 the fixed-rule net supremum is the maximum of M(d)−cT\_min(d) on the feasible sales closure.

- [`CQL.Prominence.costValue_isGreatest`](../../CQL/Prominence/CostValue.lean#L71)
- [`CQL.Prominence.lowerSemicontinuousOn_minimumFrequency`](../../CQL/Prominence/SalesClosure.lean#L88)
- [`CQL.Prominence.exists_allocationNet_sequence`](../../CQL/Prominence/CostValue.lean#L49)

### G.15.attainment

Obligation · PDF 139 · TeX 8715–8716 · Proof 8723–8802

For V\_c&gt;0 a maximizing stationary rule exists iff some maximizing sales allocation has L\_O&gt;0.

- [`CQL.Prominence.positive_costValue_attained_iff`](../../CQL/Prominence/CostAttainment.lean#L79)
- [`CQL.Prominence.optimal_rule_positive_surplus`](../../CQL/Prominence/CostAttainment.lean#L35)

### G.15.implementation

Obligation · PDF 139 · TeX 8716–8718 · Proof 8723–8802

Every maximizing allocation with positive outside surplus has an exact rule with the printed q formula, minimum frequency and net profit V\_c.

- [`CQL.Prominence.optimal_allocation_implementation`](../../CQL/Prominence/CostValue.lean#L94)

### G.15.zero

Obligation · PDF 139 · TeX 8718–8719 · Proof 8723–8802

At zero supremum no promotion is a least-frequency global maximizer.

- [`CQL.Prominence.zero_rule_optimal_at_zero_value`](../../CQL/Prominence/CostValue.lean#L88)

### G.15.sparsity

Obligation · PDF 139 · TeX 8719–8721 · Proof 8723–8802

A sparse optimizer with no larger frequency exists whenever the value is attained. Otherwise a sequence with at most one randomized state per rule approaches it.

- [`CQL.Prominence.sparse_cost_optimum`](../../CQL/Prominence/CostSparse.lean#L39)
- [`CQL.Prominence.exists_sparse_cost_sequence`](../../CQL/Prominence/CostSparse.lean#L62)
- [`CQL.Prominence.replace_cost_supremizing_sequence`](../../CQL/Prominence/CostSparse.lean#L54)
- [`CQL.Prominence.sparse_selected_cost_optimum`](../../CQL/Prominence/CostSparse.lean#L46)

## Extra.G.mixed

Support · PDF 140 · TeX 8804–8822

The nonzero competitor face uses q=min d. Two-level sales with q&gt;0 have deterministic least-frequency implementation, optimal at a maximizing allocation. Any rule sustaining μ\_C has zero outside share and welfare μ\_C.

- [`CQL.Prominence.positive_surplus_implementation`](../../CQL/Prominence/SalesImplementation.lean#L111)
- [`CQL.Prominence.optimal_allocation_implementation`](../../CQL/Prominence/CostValue.lean#L94)
- [`CQL.Prominence.mixed_sales_competitor_surplus`](../../CQL/Prominence/CostAttainment.lean#L16)
- [`CQL.Prominence.surplus_rule`](../../CQL/Prominence/SalesDomain.lean#L45)
- [`CQL.Prominence.outside_surplus_eq`](../../CQL/Prominence/SalesDomain.lean#L62)
- [`CQL.Prominence.netProfit_le_costValue`](../../CQL/Prominence/CostValue.lean#L62)

## Proposition G.16

**The exact cost range for high-only prominence** · `G.16`

PDF 140 · TeX 8827–8843 · Proof 8844–8937

In the specified two-state market the interval \[4/9,8/9\] is necessary and sufficient for high-only optimality, with uniqueness at both endpoints and the exact comparison limits.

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

### G.16.interval

Obligation · PDF 140 · TeX 8829–8837 · Proof 8844–8937

For c≥0 high-only maximizes net profit on the whole cube iff 4/9≤c≤8/9. Every maximizer in that interval is high-only.

- [`CQL.Prominence.CostExample.optimal_iff`](../../CQL/Prominence/CostExampleOptimum.lean#L148)
- [`CQL.Prominence.CostExample.unique_optimizer`](../../CQL/Prominence/CostExampleOptimum.lean#L71)
- [`CQL.Prominence.CostExample.optimum_value`](../../CQL/Prominence/CostExampleOptimum.lean#L43)

### G.16.outcomes

Obligation · PDF 140 · TeX 8837–8838 · Proof 8844–8937

High-only sells (1,1/3), with competitive purchase rate 1/3, net profit 2/3−c/2 and welfare 3.

- [`CQL.Prominence.CostExample.high_sales`](../../CQL/Prominence/CostExample.lean#L85)
- [`CQL.Prominence.CostExample.high_rates`](../../CQL/Prominence/CostExample.lean#L82)
- [`CQL.Prominence.CostExample.high_net`](../../CQL/Prominence/CostExample.lean#L92)
- [`CQL.Prominence.CostExample.high_welfare`](../../CQL/Prominence/CostExample.lean#L95)
- [`CQL.Prominence.CostExample.high_frequency`](../../CQL/Prominence/CostExample.lean#L90)

### G.16.same-sales

Obligation · PDF 140 · TeX 8839–8840 · Proof 8844–8937

At c=2/3 high-only earns 1/3. The rule (1,1/3) gives identical sales but frequency 2/3 and net profit 2/9.

- [`CQL.Prominence.CostExample.same_sales_rule`](../../CQL/Prominence/CostExample.lean#L102)
- [`CQL.Prominence.CostExample.high_net`](../../CQL/Prominence/CostExample.lean#L92)
- [`CQL.Prominence.CostExample.high_frequency`](../../CQL/Prominence/CostExample.lean#L90)

### G.16.costless-limit

Obligation · PDF 140 · TeX 8840–8842 · Proof 8844–8937

As t tends to 3/5 from below, (1,t) approaches the costless value 4/5. At c=2/3 its net profit tends to 4/15 and welfare to 13/5.

- [`CQL.Prominence.CostExample.costless_approach`](../../CQL/Prominence/CostExampleLimits.lean#L42)
- [`CQL.Prominence.CostExample.costless_value`](../../CQL/Prominence/CostExampleLimits.lean#L16)

## Proposition G.17

**High-only prominence with three states** · `G.17`

PDF 142 · TeX 8946–8966 · Proof 8976–9058

Under (G.1) and (G.11) with equal positive margins, high-only uniquely maximizes limiting net profit throughout the sufficient closed interval with (G.59) outcomes. Every cost above its upper endpoint admits a strict improvement.

- [`CQL.Prominence.ThreeCost.rate_range`](../../CQL/Prominence/ThreeCostCurve.lean#L18)
- [`CQL.Prominence.ThreeCost.unique_high`](../../CQL/Prominence/ThreeCostOptimum.lean#L85)
- [`CQL.Prominence.ThreeCost.high_outcomes`](../../CQL/Prominence/ThreeCostOptimum.lean#L73)
- [`CQL.Prominence.ThreeCost.above_upper`](../../CQL/Prominence/ThreeCostOptimum.lean#L112)

### G.17.rate

Obligation · PDF 142 · TeX 8948–8951 · Proof 8976–9058

The physical rate in (G.12) lies strictly between zero and one half, including equality in the top-pair mean restriction.

- [`CQL.Prominence.ThreeCost.rate_range`](../../CQL/Prominence/ThreeCostCurve.lean#L18)

### G.17.interval

Obligation · PDF 142 · TeX 8951–8957 · Proof 8976–9058

Every other stationary rule in the closed cube gives strictly lower net profit at every m≤c≤m(1−q₃)(1+2q₃). The frequency tie-break is unnecessary.

- [`CQL.Prominence.ThreeCost.unique_high`](../../CQL/Prominence/ThreeCostOptimum.lean#L85)

### G.17.outcomes

Obligation · PDF 142 · TeX 8958–8964 · Proof 8976–9058

High-only gives sales (1,q₃,q₃), brand valuation and welfare μ\_C, and net profit \[m(1+2q₃)−c\]/3, including both endpoints.

- [`CQL.Prominence.ThreeCost.high_outcomes`](../../CQL/Prominence/ThreeCostOptimum.lean#L73)

### G.17.above-cutoff

Obligation · PDF 142 · TeX 8965 · Proof 8976–9058

For every c&gt;m(1−q₃)(1+2q₃), some (x,0,0) with 0&lt;x&lt;1 strictly improves on high-only. No necessity is inferred below m.

- [`CQL.Prominence.ThreeCost.above_upper`](../../CQL/Prominence/ThreeCostOptimum.lean#L112)

## Extra.G.third

Support · PDF 142 · TeX 8968–8974

The interval has length mq₃(1−2q₃)&gt;0 and includes c=m, where optimal net profit is 2mq₃/3&gt;0. The costless deterministic optimum is uniquely high-and-medium.

- [`CQL.Prominence.ThreeCost.equal_margin_comparison`](../../CQL/Prominence/ThreeCostOptimum.lean#L121)
- [`CQL.Prominence.ThreeCost.rate_range`](../../CQL/Prominence/ThreeCostCurve.lean#L18)
- [`CQL.Prominence.ThreeCost.unique_high`](../../CQL/Prominence/ThreeCostOptimum.lean#L85)

## Extra.G.experience

Support · PDF 144 · TeX 9060–9073

At equal pre-update valuations and brand count, a larger observed brand reward gives the exact positive difference and unchanged rivals. For each fixed next product and either menu the brand probability rises weakly, strictly exactly at positive finite sensitivity. The comparison concerns the next choice under pooling.

- [`CQL.Experience.step`](../../CQL/ProminencePaths/Experience.lean#L22)
- [`CQL.Experience.response`](../../CQL/ProminencePaths/Experience.lean#L55)
- [`CQL.Prominence.Physical.both_menus`](../../CQL/ProminencePaths/Brand.lean#L28)
- [`CQL.Prominence.Physical.brand_response`](../../CQL/ProminencePaths/Brand.lean#L41)
