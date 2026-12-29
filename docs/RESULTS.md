# Selected results

The three examples below use the notation of the [model](MODEL.md) and its [standing assumptions](ASSUMPTIONS.md). The [theorem index](THEOREMS.md) gives the complete correspondence with the 24 December 2026 manuscript.

## Theorem 4 · Corrective feedback

For fixed finite $\beta\geq 0$, let $K$ be the [product of class payoff intervals](../CQL/Core/Assessment.lean#L131-L152) and $w_s^v(\omega)=p(\omega)\sigma_\omega^s(v)/\Lambda_s(v)$ the menu weights conditional on choosing $s$. The [covariance condition](../CQL/Dynamics/CorrectiveAssessment.lean#L29) requires that for every $v\in K$ and every ordered pair $s\ne r$,

$$
\operatorname{Cov}_{w_s^v}\!\left(\pi_s(\omega),\sigma_\omega^r(v)\right)\leq 0.
$$

[`CQL.CovarianceOnBox.mainTheorem4`](../CQL/Dynamics/CorrectiveFeedback.lean#L86) gives a unique smooth valuation equilibrium $v^\ast$. The joint equilibrium $(v^\ast,\Lambda(v^\ast))$ is globally asymptotically stable from all finite initial valuations and interior frequency vectors. Under the sampling and moment assumptions, [Theorem D.2](../CQL/Probability/CorrectiveConvergence.lean#L26) also gives almost-sure convergence of harmonic learning.

## Theorem E.1 · Cycling with a unique smooth valuation equilibrium

Consider the [three equally likely menus](../CQL/Examples/Cycling.lean#L47-L60) below. Entries give conditional mean payoffs. A blank indicates an absent class.

| Menu | A | B | C |
|---|---:|---:|---:|
| A, B | 0 | 1 | |
| B, C | | −1 | 3/2 |
| C | | | −3/4 |

For every finite $\beta\geq 0$, [`CQL.Capture.exact_construction`](../CQL/CycleCapture/Example.lean#L63) gives a unique smooth valuation equilibrium with valuations $(0,0,0)$ and frequencies $(1/6,1/3,1/2)$. For each fixed $\beta>8$, from any finite initial valuations and positive prior counts, the [stochastic limit set](../CQL/StochasticCycle/Centered.lean#L24) in sufficient statistics is almost surely a single nonconstant periodic orbit of the mean field. The orbit may depend on the sample path. Almost surely, [neither the valuation vector nor the full logit choice profile converges](../CQL/Examples/RobustObservation.lean#L114-L121). The [singleton menu](../CQL/Examples/Cycling.lean#L88-L91) still gives class C probability one. For $\beta$ sufficiently close to 8 from above, the attracting Hopf cycle has [positive probability of selection](../CQL/CycleCapture/Example.lean#L42).

## Proposition G.17 · Promoting only the high state

Consumers pool the brand’s products in one class. The [competitor and outside option](../CQL/Prominence/PhysicalMarket.lean#L17-L26) each have a separate class. Product states are independent, uniform draws from three possibilities with common margin $m>0$. The platform earns [no commission on competitor sales](../CQL/Prominence/PhysicalOutcomes.lean#L54). Promotion removes the competitor and costs $c$ per occurrence, regardless of purchase. There is no cap on promotion frequency.

For each stationary rule, take the [long-run limit at fixed finite sensitivity](../CQL/Prominence/PhysicalStateSales.lean#L85-L99), then let [sensitivity tend to infinity](../CQL/Prominence/FixedRuleLimits.lean#L81-L84). Under [the market assumptions](../CQL/Prominence/Market.lean#L28-L38) and [the three-state restrictions](../CQL/Prominence/DeterministicRules.lean#L89-L101),

$$
\bar\mu<\mu_O,\qquad
\mu_h>\mu_C>\mu_m>\mu_O>\mu_\ell,\qquad
(\mu_h+\mu_m)/2\leq\mu_C,
$$

where $\bar\mu$ is the mean product payoff, $\mu_O$ the outside payoff and $\mu_C$ the competitor payoff. Write $q_3=(\mu_h-\mu_C)/(2\mu_C-\mu_m-\mu_\ell)$. Then $0<q_3<1/2$ by [`rate_range`](../CQL/Prominence/ThreeCostCurve.lean#L18).

For $m\leq c\leq m(1-q_3)(1+2q_3)$, [`CQL.Prominence.ThreeCost.unique_high`](../CQL/Prominence/ThreeCostOptimum.lean#L85) gives $(1,0,0)$ as the unique maximizer of [limiting net profit](../CQL/Prominence/CostValue.lean#L17) among all stationary rules in $[0,1]^3$. The [sales probabilities conditional on product state](../CQL/Prominence/ThreeCostOptimum.lean#L73) are $(1,q_3,q_3)$. Above the upper endpoint, [a lower probability of high-state promotion strictly improves profit](../CQL/Prominence/ThreeCostOptimum.lean#L112). The upper threshold is sharp. The proposition gives a sufficient lower bound.
