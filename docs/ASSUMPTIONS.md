# Assumptions and scope

The [model](MODEL.md) distinguishes a finite decision tree from the random experiment that generates observations. The [theorem index](THEOREMS.md) records the scope of each claim in the 24 December 2026 manuscript.

## Baseline experiment

- **Menus and payoffs.** A fixed partition groups a finite set of alternatives. Nonempty physical menus are independent draws from a fixed distribution. Each alternative has a stationary real reward law. Potential rewards are independent across dates and alternatives and independent of the menu sequence. The laws have the stated means and a common finite bound on their second moments. Realized rewards may be negative or unbounded. See [`RewardMoments`](../CQL/Probability/ObjectiveSampling.lean#L50-L57).
- **Information.** Conditional on the [full physical history](../CQL/Probability/ObjectiveSampling.lean#L142-L150) of menus, choices, implemented alternatives and realized rewards, the next menu has its fixed law. Given that history and the current physical menu, class choice follows logit using only the observed history and the class menu. Given these data and the chosen class, a fixed kernel selects the alternative. Each current potential reward is independent of the information accumulated through implementation. [`ObjectiveSampling`](../CQL/Probability/ObjectiveSampling.lean#L155-L175) specifies these laws. [`StandingModel.realization`](../CQL/StandingModel/Standing.lean#L25) constructs a process with these laws.
- **Initial conditions.** Initial scores are arbitrary finite real numbers. [Prior weights](../CQL/Core/Recursion.lean#L19) are strictly positive reals. Only [classes of positive availability](../CQL/Core/ObjectiveReduction.lean#L22-L33) enter the reduced state and the [frequency denominator](../CQL/Probability/PersistentSampling.lean#L90-L97). Valuation boundedness along almost every path and infinitely many visits to each retained class are [conclusions](../CQL/StandingModel/Standing.lean#L49-L60).
- **Deterministic analysis.** A [reduced tree](../CQL/Core/ReducedTree.lean#L23-L68) specifies the finite support, positive menu probabilities summing to one and real payoffs on available pairs. It suffices for the equilibrium equations. The [joint state](../CQL/Core/Dynamics.lean#L34-L46) has unrestricted real valuations and a strictly positive frequency vector summing to one. Frequency variations sum to zero.

## Why condition on the physical menu?

Consider two equally likely menus, $\{a_+,b\}$ and $\{a_-,b\}$. Both offer classes $A$ and $B$. Suppose the two representatives of $A$ pay $+1$ and $-1$. At zero sensitivity, logit gives $A$ probability one half in each physical menu. Its conditional mean reward is zero. A rule choosing $A$ exactly when $a_+$ is present would also give it probability one half given the class menu alone, yet every observed reward for $A$ would be $+1$. The physical conditioning requirement excludes that rule.

## Quantifiers that affect interpretation

**Sensitivity.** Each learning experiment fixes a finite $\beta\geq 0$, including zero. A [limiting smooth valuation equilibrium](../CQL/Core/Equilibrium.lean#L101) is a limit of SVE valuations along a sequence $\beta_n\to\infty$ for one tree. A [valuation equilibrium](../CQL/Core/Equilibrium.lean#L39-L51) allows mixing among menu maximizers and requires conditional payoff consistency for classes selected with positive probability. Sensitivity varies across experiments. The within-run choice rule keeps it constant.

**Genericity.** Theorem 1(i) and (ii) concern every reduced tree. In part (iii), for each fixed positive menu distribution on a fixed support, the generic set of incidence payoffs is residual and its complement has Lebesgue measure zero. See [`CQL.FoldIndex.main_theorem_one`](../CQL/FoldIndex/Main.lean#L67).

**Singleton menus.** [Assumption 3.1](../CQL/Equilibrium/HighSingleton.lean#L19-L25) requires at least two classes, a connected co-occurrence graph and positive probability for each singleton. [Assumption 3.2](../CQL/Equilibrium/SingletonMassGap.lean#L15-L19) requires full support on nonempty class menus, equal singleton probabilities and menu probabilities weakly increasing under inclusion. These restrictions apply where invoked. For instance, [Theorem 5](../CQL/Dynamics/HighShift.lean#L44) uses Assumption 3.1 and takes a sufficiently large common increase in singleton payoffs before varying sensitivity.

**Applications.** Appendix G fixes a stationary prominence rule, takes the [long-run limit](../CQL/Prominence/PhysicalStateSales.lean#L85) at fixed finite sensitivity and then studies the [high-sensitivity limit](../CQL/Prominence/FixedRuleLimits.lean#L112). Appendix H’s [Bayesian model](../CQL/Bayesian/PooledModel.lean#L20-L26) uses finite outcomes, positive singleton probabilities and strictly positive subjective menu probabilities. Its argmax learning results specify additional conditions on priors and choice, including the concentration hypotheses of Proposition H.1(ii) and (iii).

## How to read the Lean hypotheses

[`CQL`](../CQL.lean) is the main import. [`CQLConditional`](../CQLConditional.lean) groups supplementary implications requiring explicit mathematical inputs. For example, [`localStabilityCorrespondence`](../CQL/Conditional/LocalStability.lean#L35-L45) takes two linearization hypotheses. The user must supply both to apply this declaration. Elsewhere, proofs specialized to this model establish the needed applications without establishing the corresponding external theorems in full generality.

The formalization concerns the stationary bandit setting and the manuscript’s stated extensions. The communicating Markov decision process discussed in the conclusion lies outside its scope.
