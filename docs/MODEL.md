# Coarse Q-learning

How can a learner face stationary rewards yet repeatedly revise a category’s value? Consider a brand that appears alone in some menus and alongside a competitor in others. With positive sensitivity, a higher valuation raises the chance of selecting the brand when the competitor is present. It leaves the choice in a singleton menu unchanged. If different products represent the brand in the two menus, the composition of the learner’s observations changes.

This is the feedback studied by Philippe Jehiel and Aviman Satpathy in *Learning to Choose with Categories: Theory and an Application to Algorithmic Prominence*. References below follow the 24 December 2026 manuscript.

## Choices and observations

Each alternative in a finite set has a fixed similarity class. A physical menu $\psi$ induces a set $\omega$ of available classes. The learner keeps one real valuation $v_s$ per class. For fixed sensitivity $\beta\geq 0$, the [logit rule](../CQL/Core/Logit.lean#L31) assigns zero probability to absent classes and, for $s\in\omega$, assigns probability

$$
\sigma_\omega^s(v)=\frac{\exp(\beta v_s)}{\sum_{j\in\omega}\exp(\beta v_j)}.
$$

A [fixed rule](../CQL/Core/ObjectiveMenu.lean#L34) draws an available alternative within the chosen class, uniformly in the baseline specification. The learner observes the class menu, the chosen class $s_k$ and its reward $r_k$. Only the chosen valuation changes. With $N_k(s)$ visits **before** period $k$ and initial weight $\kappa_s>0$, the [harmonic update](../CQL/Core/Recursion.lean#L33-L46) is

$$
v_{k+1,s}=v_{k,s}+
\frac{\mathbf{1}_{s_k=s}}{\kappa_s+N_k(s)+1}
\bigl(r_k-v_{k,s}\bigr).
$$

Thus every observed reward for a class has equal weight in its [current average](../CQL/Core/HarmonicIdentities.lean#L91). The initial valuation has the weight of $\kappa_s$ observations.

## The reduced decision tree

Retain the classes that occur with positive probability. Group physical menus by their class menu. The [reduced tree](../CQL/Core/ObjectiveReduction.lean#L147) records the probability $p(\omega)$ of each supported class menu and the mean reward $\pi_s(\omega)$ from choosing $s$ there. A mean can vary across menus because the available representatives vary.

For each retained class the [selection probability and conditional mean](../CQL/Core/Assessment.lean#L43-L64) are

$$
\Lambda_s(v)=\sum_{\omega\ni s}p(\omega)\sigma_\omega^s(v),
\qquad
g_s(v)=\frac{\sum_{\omega\ni s}p(\omega)\sigma_\omega^s(v)\pi_s(\omega)}{\Lambda_s(v)}.
$$

At every finite sensitivity, $\Lambda_s(v)>0$. The reduction preserves [selection probabilities](../CQL/Core/Reduction.lean#L124), [conditional means](../CQL/Core/Reduction.lean#L161) and the [joint mean field](../CQL/Core/Reduction.lean#L174). The stochastic analysis also accounts for the [conditional law of the observed reward](../CQL/StandingModel/Standing.lean#L39-L47).

## Equilibrium and learning

In Definition 1, a **smooth valuation equilibrium** (SVE) pairs the logit profile with a fixed point $v=g(v)$. Lean uses [`CQL.IsSVEPair` and `CQL.IsSVE`](../CQL/Core/Equilibrium.lean#L54-L61). Each equilibrium valuation [determines a unique profile](../CQL/Core/Equilibrium.lean#L77).

Past observations affect the speed of learning. Let $x_{k,s}=(\kappa_s+N_k(s))/(\chi+k)$, where $\chi$ sums the initial weights of the retained classes. In learning time, the [joint dynamics](../CQL/Core/Dynamics.lean#L90) are

$$
\dot v_s=\frac{\Lambda_s(v)}{x_s}\bigl(g_s(v)-v_s\bigr),
\qquad
\dot x_s=\Lambda_s(v)-x_s.
$$

The [stationary states](../CQL/Core/Dynamics.lean#L122) are exactly $(v,\Lambda(v))$ for SVE valuations $v$. The equivalent [sufficient statistics](../CQL/Dynamics/SufficientCoordinates.lean#L114-L138) use $(x,y)$ with $y_s=x_s v_s$. The [normalized dynamics](../CQL/Core/Dynamics.lean#L79) use $\dot v=g(v)-v$ and have their own stability results.

[Proposition 1](../CQL/Probability/JointLimitSet.lean#L37) connects the discrete process to the joint dynamics. Almost surely, its affine interpolation tracks the flow on each fixed finite window of learning time as the starting time tends to infinity. Theorem E.1 illustrates why this conclusion allows persistent cycling even with a unique smooth valuation equilibrium.

The distinction also matters for welfare. [Proposition 5](../CQL/Welfare/WithoutConvergence.lean#L73) bounds the limsup of realized average reward almost surely by the best expected reward attainable with a [single ranking of the classes](../CQL/Welfare/RankingOracle.lean#L120), even when valuations fail to converge.

See the [assumptions](ASSUMPTIONS.md) and [theorem index](THEOREMS.md) for individual results.
