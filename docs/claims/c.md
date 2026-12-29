# Appendix C

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

6 named statements · 38 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Theorem C.1](#theorem-c1) · [Lemma C.2](#lemma-c2) · [Corollary C.3](#corollary-c3) · [Corollary C.4](#corollary-c4) · [Lemma C.5](#lemma-c5) · [Lemma C.6](#lemma-c6)

## Setup.C

Context · PDF 70–71 · TeX 3506–3518

For every vector of witnesses on supported competitive incidences, R = bΛ + d and g = b + d/Λ hold coordinatewise at all finite sensitivities. The singleton mass is zero when absent and a class appearing only alone permits arbitrary b.

- [`CQL.Regularity.benchmark_iff`](../../CQL/Equilibrium/Benchmark.lean#L22)
- [`CQL.Regularity.premium`](../../CQL/Equilibrium/Benchmark.lean#L30)
- [`CQL.Regularity.reward_identity`](../../CQL/Equilibrium/Benchmark.lean#L41)
- [`CQL.Regularity.assessment_identity`](../../CQL/Equilibrium/Benchmark.lean#L63)

## Theorem C.1

**Constant competitive-menu payoffs** · `C.1`

PDF 71 · TeX 3520–3530 · Proof 3531–3634

For every benchmark tree and finite nonnegative sensitivity both forward systems converge pointwise and the harmonic pair converges almost surely. Weakly nonnegative singleton premia also imply existence and uniqueness of the SVE.

- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.Competitive.normalized_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L32)
- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)
- [`CQL.Regularity.unique_nonnegative`](../../CQL/Equilibrium/BenchmarkUniqueness.lean#L55)

### C.1.normalized-convergence

Obligation · PDF 71 · TeX 3522–3523 · Proof 3531–3634

Each normalized chain set under (8) collapses to one fixed point, so every normalized trajectory from a finite start has an SVE limit. No sign or regularity restriction enters.

- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.Competitive.normalized_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L22)
- [`CQL.Competitive.normalized_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L32)

### C.1.joint-convergence

Obligation · PDF 71 · TeX 3523–3525 · Proof 3531–3634

Under (8) every interior joint start is covered, with convergence of valuations to a fixed point and of frequencies to its actual propensities for all signs of the premia.

- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.Competitive.joint_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L27)
- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)

### C.1.harmonic-convergence

Obligation · PDF 71 · TeX 3526–3528 · Proof 3531–3634

Under (8) the physical learning recursion with arbitrary finite initial values and positive priors converges almost surely in both retained coordinates at every fixed sensitivity. The limiting equilibrium may depend on the path.

- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)

### C.1.uniqueness

Obligation · PDF 71 · TeX 3529 · Proof 3531–3634

For every reduced tree, every admissible choice of competitive baselines and every finite β ≥ 0, nonnegativity of each mass-weighted singleton premium implies existence and uniqueness of the SVE. A missing singleton has zero premium.

- [`CQL.Regularity.benchmark_iff`](../../CQL/Equilibrium/Benchmark.lean#L22)
- [`CQL.Regularity.premium`](../../CQL/Equilibrium/Benchmark.lean#L30)
- [`CQL.Regularity.assessment_identity`](../../CQL/Equilibrium/Benchmark.lean#L63)
- [`CQL.Regularity.unique_nonnegative`](../../CQL/Equilibrium/BenchmarkUniqueness.lean#L55)

## Extra.C.potential

Argument step · PDF 71 · TeX 3531–3569

For positive sensitivity the normalized potential has the stated variance derivative. Zero variance gives drift F constant on each co-occurrence component, an unchanged policy at the assessment, and an exact exponential orbit. On any compact set invariant with equality this forces equilibrium. Zero sensitivity is covered separately.

- [`CQL.Competitive.derivative_potential`](../../CQL/Dynamics/CompetitivePotential.lean#L89)
- [`CQL.Competitive.pairing_shift`](../../CQL/Dynamics/CompetitivePotential.lean#L110)
- [`CQL.Competitive.flux_eq`](../../CQL/Dynamics/CompetitiveVariance.lean#L49)
- [`CQL.Competitive.normalized_derivative`](../../CQL/Dynamics/CompetitiveNormalized.lean#L49)
- [`CQL.Competitive.variance_nonneg`](../../CQL/Dynamics/CompetitiveVariance.lean#L66)
- [`CQL.Competitive.drift_component`](../../CQL/Dynamics/CompetitiveInvariant.lean#L26)
- [`CQL.Competitive.zero_rate_policy`](../../CQL/Dynamics/CompetitiveNormalized.lean#L85)
- [`CQL.Competitive.zero_rate_equilibrium`](../../CQL/Dynamics/CompetitiveNormalized.lean#L92)
- [`CQL.Competitive.zeroLine_derivative`](../../CQL/Dynamics/CompetitiveInvariant.lean#L54)
- [`CQL.Competitive.zeroLine_preimage`](../../CQL/Dynamics/CompetitiveInvariant.lean#L67)
- [`CQL.Competitive.equilibrium_of_invariance`](../../CQL/Dynamics/CompetitiveInvariant.lean#L89)
- [`CQL.Regularity.regular_zero`](../../CQL/Equilibrium/RegularFibers.lean#L22)
- [`CQL.Competitive.regular_convergent`](../../CQL/Dynamics/CompetitiveConvergence.lean#L42)

## Extra.C.joint

Argument step · PDF 71–72 · TeX 3571–3634

The complete history on the actual joint chain set supplies the auxiliary profile, sufficient statistics and strict entropy identity at positive sensitivity. Chain collapse and the physical transfer include zero separately. This route bypasses finite-date tracking of an extra profile.

- [`CQL.Competitive.history_pos`](../../CQL/Dynamics/CompetitiveHistory.lean#L41)
- [`CQL.Competitive.history_sum`](../../CQL/Dynamics/CompetitiveHistory.lean#L51)
- [`CQL.Competitive.history_rate`](../../CQL/Dynamics/CompetitiveHistory.lean#L47)
- [`CQL.Competitive.history_total`](../../CQL/Dynamics/CompetitiveHistory.lean#L65)
- [`CQL.Competitive.excess_identity`](../../CQL/Dynamics/CompetitiveHistory.lean#L81)
- [`CQL.Competitive.history_derivative`](../../CQL/Dynamics/CompetitiveDivergence.lean#L64)
- [`CQL.Competitive.historyRate_nonneg`](../../CQL/Dynamics/CompetitiveDivergence.lean#L73)
- [`CQL.Competitive.history_eq_policy`](../../CQL/Dynamics/CompetitiveDivergence.lean#L78)
- [`CQL.Competitive.joint_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L27)
- [`CQL.Competitive.joint_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L37)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)

## Setup.C.trapping

Context · PDF 72 · TeX 3636–3644

One compact positively invariant set in coordinates on the finite-dimensional affine phase space. Interior and derivatives use those coordinates. The physical frequency tangent has sum zero.

- [`CQL.Persistence.Forward`](../../CQL/Math/CompactSemiflow.lean#L26)
- [`CQL.Persistence.Solution`](../../CQL/Math/CompactSemiflow.lean#L22)
- [`CQL.exists_unique_forward_of_compact`](../../CQL/Math/CompactContinuation.lean#L131)
- [`CQL.Persistence.persistence`](../../CQL/Math/UniformPersistence.lean#L35)
- [`CQL.fderiv_relativeJointDrift`](../../CQL/Dynamics/RelativeJointDynamics.lean#L92)
- [`CQL.jointTangentJacobian_stable_count`](../../CQL/Equilibrium/HyperbolicDimensions.lean#L27)

## Lemma C.2

**Persistence of a finite hyperbolic recurrent set** · `C.2`

PDF 72 · TeX 3646–3656 · Proof 3657–3700

For fields tending in C¹ on compact subsets of a common open neighborhood, one eventual parameter set gives all and only the continuations of a finite hyperbolic interior recurrent locus, their dimensions and convergence of every solution in the same compact trap.

- [`CQL.Persistence.persistence`](../../CQL/Math/UniformPersistence.lean#L35)
- [`CQL.Persistence.Forward`](../../CQL/Math/CompactSemiflow.lean#L26)
- [`CQL.Persistence.recurrent`](../../CQL/Math/CompactConvergence.lean#L24)
- [`CQL.Persistence.ContinuedAt`](../../CQL/Math/UniformPersistence.lean#L25)

### C.2.recurrent-set

Obligation · PDF 72 · TeX 3648–3654 · Proof 3657–3700

Every old recurrent equilibrium has a branch tending to it, locally unique in a disjoint interior region. The hyperbolic branches are injective and exhaust the perturbed recurrent locus defined by nonempty return chains in the trap.

- [`CQL.Persistence.persistence`](../../CQL/Math/UniformPersistence.lean#L35)
- [`CQL.Persistence.upper_recurrence`](../../CQL/Math/UpperRecurrence.lean#L21)
- [`CQL.Persistence.continued_zero`](../../CQL/Math/ContinuedZero.lean#L59)
- [`CQL.Persistence.Forward.locate`](../../CQL/Math/LocateRecurrent.lean#L27)
- [`CQL.ChainRecurrentIn`](../../CQL/Math/ChainSubdivision.lean#L31)
- [`CQL.Isolation.isolation`](../../CQL/Math/UniformIsolation.lean#L46)

### C.2.point-convergence

Obligation · PDF 72 · TeX 3654–3655 · Proof 3657–3700

Every forward integral curve in the region converges to one of these continuations, with the label allowed to depend on the solution.

- [`CQL.Persistence.persistence`](../../CQL/Math/UniformPersistence.lean#L35)
- [`CQL.Persistence.Forward.converges`](../../CQL/Math/CompactConvergence.lean#L48)
- [`CQL.Persistence.Solution`](../../CQL/Math/CompactSemiflow.lean#L22)

### C.2.dimensions

Obligation · PDF 72 · TeX 3654 · Proof 3657–3700

Each continued equilibrium preserves both half-plane counts of the derivative in phase coordinates, with algebraic multiplicity, on the same eventual set.

- [`CQL.Persistence.persistence`](../../CQL/Math/UniformPersistence.lean#L35)
- [`CQL.Persistence.ContinuedAt`](../../CQL/Math/UniformPersistence.lean#L25)
- [`CQL.Regularity.Continuation.operator_dimensions`](../../CQL/Equilibrium/HyperbolicDimensions.lean#L94)
- [`CQL.stableRootCount`](../../CQL/Equilibrium/HyperbolicDimensions.lean#L23)
- [`CQL.unstableRootCount`](../../CQL/Dynamics/LocalSpectrum.lean#L69)

## Corollary C.3

**Robustness to payoff heterogeneity** · `C.3`

PDF 73 · TeX 3702–3726 · Proof 3727–3828

For each fixed positive law and finite β ≥ 0, every regular restricted benchmark has one open payoff ball preserving the finite count and the two dimensions under each field and ensuring point convergence for both dynamics from every admissible start. Regular centers are residual and full measure in the restricted family.

- [`CQL.Regularity.payoff_robustness`](../../CQL/Dynamics/PayoffRobustness.lean#L36)
- [`CQL.Regularity.sameDimensions_iff_derivatives`](../../CQL/Equilibrium/ContinuationDimensions.lean#L38)
- [`CQL.Regularity.Continuation.incidence_norm_lt_iff`](../../CQL/Equilibrium/ContinuationBound.lean#L22)
- [`CQL.Regularity.fixed_payoff_regularity`](../../CQL/Equilibrium/PrintedRegularity.lean#L36)
- [`CQL.PointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L141)

### C.3.equilibrium-count

Obligation · PDF 73 · TeX 3704–3720 · Proof 3727–3828

At fixed law and finite sensitivity the printed determinant test suffices to preserve the finite count throughout one open ball of unrestricted incidence arrays. Distinct analytic branches exhaust the perturbed SVE. At the regular constant-competitive benchmark their continuous lifts exhaust the joint stationary points and the same radius preserves both dimensions.

- [`CQL.Regularity.payoff_dimensions`](../../CQL/Equilibrium/ContinuationDimensions.lean#L88)
- [`CQL.Regularity.payoff_continuation`](../../CQL/Equilibrium/Continuation.lean#L51)
- [`CQL.Regularity.Continuation.incidence_norm_lt_iff`](../../CQL/Equilibrium/ContinuationBound.lean#L22)

### C.3.dimensions

Obligation · PDF 73 · TeX 3719–3720 · Proof 3727–3828

For every regular constant-competitive benchmark, one radius preserves hyperbolicity, count and the two dimensions at each corresponding root in each field. Counts include algebraic multiplicity and use the relative joint tangent. No competitive restriction applies to nearby payoffs.

- [`CQL.Regularity.payoff_dimensions`](../../CQL/Equilibrium/ContinuationDimensions.lean#L88)
- [`CQL.Regularity.SameDimensions`](../../CQL/Equilibrium/ContinuationDimensions.lean#L27)
- [`CQL.Regularity.sameDimensions_iff_derivatives`](../../CQL/Equilibrium/ContinuationDimensions.lean#L38)
- [`CQL.stableRootCount`](../../CQL/Equilibrium/HyperbolicDimensions.lean#L23)
- [`CQL.unstableRootCount`](../../CQL/Dynamics/LocalSpectrum.lean#L69)
- [`CQL.jointTangentJacobian_stable_count`](../../CQL/Equilibrium/HyperbolicDimensions.lean#L27)

### C.3.joint-convergence

Obligation · PDF 73 · TeX 3720–3723 · Proof 3727–3828

Throughout the ball every joint solution from finite valuations and a strictly positive simplex frequency converges to one perturbed SVE with its propensity. Existence holds at each start, with no uniform lower bound required of initial frequencies.

- [`CQL.Regularity.payoff_robustness`](../../CQL/Dynamics/PayoffRobustness.lean#L36)
- [`CQL.Regularity.payoff_convergence`](../../CQL/Dynamics/PayoffRobustness.lean#L24)
- [`CQL.Isolation.robust_joint`](../../CQL/Dynamics/RobustJoint.lean#L22)
- [`CQL.PointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L141)
- [`CQL.IsJointTrajectoryOn.isJointChainSet`](../../CQL/Dynamics/TwoMenuJoint.lean#L39)

### C.3.normalized-convergence

Obligation · PDF 73 · TeX 3720–3723 · Proof 3727–3828

Throughout this same unrestricted ball every normalized solution from a finite valuation converges to one perturbed SVE. Existence holds for every such start.

- [`CQL.Regularity.payoff_robustness`](../../CQL/Dynamics/PayoffRobustness.lean#L36)
- [`CQL.Regularity.payoff_convergence`](../../CQL/Dynamics/PayoffRobustness.lean#L24)
- [`CQL.Isolation.robust_normalized`](../../CQL/Dynamics/RobustNormalized.lean#L24)
- [`CQL.PointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L141)
- [`CQL.IsNormalizedTrajectoryOn.isNormalizedChainSet`](../../CQL/Dynamics/NormalizedLimits.lean#L75)

### C.3.regularity

Obligation · PDF 73 · TeX 3723–3725 · Proof 3727–3828

For each fixed positive menu distribution on the given support and each finite β ≥ 0, the restricted payoff tables for which every SVE satisfies det(I−Dg) ≠ 0 form one comeager set of full measure relative to that family.

- [`CQL.Regularity.mem_constSpace`](../../CQL/Equilibrium/PayoffGenericity.lean#L35)
- [`CQL.Regularity.regular_ae_translate`](../../CQL/Equilibrium/ClassShift.lean#L83)
- [`CQL.Regularity.Family.fixed_ae`](../../CQL/Equilibrium/PayoffGenericity.lean#L68)
- [`CQL.Regularity.Family.fixed_residual`](../../CQL/Equilibrium/PayoffGenericity.lean#L82)
- [`CQL.Regularity.printed_iff`](../../CQL/Equilibrium/PrintedRegularity.lean#L23)
- [`CQL.Regularity.fixed_payoff_regularity`](../../CQL/Equilibrium/PrintedRegularity.lean#L36)

## Extra.C.perturb

Argument step · PDF 73–74 · TeX 3727–3828

Deterministic persistence by an alternative proof of the four steps. Common compact bounds and local C¹ control, hyperbolicity and finiteness, benchmark chain rigidity via the history identities, and uniform isolation give both physical convergence claims and the full local payoff conclusion. Uses no assumption of a competitive perturbation or a generic menu law.

- [`CQL.Isolation.invariant_container`](../../CQL/Dynamics/PerturbationContainers.lean#L36)
- [`CQL.Isolation.joint_container`](../../CQL/Dynamics/PerturbationContainers.lean#L48)
- [`CQL.Regularity.Continuation.normalized_C1`](../../CQL/Equilibrium/ContinuationFields.lean#L82)
- [`CQL.Regularity.Continuation.joint_C1`](../../CQL/Equilibrium/ContinuationFields.lean#L108)
- [`CQL.Regularity.finite_hyperbolic`](../../CQL/Equilibrium/BenchmarkSpectrum.lean#L54)
- [`CQL.Isolation.ambient_hyperbolic`](../../CQL/Dynamics/AmbientHyperbolicity.lean#L43)
- [`CQL.Competitive.normalized_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L22)
- [`CQL.Competitive.joint_chain`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L27)
- [`CQL.Isolation.chain_robust`](../../CQL/Math/ChainRobustness.lean#L34)
- [`CQL.Isolation.robust_normalized`](../../CQL/Dynamics/RobustNormalized.lean#L24)
- [`CQL.Isolation.robust_joint`](../../CQL/Dynamics/RobustJoint.lean#L22)
- [`CQL.Regularity.payoff_robustness`](../../CQL/Dynamics/PayoffRobustness.lean#L36)
- [`CQL.Regularity.fixed_payoff_regularity`](../../CQL/Equilibrium/PrintedRegularity.lean#L36)

## Corollary C.4

**At most two classes** · `C.4`

PDF 75 · TeX 3836–3842 · Proof 3843–3899

For every reduced tree on at most two active classes and every fixed finite β ≥ 0, all normalized and joint trajectories from admissible starts converge to equilibrium points. Under uniqueness both systems have global asymptotic stability at the corresponding rest points. No regularity or singleton support is required.

- [`CQL.twoClass_convergence_and_stability`](../../CQL/Dynamics/TwoClassGlobalStability.lean#L56)
- [`CQL.twoClass_pointConvergent`](../../CQL/Dynamics/TwoClassConvergence.lean#L96)
- [`CQL.twoClass_globalAsymptoticStability`](../../CQL/Dynamics/TwoClassGlobalStability.lean#L24)

### C.4.point-convergence

Obligation · PDF 75 · TeX 3838–3840 · Proof 3843–3899

At most two active classes suffice for equilibrium point convergence of both deterministic fields at every finite sensitivity and every admissible start.

- [`CQL.twoClass_pointConvergent`](../../CQL/Dynamics/TwoClassConvergence.lean#L96)
- [`CQL.TwoClasses.finite_equilibria`](../../CQL/Dynamics/TwoClassGap.lean#L90)

### C.4.joint-global

Obligation · PDF 75 · TeX 3840–3841 · Proof 3843–3899

For at most two active classes and each finite β ≥ 0, uniqueness of the SVE p implies Lyapunov stability of (p, Λ(p)) under all nearby admissible perturbations and attraction from every real valuation and every strictly positive unit-sum frequency vector, including at a singular equilibrium.

- [`CQL.twoClass_globalAsymptoticStability`](../../CQL/Dynamics/TwoClassGlobalStability.lean#L24)
- [`CQL.TwoClasses.joint_lyapunov`](../../CQL/Dynamics/TwoClassJointStability.lean#L68)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### C.4.normalized-global

Obligation · PDF 75 · TeX 3840–3841 · Proof 3843–3899

For at most two active classes and each finite β ≥ 0, a unique SVE is Lyapunov stable for the normalized field and attracts every trajectory from every real valuation, including at a singular equilibrium.

- [`CQL.twoClass_globalAsymptoticStability`](../../CQL/Dynamics/TwoClassGlobalStability.lean#L24)
- [`CQL.TwoClasses.normalized_lyapunov`](../../CQL/Dynamics/TwoClassNormalizedStability.lean#L52)
- [`CQL.normalizedDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L118)

## Extra.C.wine

Example · PDF 75–76 · TeX 3901–3916

The scalar fixed point and the actual SVE correspond in both directions. The rank-at-most-one assessment derivative yields (C.7) and the extra joint simplex-tangent root −1, including repeated roots and zero sensitivity.

- [`CQL.Wine.table`](../../CQL/Wine/Table.lean#L55)
- [`CQL.Wine.profile_masses`](../../CQL/Wine/Table.lean#L76)
- [`CQL.Wine.setup`](../../CQL/Wine/Application.lean#L26)
- [`CQL.Wine.Root.mem`](../../CQL/Wine/Table.lean#L137)
- [`CQL.Wine.Root.sve`](../../CQL/Wine/Table.lean#L143)
- [`CQL.Wine.root_of_sve`](../../CQL/Wine/Table.lean#L150)
- [`CQL.Wine.derivative`](../../CQL/Wine/Spectrum.lean#L30)
- [`CQL.Wine.charpoly`](../../CQL/Wine/Spectrum.lean#L58)
- [`CQL.Wine.spectra`](../../CQL/Wine/Spectrum.lean#L90)

## Extra.C.low

Example · PDF 76 · TeX 3918–3933

Two strict VE and exactly three locally unique continuous SVE branches for all sufficiently large sensitivities. The two outer branches are locally exponentially stable in both systems with vanishing logit gains. The saddle tends to share 2−√3 and common valuation 1−1/√3.

- [`CQL.Wine.low_strict_iff`](../../CQL/Wine/Strict.lean#L62)
- [`CQL.Wine.low_slope_bounds`](../../CQL/Wine/Calculus.lean#L59)
- [`CQL.Wine.low_gap_zero`](../../CQL/Wine/Calculus.lean#L110)
- [`CQL.Wine.low_interior_limit`](../../CQL/Wine/Interior.lean#L50)
- [`CQL.Wine.low_mixed_means`](../../CQL/Wine/Calculus.lean#L101)
- [`CQL.Wine.logResidual_zero`](../../CQL/Wine/Middle.lean#L29)
- [`CQL.Wine.eventually_large`](../../CQL/Wine/Outer.lean#L41)
- [`CQL.Wine.chianti_located`](../../CQL/Wine/Branches.lean#L45)
- [`CQL.Wine.saddle_located`](../../CQL/Wine/Branches.lean#L53)
- [`CQL.Wine.bordeaux_located`](../../CQL/Wine/Branches.lean#L49)
- [`CQL.Wine.low_continuity`](../../CQL/Wine/Low.lean#L28)
- [`CQL.Wine.low_case`](../../CQL/Wine/Application.lean#L48)
- [`CQL.Wine.low_limits`](../../CQL/Wine/Low.lean#L108)
- [`CQL.Wine.low_choice_limits`](../../CQL/Wine/Low.lean#L120)
- [`CQL.Wine.low_eigen_limits`](../../CQL/Wine/Low.lean#L132)
- [`CQL.Wine.limiting_equilibria`](../../CQL/Wine/Application.lean#L109)

## Extra.C.high

Example · PDF 76 · TeX 3935–3941

Positive singleton corrections, a unique globally attracting and locally exponentially stable SVE in both systems for each finite sensitivity, and second eigenvalue below −1 for positive sensitivity. The interior limiting share is 2/3 and both means tend to 3.

- [`CQL.Wine.benchmark`](../../CQL/Wine/High.lean#L25)
- [`CQL.Wine.high_premia`](../../CQL/Wine/High.lean#L32)
- [`CQL.Wine.high_case`](../../CQL/Wine/Application.lean#L61)
- [`CQL.Wine.high_bounds`](../../CQL/Wine/High.lean#L72)
- [`CQL.Wine.high_eigen`](../../CQL/Wine/High.lean#L88)
- [`CQL.Wine.high_continuous`](../../CQL/Wine/Application.lean#L85)
- [`CQL.Wine.high_gap_zero`](../../CQL/Wine/Calculus.lean#L126)
- [`CQL.Wine.high_mixed_means`](../../CQL/Wine/Calculus.lean#L122)
- [`CQL.Wine.high_limits`](../../CQL/Wine/High.lean#L109)
- [`CQL.Wine.limiting_equilibria`](../../CQL/Wine/Application.lean#L109)
- [`CQL.Wine.high_selection`](../../CQL/Wine/Physical.lean#L101)

## Setup.C.minimal

Context · PDF 76 · TeX 3943–3955

For arbitrary incidence means at each fixed finite nonnegative sensitivity, both flows have valuation bounds and compact closure in their domains with a positive joint frequency floor. Their limits and almost surely the harmonic joint limit are internally chain transitive. Bounded complete histories and the reduction to singleton sets hold.

- [`CQL.MinimumSizes.complete_normalized`](../../CQL/MinimumSizes/Extension.lean#L23)
- [`CQL.MinimumSizes.normalized_history`](../../CQL/MinimumSizes/Complete.lean#L20)
- [`CQL.MinimumSizes.joint_history`](../../CQL/MinimumSizes/Complete.lean#L28)
- [`CQL.MinimumSizes.normalized_orbit`](../../CQL/MinimumSizes/Forward.lean#L18)
- [`CQL.MinimumSizes.joint_orbit`](../../CQL/MinimumSizes/Forward.lean#L29)
- [`CQL.MinimumSizes.point_of_singleton`](../../CQL/MinimumSizes/Limits.lean#L22)
- [`CQL.MinimumSizes.harmonic_limit`](../../CQL/MinimumSizes/Limits.lean#L34)
- [`CQL.exists_propensity_floor`](../../CQL/Dynamics/FrequencyFilter.lean#L103)
- [`CQL.exists_pos_le_propensity_on_isCompact`](../../CQL/Equilibrium/Derivatives.lean#L311)
- [`CQL.IsJointTrajectoryOn.frequency_lower_bounds`](../../CQL/Dynamics/FrequencyFilter.lean#L119)
- [`CQL.exists_complete_joint_trajectory`](../../CQL/Dynamics/CompleteJointTrajectory.lean#L28)
- [`CQL.Probability.ObjectiveSampling.compact_joint_path`](../../CQL/Probability/HarmonicInterpolation.lean#L82)
- [`CQL.Probability.ObjectiveSampling.continuousTimeApproximation`](../../CQL/Probability/JointLimitSet.lean#L37)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_chain_singleton`](../../CQL/Probability/OneClassConvergence.lean#L28)

## Lemma C.5

**At most one class with heterogeneous menu means** · `C.5`

PDF 76 · TeX 3957–3963 · Proof 3964–3980

For every fixed finite β ≥ 0 with at most one varying assessment, both deterministic systems converge from every admissible start. The physical harmonic pair converges almost surely to a possibly path-dependent joint equilibrium from arbitrary finite scores and strictly positive real priors.

- [`CQL.oneClass_pointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L160)
- [`CQL.IsNormalizedTrajectoryOn.tendsto_oneClass`](../../CQL/Dynamics/OneClassConvergence.lean#L109)
- [`CQL.IsJointTrajectoryOn.tendsto_oneClass`](../../CQL/Dynamics/OneClassConvergence.lean#L125)
- [`CQL.IsJointChainSet.eq_singleton_of_oneClass`](../../CQL/Dynamics/OneClassChainSet.lean#L76)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_oneClass`](../../CQL/Probability/OneClassConvergence.lean#L45)

### C.5.joint-convergence

Obligation · PDF 76 · TeX 3959–3960 · Proof 3964–3980

Every joint trajectory from finite valuations and a positive simplex frequency converges to (v\*, Λ(v\*)) for an SVE v\* at this sensitivity.

- [`CQL.oneClass_pointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L160)
- [`CQL.IsJointTrajectoryOn.tendsto_oneClass`](../../CQL/Dynamics/OneClassConvergence.lean#L125)

### C.5.normalized-convergence

Obligation · PDF 76 · TeX 3959–3960 · Proof 3964–3980

For each fixed finite β ≥ 0 with at most one varying assessment, every normalized trajectory from any finite valuation converges to an SVE.

- [`CQL.oneClass_pointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L160)
- [`CQL.IsNormalizedTrajectoryOn.tendsto_oneClass`](../../CQL/Dynamics/OneClassConvergence.lean#L109)

### C.5.harmonic-convergence

Obligation · PDF 76 · TeX 3960–3962 · Proof 3964–3980

For each maintained physical process and prior, almost surely the retained scores and visit frequencies converge to one SVE and its propensity. The witness is inside the probability-one event. No global stability or uniqueness premise is used.

- [`CQL.Probability.ObjectiveSampling.joint_converges_of_oneClass`](../../CQL/Probability/OneClassConvergence.lean#L45)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_chain_singleton`](../../CQL/Probability/OneClassConvergence.lean#L28)
- [`CQL.IsJointChainSet.eq_singleton_of_oneClass`](../../CQL/Dynamics/OneClassChainSet.lean#L76)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.Probability.ObjectiveSampling.compact_joint_path`](../../CQL/Probability/HarmonicInterpolation.lean#L82)

## Extra.C.scalar

Support · PDF 76–77 · TeX 3964–3980

The analytic scalar gap has finitely many zeros. In both the normalized and joint dynamics every nonempty compact invariant internally chain transitive set under the C.5 premise consists of a single equilibrium. Strict direction at dense levels supplies an alternative to the integral Lyapunov step.

- [`CQL.oneClassField`](../../CQL/Dynamics/OneClassScalar.lean#L24)
- [`CQL.analytic_oneClassField`](../../CQL/Dynamics/OneClassScalar.lean#L27)
- [`CQL.oneClassField_ne_zero`](../../CQL/Dynamics/OneClassScalar.lean#L47)
- [`CQL.finite_oneClassField_zeros`](../../CQL/Dynamics/OneClassScalar.lean#L59)
- [`CQL.tendsto_oneClass_valuation`](../../CQL/Dynamics/OneClassScalar.lean#L80)
- [`CQL.oneClass_pointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L160)
- [`CQL.IsJointChainSet.scalar_eq_of_contact`](../../CQL/Dynamics/JointChainSets.lean#L122)
- [`CQL.IsJointChainSet.eq_singleton_of_oneClass`](../../CQL/Dynamics/OneClassChainSet.lean#L76)
- [`CQL.normalizedFlow`](../../CQL/Dynamics/NormalizedChainSets.lean#L28)
- [`CQL.normalizedFlow_trajectory`](../../CQL/Dynamics/NormalizedChainSets.lean#L34)
- [`CQL.IsNormalizedChainSet.scalar_eq_of_contact`](../../CQL/Dynamics/NormalizedChainSets.lean#L185)
- [`CQL.IsNormalizedChainSet.eq_singleton_of_oneClass`](../../CQL/Dynamics/NormalizedChainSets.lean#L210)

## Lemma C.6

**At most two supported class menus** · `C.6`

PDF 77 · TeX 3982–3988 · Proof 3989–4100

For every fixed finite β ≥ 0 and at most two distinct supported class menus, both fields converge pointwise from every admissible start and harmonic learning converges almost surely from every finite score vector and positive real prior. No restriction on overlap, signs or equilibrium multiplicity is imposed.

- [`CQL.twoMenus_pointConvergent`](../../CQL/Dynamics/TwoMenuJoint.lean#L72)
- [`CQL.IsJointChainSet.eq_singleton_of_twoMenus`](../../CQL/Dynamics/TwoMenuBarrier.lean#L142)
- [`CQL.IsNormalizedChainSet.eq_singleton_of_twoMenus`](../../CQL/Dynamics/TwoMenuNormalized.lean#L81)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_twoMenus`](../../CQL/Probability/TwoMenuConvergence.lean#L24)

### C.6.joint-convergence

Obligation · PDF 77 · TeX 3984–3985 · Proof 3989–4100

For every such tree and β, solutions exist from any finite valuation and any strictly positive simplex frequency. Every joint trajectory converges to (p, Λ(p)) for an SVE p, which may depend on the start.

- [`CQL.twoMenus_pointConvergent`](../../CQL/Dynamics/TwoMenuJoint.lean#L72)
- [`CQL.IsJointTrajectoryOn.tendsto_twoMenus`](../../CQL/Dynamics/TwoMenuJoint.lean#L63)
- [`CQL.IsJointTrajectoryOn.isJointChainSet`](../../CQL/Dynamics/TwoMenuJoint.lean#L39)
- [`CQL.IsJointTrajectoryOn.compact_containment`](../../CQL/Dynamics/TwoMenuJoint.lean#L25)
- [`CQL.IsJointChainSet.eq_singleton_of_twoMenus`](../../CQL/Dynamics/TwoMenuBarrier.lean#L142)

### C.6.normalized-convergence

Obligation · PDF 77 · TeX 3984–3985 · Proof 3989–4100

For each fixed finite β ≥ 0 with at most two supported class menus and arbitrary shared incidence means, a normalized solution exists from every finite valuation. Every such trajectory converges to some SVE.

- [`CQL.twoMenus_pointConvergent`](../../CQL/Dynamics/TwoMenuJoint.lean#L72)
- [`CQL.IsNormalizedTrajectoryOn.tendsto_twoMenus`](../../CQL/Dynamics/TwoMenuConvergence.lean#L18)
- [`CQL.IsNormalizedTrajectoryOn.isNormalizedChainSet`](../../CQL/Dynamics/NormalizedLimits.lean#L75)
- [`CQL.IsNormalizedChainSet.eq_singleton_of_twoMenus`](../../CQL/Dynamics/TwoMenuNormalized.lean#L81)
- [`CQL.twoMenuForm_or_constant`](../../CQL/Dynamics/TwoMenuReduction.lean#L97)

### C.6.harmonic-convergence

Obligation · PDF 77 · TeX 3985–3987 · Proof 3989–4100

For each maintained physical process, sensitivity, finite initial scores and strictly positive real priors under the same reduced menu bound, almost surely the retained scores and visit frequencies converge to one path-dependent SVE and its propensity. A.5 supplies the chain set for the sampled pair.

- [`CQL.Probability.ObjectiveSampling.joint_converges_of_twoMenus`](../../CQL/Probability/TwoMenuConvergence.lean#L24)
- [`CQL.Probability.ObjectiveSampling.joint_converges_of_chain_singleton`](../../CQL/Probability/OneClassConvergence.lean#L28)
- [`CQL.Probability.ObjectiveSampling.jointLimitSet`](../../CQL/Probability/JointLimitSet.lean#L22)
- [`CQL.Probability.ObjectiveSampling.compact_joint_path`](../../CQL/Probability/HarmonicInterpolation.lean#L82)
- [`CQL.IsJointChainSet.eq_singleton_of_twoMenus`](../../CQL/Dynamics/TwoMenuBarrier.lean#L142)

## Extra.C.minimal

Argument step · PDF 78 · TeX 4102–4109

Point nonconvergence under either flow or with positive probability under harmonic sampling requires all bounds (3,5,3) under menu-independent arm laws. The same Figure 4 model at ε = 1/100 attains them with almost-sure selection of a nonconstant periodic joint image for every sensitivity at or above one common positive cutoff, every positive prior and every real initial valuation.

- [`CQL.MinimumSizes.Multiple`](../../CQL/MinimumSizes/Lower.lean#L21)
- [`CQL.MinimumSizes.represented`](../../CQL/MinimumSizes/Lower.lean#L25)
- [`CQL.MinimumSizes.at_most_one`](../../CQL/MinimumSizes/Lower.lean#L31)
- [`CQL.MinimumSizes.constant_other`](../../CQL/MinimumSizes/Lower.lean#L60)
- [`CQL.MinimumSizes.two_classes`](../../CQL/MinimumSizes/Bounded.lean#L25)
- [`CQL.MinimumSizes.lower_deterministic`](../../CQL/MinimumSizes/Bounded.lean#L33)
- [`CQL.MinimumSizes.lower_harmonic`](../../CQL/MinimumSizes/Bounded.lean#L63)
- [`CQL.MinimumSizes.cycle_not_point`](../../CQL/MinimumSizes/Bounded.lean#L54)
- [`CQL.MinimumSizes.convergence_below`](../../CQL/MinimumSizes/Bounded.lean#L38)
- [`CQL.MinimumSizes.Exact`](../../CQL/MinimumSizes/Example.lean#L19)
- [`CQL.MinimumSizes.grid_probability`](../../CQL/MinimumSizes/Example.lean#L41)
- [`CQL.MinimumSizes.sharp`](../../CQL/MinimumSizes/Attainment.lean#L16)
- [`CQL.MinimumSizes.uniform_sharp`](../../CQL/MinimumSizes/Example.lean#L23)
- [`CQL.MinimumSizes.attained`](../../CQL/MinimumSizes/Application.lean#L45)
- [`CQL.Probability.ObjectiveSampling.size_bounds_of_nonconvergence`](../../CQL/Probability/CyclingBounds.lean#L68)
- [`CQL.Probability.ObjectiveSampling.competitive_all`](../../CQL/Probability/CompetitiveAllLevels.lean#L23)
- [`CQL.Competitive.convergent_all`](../../CQL/Dynamics/CompetitiveAllLevels.lean#L42)
- [`CQL.oneClass_pointConvergent`](../../CQL/Dynamics/OneClassConvergence.lean#L160)
- [`CQL.twoMenus_pointConvergent`](../../CQL/Dynamics/TwoMenuJoint.lean#L72)
- [`CQL.Cycling.Robust.Figure.physical_table`](../../CQL/CyclingCorner/Physical.lean#L25)
- [`CQL.Cycling.Robust.Figure.positive_family`](../../CQL/CyclingCorner/Application.lean#L68)
