# Appendix I

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

1 named statement · 12 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Proposition I.1](#proposition-i1)

## Setup.I

Context · PDF 148 · TeX 9409–9423

For any real midpoint c, the supported binary constant-sum model has symmetric pair masses, skew centered payoffs and weighted matrix, and positive availability with half-masses summing to one. Uniform conditional means coincide exactly under weighted balance and then equal c. Translation preserves both flows and the pathwise visit update.

- [`CQL.Balanced.setup`](../../CQL/Dynamics/BalancedCentering.lean#L71)
- [`CQL.BinaryConstantSum.sum_pairMass`](../../CQL/Equilibrium/BalancedBinary.lean#L90)
- [`CQL.BinaryConstantSum.skew`](../../CQL/Equilibrium/BalancedBinary.lean#L48)
- [`CQL.BinaryConstantSum.uniform_row`](../../CQL/Equilibrium/BalancedBinary.lean#L106)
- [`CQL.BinaryConstantSum.uniform_ex_ante`](../../CQL/Equilibrium/BalancedBinary.lean#L115)
- [`CQL.BinaryConstantSum.uniform_iff`](../../CQL/Equilibrium/BalancedBinary.lean#L125)
- [`CQL.Balanced.centered_B`](../../CQL/Dynamics/BalancedCentering.lean#L42)
- [`CQL.Balanced.centered_iff`](../../CQL/Dynamics/BalancedCentering.lean#L51)
- [`CQL.Balanced.centered_normalized`](../../CQL/Dynamics/BalancedCentering.lean#L104)
- [`CQL.Balanced.centered_joint`](../../CQL/Dynamics/BalancedCentering.lean#L114)
- [`CQL.Balanced.centered_visits`](../../CQL/Dynamics/BalancedCentering.lean#L25)

## Proposition I.1

**Global convergence under harmonic visits** · `I.1`

PDF 148 · TeX 9425–9434 · Proof 9435–9479, 9481–9536

For every balanced binary constant-sum tree and fixed finite β ≥ 0 the unique centered SVE is zero with frequencies P/2. The joint equilibrium is globally asymptotically stable, harmonic visit learning converges almost surely under the maintained second moments and the normalized equilibrium is locally exponentially stable. One fixed balanced tree fails normalized global convergence for every sufficiently large finite β.

- [`CQL.Balanced.equilibrium`](../../CQL/Equilibrium/BalancedUnique.lean#L65)
- [`CQL.Balanced.centered_isSVE_iff`](../../CQL/Equilibrium/BalancedUnique.lean#L53)
- [`CQL.Balanced.joint_global`](../../CQL/Dynamics/BalancedJoint.lean#L75)
- [`CQL.Balanced.normalized_local`](../../CQL/Dynamics/BalancedNormalized.lean#L93)
- [`CQL.Probability.ObjectiveSampling.balanced_centered_limit`](../../CQL/Probability/BalancedLearning.lean#L37)
- [`CQL.Examples.BalancedExample.balanced`](../../CQL/Examples/BalancedTable.lean#L84)
- [`CQL.Examples.BalancedExample.normalized_counterexample`](../../CQL/Examples/BalancedCounterexample.lean#L20)

### I.1.unique

Obligation · PDF 148 · TeX 9427–9429 · Proof 9435–9479, 9481–9536

At every finite nonnegative sensitivity the unique valuation is c in every coordinate, hence zero after centering. Its supported logit profile is uniquely determined. The only admissible joint rest point has historical shares P\_s/2.

- [`CQL.Balanced.equilibrium`](../../CQL/Equilibrium/BalancedUnique.lean#L65)
- [`CQL.Balanced.centered_isSVE_iff`](../../CQL/Equilibrium/BalancedUnique.lean#L53)
- [`CQL.isSVEPair_iff`](../../CQL/Core/Equilibrium.lean#L66)
- [`CQL.BinaryConstantSum.propensity_eq`](../../CQL/Equilibrium/BalancedBinary.lean#L148)

### I.1.joint-stability

Obligation · PDF 148 · TeX 9429 · Proof 9435–9479, 9481–9536

For each finite nonnegative sensitivity the joint equilibrium attracts every finite valuation and strictly positive unit-sum frequency vector, with Lyapunov stability in the relative state space. A local exponential estimate holds uniformly over nearby joint starts.

- [`CQL.Balanced.joint_global`](../../CQL/Dynamics/BalancedJoint.lean#L75)
- [`CQL.Balanced.joint_local`](../../CQL/Dynamics/BalancedJoint.lean#L27)
- [`CQL.Balanced.joint_rate`](../../CQL/Dynamics/BalancedJoint.lean#L58)
- [`CQL.Balanced.centered_joint`](../../CQL/Dynamics/BalancedCentering.lean#L114)

### I.1.learning

Obligation · PDF 148 · TeX 9430–9431 · Proof 9435–9479, 9481–9536

For each objective sampling model with balanced reduction, maintained finite second moments, fixed finite nonnegative sensitivity, arbitrary finite starting values and positive real prior counts, the actual retained valuation and frequency pair converges almost surely to the stated equilibrium, also in centered coordinates.

- [`CQL.Probability.ObjectiveSampling.balanced_limit`](../../CQL/Probability/BalancedLearning.lean#L29)
- [`CQL.Probability.ObjectiveSampling.balanced_centered_limit`](../../CQL/Probability/BalancedLearning.lean#L37)
- [`CQL.Balanced.centered_visits`](../../CQL/Dynamics/BalancedCentering.lean#L25)
- [`CQL.Balanced.joint_global`](../../CQL/Dynamics/BalancedJoint.lean#L75)

### I.1.local-stability

Obligation · PDF 148 · TeX 9431–9432 · Proof 9435–9479, 9481–9536

For each finite nonnegative sensitivity, a single neighborhood, positive rate and prefactor control all normalized forward solutions from that neighborhood. The direct nonlinear argument requires no external linearization criterion.

- [`CQL.Balanced.normalized_local`](../../CQL/Dynamics/BalancedNormalized.lean#L93)
- [`CQL.Balanced.energy_deriv`](../../CQL/Dynamics/BalancedDissipation.lean#L51)
- [`CQL.Balanced.centered_normalized`](../../CQL/Dynamics/BalancedCentering.lean#L104)

### I.1.counterexample

Obligation · PDF 148 · TeX 9432–9433 · Proof 9435–9479, 9481–9536

On the specified balanced three-menu tree, one positive threshold works for every larger finite sensitivity. A nonconstant periodic trajectory solves the normalized equation on the real line, has no forward limit and rules out global asymptotic stability at every point.

- [`CQL.Examples.BalancedExample.table`](../../CQL/Examples/BalancedTable.lean#L52)
- [`CQL.Examples.BalancedExample.balanced`](../../CQL/Examples/BalancedTable.lean#L84)
- [`CQL.Examples.BalancedExample.normalized_counterexample`](../../CQL/Examples/BalancedCounterexample.lean#L20)

## Extra.I.cancel

Argument step · PDF 148 · TeX 9435–9445

The centered reward mass is the oriented sum over supported pairs with the centered exponential scores. Pairing opposite orientations gives the exact sinh cancellation, including vanishing terms for absent pairs.

- [`CQL.BinaryConstantSum.reward_row`](../../CQL/Equilibrium/BalancedCancellation.lean#L26)
- [`CQL.Balanced.sinh_pair`](../../CQL/Equilibrium/BalancedCancellation.lean#L45)
- [`CQL.Balanced.column`](../../CQL/Equilibrium/BalancedCancellation.lean#L52)
- [`CQL.Balanced.cancellation`](../../CQL/Equilibrium/BalancedCancellation.lean#L58)

## Extra.I.lyapunov

Argument step · PDF 148–149 · TeX 9446–9469

The physical joint derivative yields unit-rate decay of the weighted cosh energy. At positive sensitivity both component errors have the half-rate bound, uniformly for bounded initial valuation errors and a fixed positive initial frequency floor. At zero the target is constant. Global stability implies the asserted learning limit.

- [`CQL.Balanced.energy`](../../CQL/Dynamics/BalancedEnergy.lean#L56)
- [`CQL.Balanced.cosh_lower`](../../CQL/Dynamics/BalancedEnergy.lean#L31)
- [`CQL.Balanced.cosh_dissipation`](../../CQL/Dynamics/BalancedEnergy.lean#L23)
- [`CQL.Balanced.joint_deriv`](../../CQL/Dynamics/BalancedDissipation.lean#L72)
- [`CQL.Balanced.joint_energy_le`](../../CQL/Dynamics/BalancedDissipation.lean#L86)
- [`CQL.Balanced.joint_exponential_bound`](../../CQL/Dynamics/BalancedJointBound.lean#L87)
- [`CQL.Balanced.joint_rate`](../../CQL/Dynamics/BalancedJoint.lean#L58)
- [`CQL.Balanced.joint_local`](../../CQL/Dynamics/BalancedJoint.lean#L27)
- [`CQL.Balanced.zero_assessment`](../../CQL/Equilibrium/BalancedBinary.lean#L160)
- [`CQL.Balanced.joint_global`](../../CQL/Dynamics/BalancedJoint.lean#L75)
- [`CQL.Probability.ObjectiveSampling.balanced_limit`](../../CQL/Probability/BalancedLearning.lean#L29)

## Extra.I.spectrum

Argument step · PDF 149 · TeX 9470–9479

The assessment derivative is minus beta over two times the inverse-availability weighted matrix. Diagonal similarity gives a real skew representative. All normalized roots have real part minus one, and the actual joint tangent adds exactly m minus one copies of minus one with multiplicity. Normalized exponential stability is proved directly.

- [`CQL.Balanced.assessment_partial`](../../CQL/Dynamics/BalancedMatrix.lean#L65)
- [`CQL.Balanced.normalized_matrix`](../../CQL/Dynamics/BalancedMatrix.lean#L82)
- [`CQL.Balanced.similarity`](../../CQL/Dynamics/BalancedMatrix.lean#L93)
- [`CQL.Balanced.charpoly`](../../CQL/Dynamics/BalancedSpectrum.lean#L51)
- [`CQL.Balanced.normalized_real`](../../CQL/Dynamics/BalancedSpectrum.lean#L61)
- [`CQL.Balanced.joint_spectrum`](../../CQL/Dynamics/BalancedSpectrum.lean#L71)
- [`CQL.fderiv_normalizedDrift_eq_normalizedJacobian`](../../CQL/Dynamics/LocalCorrespondence.lean#L97)
- [`CQL.jointTangentJacobian_eq_fderiv`](../../CQL/Dynamics/LocalCorrespondence.lean#L158)
- [`CQL.Balanced.normalized_local`](../../CQL/Dynamics/BalancedNormalized.lean#L93)

## Extra.I.example

Counterexample · PDF 149 · TeX 9481–9495

The three exact masses, centered payoffs and weighted edges yield balance, P = (21,8,27)/28, a unique locally exponentially stable normalized equilibrium and roots −1 and −1 ± iβ/18 with multiplicity at every finite β ≥ 0. The same tree admits the announced high-sensitivity normalized cycle.

- [`CQL.Examples.BalancedExample.table`](../../CQL/Examples/BalancedTable.lean#L52)
- [`CQL.Examples.BalancedExample.edges`](../../CQL/Examples/BalancedTable.lean#L76)
- [`CQL.Examples.BalancedExample.balanced`](../../CQL/Examples/BalancedTable.lean#L84)
- [`CQL.Examples.BalancedExample.availability_eq`](../../CQL/Examples/BalancedTable.lean#L90)
- [`CQL.Examples.BalancedExample.jacobian`](../../CQL/Examples/BalancedEigenvalues.lean#L26)
- [`CQL.Examples.BalancedExample.equilibrium`](../../CQL/Examples/BalancedEigenvalues.lean#L62)
- [`CQL.Examples.BalancedExample.normalized_counterexample`](../../CQL/Examples/BalancedCounterexample.lean#L20)

## Extra.I.hopf

Argument step · PDF 149–150 · TeX 9497–9536

The exact conditional means and time change yield the analytic gap field, its crossing and directional derivatives, and cubic radial coefficient 247/663552. A direct subcritical Hopf argument gives a nonconstant, transversely repelling gap orbit shrinking uniformly to zero for every sufficiently small positive damping. For every sufficiently large finite sensitivity the same orbit lifts uniquely to a periodic normalized trajectory of period T/β with no forward point limit.

- [`CQL.Examples.BalancedExample.table`](../../CQL/Examples/BalancedTable.lean#L52)
- [`CQL.Examples.BalancedExample.assessment_eq`](../../CQL/Examples/BalancedMeans.lean#L44)
- [`CQL.Examples.BalancedExample.normalized_iff`](../../CQL/Examples/BalancedReduction.lean#L86)
- [`CQL.Examples.BalancedExample.scaled_identity`](../../CQL/Examples/BalancedScale.lean#L40)
- [`CQL.Examples.BalancedExample.scaled_expansion`](../../CQL/Examples/BalancedExpansion.lean#L49)
- [`CQL.Examples.BalancedExample.drift_zero`](../../CQL/Examples/BalancedDrift.lean#L39)
- [`CQL.Examples.BalancedExample.follows`](../../CQL/Examples/BalancedDrift.lean#L75)
- [`CQL.Repelling.analytic_gap`](../../CQL/Repelling/Lift.lean#L26)
- [`CQL.Repelling.jacobian`](../../CQL/Repelling/Crossing.lean#L30)
- [`CQL.Repelling.rotated_linear`](../../CQL/Repelling/Crossing.lean#L16)
- [`CQL.Repelling.jets`](../../CQL/Repelling/Application.lean#L26)
- [`CQL.Repelling.coefficient`](../../CQL/Repelling/Application.lean#L41)
- [`CQL.Repelling.roots`](../../CQL/Repelling/Crossing.lean#L43)
- [`CQL.Repelling.crossing`](../../CQL/Repelling/Crossing.lean#L50)
- [`CQL.Repelling.family_exists`](../../CQL/Repelling/Branch.lean#L21)
- [`CQL.Repelling.Section.derivative_formula`](../../CQL/Repelling/Multiplier.lean#L32)
- [`CQL.Repelling.Section.multiplier`](../../CQL/Repelling/Multiplier.lean#L45)
- [`CQL.Repelling.Family.repels`](../../CQL/Repelling/Orbit.lean#L75)
- [`CQL.Repelling.branch`](../../CQL/Repelling/Application.lean#L49)
- [`CQL.Repelling.small_damping`](../../CQL/Repelling/Application.lean#L67)
- [`CQL.Examples.BalancedExample.periodic_filter`](../../CQL/Examples/BalancedFilter.lean#L65)
- [`CQL.Examples.BalancedExample.unique_lift`](../../CQL/Examples/BalancedLift.lean#L34)
- [`CQL.Repelling.finite_sensitivity`](../../CQL/Repelling/Application.lean#L76)
