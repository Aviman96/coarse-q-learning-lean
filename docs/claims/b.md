# Appendix B

[Theorem index](../THEOREMS.md) · [Assumptions](../ASSUMPTIONS.md) · [Reading guide](../METHODOLOGY.md)

8 named statements · 87 records. PDF numbers count physical pages. TeX and proof locations refer to lines in the 24 December 2026 manuscript. A missing proof range means that the register gives no separate range. Each Lean link opens the cited declaration.

[Theorem B.1](#theorem-b1) · [Lemma B.2](#lemma-b2) · [Lemma B.3](#lemma-b3) · [Lemma B.4](#lemma-b4) · [Lemma B.5](#lemma-b5) · [Theorem B.6](#theorem-b6) · [Corollary B.7](#corollary-b7) · [Lemma B.8](#lemma-b8)

## Setup.B

Context · PDF 60–61 · TeX 2701–2747

Every reduced tree, including zero sensitivity, ties, equal incident extrema and zero aggregate choice. Unused values obey greediness. Fixed-tree outer limit, relative perturbation families, and local Brouwer degree of valuation minus assessment.

- [`CQL.ValuationLimits.support_conditions`](../../CQL/ValuationLimits/Choice.lean#L13)
- [`CQL.ValuationLimits.assessment_system`](../../CQL/ValuationLimits/Choice.lean#L20)
- [`CQL.ValuationLimits.ve_convention`](../../CQL/ValuationLimits/Choice.lean#L36)
- [`CQL.ValuationLimits.zero_frequency`](../../CQL/ValuationLimits/Choice.lean#L44)
- [`CQL.ValuationLimits.fixed_and_outer`](../../CQL/ValuationLimits/Choice.lean#L67)
- [`CQL.ValuationLimits.essential_iff`](../../CQL/ValuationLimits/Persistence.lean#L18)
- [`CQL.ValuationLimits.named_families`](../../CQL/ValuationLimits/Persistence.lean#L36)
- [`CQL.ValuationLimits.degree_convention`](../../CQL/ValuationLimits/Persistence.lean#L45)
- [`CQL.isSVE_iff_existsUnique_pair`](../../CQL/Core/Equilibrium.lean#L77)
- [`CQL.IsSVE.mem_intrinsicInterior`](../../CQL/Core/Equilibrium.lean#L87)
- [`CQL.Degree.index_small`](../../CQL/Degree/RegularTargets.lean#L72)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)

## Theorem B.1

**Equilibrium structure** · `B.1`

PDF 61 · TeX 2749–2792 · Proof 2794–3168

All of B.1 for every fixed reduced tree, including zero and exceptional levels, relative interior, finite fibers, hyperbolicity for both fields off a common finite positive set, analytic continuation, counts, graph dimension and components, component degree and joint essentiality, analytic intervals, full VE pair limits, the exact finite LSVE set and uniform proximity, together with all of (iii) in both generic regimes.

- [`CQL.Structure.equilibrium_structure`](../../CQL/Structure/Equilibrium.lean#L19)

### B.1.zero-fiber

Obligation · PDF 61 · TeX 2751–2753 · Proof 2794–3168

The zero-sensitivity fiber is the singleton with valuation g(0,0), identifying the root used to name the principal component.

- [`CQL.existsUnique_isSVE_zero`](../../CQL/Equilibrium/Elementary.lean#L38)
- [`CQL.sveSet_zero`](../../CQL/Equilibrium/Elementary.lean#L35)

### B.1.item1

Printed part · PDF 61 · TeX 2755–2760 · Proof 2794–3168

All finite fibers are nonempty finite subsets of the relative payoff-box interior. The correspondence is upper hemicontinuous. Both fields are hyperbolic outside a common finite positive exception set. Each regular root has a locally unique analytic continuation, and at each all-regular level the count is odd and locally constant.

- [`CQL.sveSet_nonempty_isCompact`](../../CQL/Equilibrium/Existence.lean#L32)
- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)
- [`CQL.sveSet_subset_intrinsicInterior`](../../CQL/Equilibrium/Elementary.lean#L48)
- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)
- [`CQL.Direct.hyperbolicity_all_trees`](../../CQL/Direct/AllFibers.lean#L55)
- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)
- [`CQL.Regularity.analytic_continuation`](../../CQL/Equilibrium/ContinuationBranch.lean#L88)
- [`CQL.Regularity.odd_count`](../../CQL/Equilibrium/EquilibriumIndex.lean#L89)
- [`CQL.Regularity.locally_constant_count`](../../CQL/Equilibrium/ContinuationFiber.lean#L97)

### B.1.existence

Obligation · PDF 61 · TeX 2755–2756 · Proof 2794–3168

Every finite-sensitivity fiber is nonempty and compact for arbitrary supports and degenerate payoff boxes.

- [`CQL.sveSet_nonempty_isCompact`](../../CQL/Equilibrium/Existence.lean#L32)

### B.1.finite-fibers

Obligation · PDF 61 · TeX 2755–2756 · Proof 2794–3168

The full SVE valuation fiber is finite at every finite sensitivity for arbitrary supported trees and payoffs, including singular fibers.

- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)

### B.1.relative-interior

Obligation · PDF 61 · TeX 2755–2756 · Proof 2794–3168

Every SVE is in the relative interior of the payoff box, allowing any number of collapsed coordinates.

- [`CQL.sveSet_subset_intrinsicInterior`](../../CQL/Equilibrium/Elementary.lean#L48)

### B.1.upper-hemicontinuity

Obligation · PDF 61 · TeX 2756 · Proof 2794–3168

The fixed-tree valuation correspondence is upper hemicontinuous in nonnegative sensitivity, including the endpoint zero.

- [`CQL.upperHemicontinuous_sveSet`](../../CQL/Equilibrium/Elementary.lean#L152)
- [`CQL.isCompact_sveGraph_slice`](../../CQL/Equilibrium/Elementary.lean#L141)

### B.1.exceptional-levels

Obligation · PDF 61 · TeX 2757–2758 · Proof 2794–3168

For each tree a finite subset of the positive half-line gives simultaneous hyperbolicity of the normalized and intrinsic joint linearizations at every SVE off that set, including zero.

- [`CQL.Direct.hyperbolicity_all_trees`](../../CQL/Direct/AllFibers.lean#L55)

### B.1.analytic-continuation

Obligation · PDF 61 · TeX 2758–2759 · Proof 2794–3168

At each regular root the local solution graph in sensitivity has a real analytic extension and is unique in a fixed valuation neighborhood. At zero its equilibrium property is one-sided.

- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)
- [`CQL.Regularity.analytic_continuation`](../../CQL/Equilibrium/ContinuationBranch.lean#L88)

### B.1.locally-constant

Obligation · PDF 61 · TeX 2759–2760 · Proof 2794–3168

Each all-regular level on every tree admits a relative neighborhood where the original finite root labels continue injectively and exhaust the fiber, preserving the count. No external geometry hypothesis enters.

- [`CQL.Regularity.locally_constant_count`](../../CQL/Equilibrium/ContinuationFiber.lean#L97)
- [`CQL.Regularity.parameter_continuation`](../../CQL/Equilibrium/ContinuationFiber.lean#L58)

### B.1.odd-count

Obligation · PDF 61 · TeX 2759–2760 · Proof 2794–3168

For each fixed reduced tree and finite β ≥ 0 with all SVE regular at β, the number of distinct SVE valuations is odd. This includes collapsed payoff intervals.

- [`CQL.Regularity.finite_of_regular`](../../CQL/Equilibrium/RegularFibers.lean#L52)
- [`CQL.Regularity.odd_count`](../../CQL/Equilibrium/EquilibriumIndex.lean#L89)

### B.1.item2

Printed part · PDF 61 · TeX 2761–2776 · Proof 2794–3168

The full graph has dimension one and finitely many path-connected components. The component degree identity and joint principal essentiality hold at every level. Disjoint analytic sections exhaust each regular interval. Valuations and logit profiles on the final interval converge to VE pairs, the LSVE set is exactly the finite nonempty range of limiting valuations, and the supremum distance of the entire fiber to this set tends to zero.

- [`CQL.Direct.equilibriumGraph`](../../CQL/Direct/GraphDimension.lean#L25)
- [`CQL.Direct.graph_coordinate_dimension`](../../CQL/Direct/GraphDimension.lean#L99)
- [`CQL.Direct.graph_dimension`](../../CQL/Direct/GraphDimension.lean#L79)
- [`CQL.Direct.connected_components`](../../CQL/Direct/ConnectedComponents.lean#L19)
- [`CQL.Degree.equilibriumIndex`](../../CQL/Degree/Persistence.lean#L43)
- [`CQL.Degree.index_small`](../../CQL/Degree/RegularTargets.lean#L72)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)
- [`CQL.Degree.regular_rule`](../../CQL/Degree/Persistence.lean#L52)
- [`CQL.Degree.indexSum`](../../CQL/Degree/Trace.lean#L27)
- [`CQL.Degree.principal`](../../CQL/Degree/Principal.lean#L48)
- [`CQL.Degree.index_zero`](../../CQL/Degree/Application.lean#L20)
- [`CQL.Degree.component_degree`](../../CQL/Degree/Application.lean#L38)
- [`CQL.Degree.principal_nonzero`](../../CQL/Degree/Application.lean#L54)
- [`CQL.Degree.essential`](../../CQL/Degree/Persistence.lean#L69)
- [`CQL.Degree.principal_essential`](../../CQL/Degree/Application.lean#L67)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)
- [`CQL.Direct.analytic_intervals`](../../CQL/Direct/HighBranches.lean#L24)
- [`CQL.Tail.Sections`](../../CQL/Equilibrium/FinalInterval.lean#L37)
- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)
- [`CQL.Tail.Converges`](../../CQL/Equilibrium/TailPairs.lean#L22)
- [`CQL.Direct.continuous_tail_limits`](../../CQL/Direct/TailLimits.lean#L45)
- [`CQL.lsveSet_nonempty_isCompact_and_tendsto`](../../CQL/Equilibrium/Existence.lean#L49)

### B.1.components

Obligation · PDF 61 · TeX 2761–2762 · Proof 2794–3168

The entire SVE graph has finitely many connected components, each equal to the path component of any of its points.

- [`CQL.Direct.connected_components`](../../CQL/Direct/ConnectedComponents.lean#L19)

### B.1.dimension

Obligation · PDF 61 · TeX 2761–2762 · Proof 2794–3168

The graph over all nonnegative finite sensitivities of every fixed tree has dimension one. Sensitivity projects onto the entire ray, and every projection to two or more coordinates has empty interior. The Hausdorff dimension is one.

- [`CQL.Direct.graph_coordinate_dimension`](../../CQL/Direct/GraphDimension.lean#L99)
- [`CQL.Direct.graph_dimension`](../../CQL/Direct/GraphDimension.lean#L79)
- [`CQL.Direct.sensitivity_image`](../../CQL/Direct/GraphDimension.lean#L28)

### B.1.component-degree

Obligation · PDF 61 · TeX 2762–2768 · Proof 2794–3168

For every full graph component and every finite nonnegative sensitivity, the sum of local Brouwer degrees of valuation minus assessment on that slice is one on the principal component and zero elsewhere. Singular roots and empty slices are included.

- [`CQL.Degree.equilibriumIndex`](../../CQL/Degree/Persistence.lean#L43)
- [`CQL.Degree.index_small`](../../CQL/Degree/RegularTargets.lean#L72)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)
- [`CQL.Degree.regular_rule`](../../CQL/Degree/Persistence.lean#L52)
- [`CQL.Degree.indexSum`](../../CQL/Degree/Trace.lean#L27)
- [`CQL.Degree.principal`](../../CQL/Degree/Principal.lean#L48)
- [`CQL.Degree.index_zero`](../../CQL/Degree/Application.lean#L20)
- [`CQL.Degree.component_degree`](../../CQL/Degree/Application.lean#L38)

### B.1.principal-essential

Obligation · PDF 61 · TeX 2769–2770 · Proof 2794–3168

At every finite nonnegative sensitivity a principal root of nonzero index persists in each valuation neighborhood under all sufficiently small joint changes of the positive mass vector, incidence payoffs and sensitivity on the same support. No component constraint is imposed on the perturbed root.

- [`CQL.Degree.principal_nonzero`](../../CQL/Degree/Application.lean#L54)
- [`CQL.Degree.essential`](../../CQL/Degree/Persistence.lean#L69)
- [`CQL.Degree.principal_essential`](../../CQL/Degree/Application.lean#L67)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)

### B.1.interval-branches

Obligation · PDF 61 · TeX 2771–2773 · Proof 2794–3168

For the finite set of nonhyperbolic levels, every nonempty open interval in its positive complement admits disjoint real-analytic sections exhausting each fiber on that entire interval.

- [`CQL.Direct.analytic_intervals`](../../CQL/Direct/HighBranches.lean#L24)

### B.1.limiting-pairs

Obligation · PDF 61 · TeX 2773–2775 · Proof 2794–3168

Every limiting pair satisfies greedy support and multiplied VE balance, including zero limiting selection mass. Each LSVE therefore belongs to the ordinary VE valuation set.

- [`CQL.isVE_of_tendsto_logitProfile`](../../CQL/Equilibrium/HighSensitivity.lean#L52)
- [`CQL.lsveSet_subset_veSet`](../../CQL/Equilibrium/HighSensitivity.lean#L91)

### B.1.branch-limits

Obligation · PDF 61 · TeX 2773–2774 · Proof 2794–3168

Every branch on the whole unbounded interval has limits of valuations and supported logit profiles forming a VE pair, even when some limiting selection mass is zero.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)
- [`CQL.Direct.continuous_tail_limits`](../../CQL/Direct/TailLimits.lean#L45)

### B.1.finite-limits

Obligation · PDF 61 · TeX 2774–2775 · Proof 2794–3168

All and only the tail valuation limits form the finite LSVE set, for each fixed tree and allowing repeated limits.

- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)

### B.1.nonempty-limits

Obligation · PDF 61 · TeX 2774–2775 · Proof 2794–3168

The fixed-tree LSVE set is nonempty and compact with no genericity restriction.

- [`CQL.lsveSet_nonempty_isCompact_and_tendsto`](../../CQL/Equilibrium/Existence.lean#L49)

### B.1.uniform-proximity

Obligation · PDF 61 · TeX 2775–2776 · Proof 2794–3168

The one-sided supremum distance from the finite-sensitivity fiber to the LSVE set tends to zero uniformly over the entire fiber.

- [`CQL.lsveSet_nonempty_isCompact_and_tendsto`](../../CQL/Equilibrium/Existence.lean#L49)
- [`CQL.eventually_near_lsveSet`](../../CQL/Equilibrium/HighSensitivity.lean#L171)

### B.1.item3

Printed part · PDF 61 · TeX 2777–2790 · Proof 2794–3168

One comeager full-measure set jointly and one at each fixed positive mass vector, each simultaneous at all finite sensitivities. The analytic manifold, unique boundary, Morse projection, folds and both saddle-nodes, distinct critical levels for connected competition, principal and paired ends with indices and principal limit, and all four essentiality equivalences hold together.

- [`CQL.Structure.item_three`](../../CQL/Structure/Generic.lean#L41)

### B.1.morse-projection

Obligation · PDF 61 · TeX 2777–2781 · Proof 2794–3168

In both generic regimes, the projection derivative is one in regular charts, including the boundary chart. At singular points it is zero with nonzero second derivative in an analytic coordinate. Thus the critical points are precisely singular SVE and all are Morse.

- [`CQL.Folds.fixed_folds`](../../CQL/Folds/GenericFolds.lean#L91)
- [`CQL.Folds.joint_folds`](../../CQL/Folds/GenericFolds.lean#L85)
- [`CQL.Folds.Good.morse`](../../CQL/Folds/GenericFolds.lean#L72)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Folds.coordinate_transition`](../../CQL/Folds/Manifold.lean#L49)
- [`CQL.Folds.state_regular`](../../CQL/Folds/SingularTest.lean#L38)
- [`CQL.Regularity.regularAt_iff_residual`](../../CQL/Equilibrium/ContinuationBranch.lean#L40)

### B.1.fixed-mass-manifold

Obligation · PDF 61 · TeX 2777–2780 · Proof 2794–3168

At every fixed admissible mass, one residual conull payoff set works for all finite sensitivities. The SVE graph has real-analytic interval charts at positive sensitivity and one analytic half-interval chart at its unique zero point.

- [`CQL.Folds.fixed_folds`](../../CQL/Folds/GenericFolds.lean#L91)
- [`CQL.Folds.mem_graph`](../../CQL/Folds/LocalCoordinates.lean#L23)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Folds.coordinate_transition`](../../CQL/Folds/Manifold.lean#L49)
- [`CQL.Folds.regular_coordinate`](../../CQL/Folds/LocalCoordinates.lean#L41)
- [`CQL.Folds.fold_coordinate`](../../CQL/Folds/Manifold.lean#L53)

### B.1.joint-manifold

Obligation · PDF 61 · TeX 2777–2780 · Proof 2794–3168

One residual set of full affine measure on the open mass simplex times all incidence payoffs gives an embedded real-analytic curve for all finite sensitivities. The sole boundary point is the unique SVE at zero.

- [`CQL.Folds.joint_folds`](../../CQL/Folds/GenericFolds.lean#L85)
- [`CQL.Folds.good_residual`](../../CQL/Folds/JointTransfer.lean#L19)
- [`CQL.Folds.good_null`](../../CQL/Folds/JointTransfer.lean#L26)
- [`CQL.Folds.mem_graph`](../../CQL/Folds/LocalCoordinates.lean#L23)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Folds.coordinate_transition`](../../CQL/Folds/Manifold.lean#L49)

### B.1.joint-saddle-node

Obligation · PDF 61 · TeX 2781–2782 · Proof 2794–3168

In both generic regimes simultaneously at all finite sensitivities, the corresponding physical equilibrium is a nondegenerate saddle-node of the joint field in its relative zero-sum frequency chart.

- [`CQL.Saddle.fixed_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L29)
- [`CQL.Saddle.joint_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L35)
- [`CQL.Saddle.physical_eq`](../../CQL/Saddle/JointFamily.lean#L33)
- [`CQL.Saddle.physical_embedded`](../../CQL/Saddle/JointFamily.lean#L43)
- [`CQL.Saddle.chart_lift`](../../CQL/Saddle/Lift.lean#L61)

### B.1.nondegenerate-folds

Obligation · PDF 61 · TeX 2781–2782 · Proof 2794–3168

In both generic regimes each singular SVE admits an analytic inverse for the augmented residual and state determinant. Along its determinant coordinate the sensitivity has a nondegenerate extremum with the local two-root and zero-root alternatives.

- [`CQL.Folds.fixed_folds`](../../CQL/Folds/GenericFolds.lean#L91)
- [`CQL.Folds.joint_folds`](../../CQL/Folds/GenericFolds.lean#L85)
- [`CQL.Folds.singular_chart`](../../CQL/Folds/SingularTest.lean#L58)
- [`CQL.Folds.exists_cramer_chart`](../../CQL/Folds/Cramer.lean#L117)
- [`CQL.Folds.pair_at`](../../CQL/Folds/GenericFolds.lean#L43)

### B.1.normalized-saddle-node

Obligation · PDF 61 · TeX 2781–2782 · Proof 2794–3168

For each fixed mass vector and jointly, on a comeager set of full measure simultaneously for every finite sensitivity, each singular SVE is a nondegenerate saddle-node of the normalized field.

- [`CQL.Saddle.fixed_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L29)
- [`CQL.Saddle.joint_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L35)
- [`CQL.Saddle.normalized_eq`](../../CQL/Saddle/Normalized.lean#L27)

### B.1.distinct-critical-values

Obligation · PDF 61 · TeX 2783–2784 · Proof 2794–3168

With connected competition all distinct critical points have different sensitivities, simultaneously at every finite sensitivity, generically both jointly and in unrestricted incidence payoffs at each fixed mass vector.

- [`CQL.Critical.fixed_graph`](../../CQL/Critical/GenericCritical.lean#L42)
- [`CQL.Critical.joint_graph`](../../CQL/Critical/GenericCritical.lean#L55)
- [`CQL.Critical.distinct_levels`](../../CQL/Critical/GenericCritical.lean#L27)

### B.1.principal-index

Obligation · PDF 61 · TeX 2784–2785 · Proof 2794–3168

In both generic regimes the unique high principal point has local Brouwer index +1 for valuation minus assessment at every level above the common cutoff.

- [`CQL.Ends.fixed_ends`](../../CQL/Ends/Main.lean#L50)
- [`CQL.Ends.joint_ends`](../../CQL/Ends/Main.lean#L56)
- [`CQL.Ends.GenericEnds.principal`](../../CQL/Ends/Main.lean#L63)
- [`CQL.Ends.principal_slice`](../../CQL/Ends/Counting.lean#L61)

### B.1.principal-tail

Obligation · PDF 61 · TeX 2784–2785 · Proof 2794–3168

In both generic regimes one real-analytic branch exhausts the principal component at every sufficiently high sensitivity. Its valuations and full logit profiles converge to a unique VE pair along every escaping principal sequence.

- [`CQL.Ends.fixed_ends`](../../CQL/Ends/Main.lean#L50)
- [`CQL.Ends.joint_ends`](../../CQL/Ends/Main.lean#L56)
- [`CQL.Ends.GenericEnds.principal`](../../CQL/Ends/Main.lean#L63)
- [`CQL.Ends.unique_principal_limit`](../../CQL/Ends/Main.lean#L25)

### B.1.other-tails

Obligation · PDF 61 · TeX 2785–2786 · Proof 2794–3168

In both generic regimes every other unbounded component has exactly two disjoint exhaustive analytic branches on the same final interval. Their indices are +1 and −1 throughout and each converges to a VE pair.

- [`CQL.Ends.fixed_ends`](../../CQL/Ends/Main.lean#L50)
- [`CQL.Ends.joint_ends`](../../CQL/Ends/Main.lean#L56)
- [`CQL.Ends.tails`](../../CQL/Ends/Classification.lean#L143)
- [`CQL.Ends.Component.paired_tail`](../../CQL/Ends/Classification.lean#L109)
- [`CQL.Ends.Component.high_iff`](../../CQL/Ends/Branch.lean#L88)

### B.1.essential-joint

Obligation · PDF 61 · TeX 2788–2790 · Proof 2794–3168

In both generic regimes simultaneously at all finite sensitivities and SVE, persistence under joint admissible changes of the law, incidence payoffs and sensitivity on fixed support is equivalent to regularity and to nonzero local index.

- [`CQL.FoldIndex.fixed_tests`](../../CQL/FoldIndex/Tests.lean#L44)
- [`CQL.FoldIndex.joint_tests`](../../CQL/FoldIndex/Tests.lean#L50)
- [`CQL.FoldIndex.joint_iff`](../../CQL/FoldIndex/Sensitivity.lean#L42)
- [`CQL.FoldIndex.index_iff`](../../CQL/FoldIndex/Sensitivity.lean#L38)

### B.1.essential-mass

Obligation · PDF 61 · TeX 2788–2790 · Proof 2794–3168

In both generic regimes at every finite sensitivity and every SVE, persistence under arbitrary small changes of the positive normalized menu law alone on the same support is equivalent to regularity and to nonzero local index. This includes variation of the law from each fixed-law generic base.

- [`CQL.FoldIndex.fixed_tests`](../../CQL/FoldIndex/Tests.lean#L44)
- [`CQL.FoldIndex.joint_tests`](../../CQL/FoldIndex/Tests.lean#L50)
- [`CQL.FoldIndex.mass_iff`](../../CQL/FoldIndex/TiltPath.lean#L33)
- [`CQL.FoldIndex.index_iff`](../../CQL/FoldIndex/Sensitivity.lean#L38)

### B.1.essential-payoff

Obligation · PDF 61 · TeX 2788–2790 · Proof 2794–3168

In both generic regimes simultaneously at all finite sensitivities and SVE, persistence under every sufficiently small change of incidence payoffs alone at the fixed law and sensitivity is equivalent to regularity and to nonzero local index.

- [`CQL.FoldIndex.fixed_tests`](../../CQL/FoldIndex/Tests.lean#L44)
- [`CQL.FoldIndex.joint_tests`](../../CQL/FoldIndex/Tests.lean#L50)
- [`CQL.FoldIndex.payoff_iff`](../../CQL/FoldIndex/Payoff.lean#L59)
- [`CQL.FoldIndex.index_iff`](../../CQL/FoldIndex/Sensitivity.lean#L38)

### B.1.essential-sensitivity

Obligation · PDF 61 · TeX 2788–2790 · Proof 2794–3168

On one comeager conull set in each regime, jointly and for each fixed law, at every finite sensitivity and every SVE, persistence under sensitivity-only changes in the nonnegative half-line is equivalent to regularity and to nonzero local index.

- [`CQL.FoldIndex.fixed_tests`](../../CQL/FoldIndex/Tests.lean#L44)
- [`CQL.FoldIndex.joint_tests`](../../CQL/FoldIndex/Tests.lean#L50)
- [`CQL.FoldIndex.sensitivity_iff`](../../CQL/FoldIndex/Sensitivity.lean#L47)
- [`CQL.FoldIndex.index_iff`](../../CQL/FoldIndex/Sensitivity.lean#L38)

## Extra.B.geometry

Argument step · PDF 61–62 · TeX 2795–2906

For every reduced tree, all finite fibers, finite exceptional sensitivities, regular continuation and counts, ambient degree one, graph dimension and path-connected components, the index formula on all moving slices and joint persistence of a principal root follow unconditionally. Countability and direct projection replace the separate Extra.B.arcs derivation.

- [`CQL.ComponentGeometry.geometry`](../../CQL/ComponentGeometry/Application.lean#L99)
- [`CQL.ComponentGeometry.path_degree`](../../CQL/ComponentGeometry/Homotopy.lean#L58)
- [`CQL.ComponentGeometry.degreeOn_correct`](../../CQL/ComponentGeometry/Degree.lean#L108)
- [`CQL.ComponentGeometry.regular_sign_sum`](../../CQL/ComponentGeometry/Regular.lean#L32)
- [`CQL.ComponentGeometry.moving_domains`](../../CQL/ComponentGeometry/Application.lean#L43)
- [`CQL.ComponentGeometry.component_formula`](../../CQL/ComponentGeometry/Excision.lean#L115)
- [`CQL.ComponentGeometry.principal_persistence`](../../CQL/ComponentGeometry/Application.lean#L26)

## Extra.B.ambient

Argument step · PDF 61 · TeX 2811–2822

For every tree and finite sensitivity the ambient degree of valuation minus assessment on the specified enlarged open box equals +1 as the sum of local Brouwer indices, including singular slices and collapsed payoff axes. The displayed homotopy avoids all boundary zeros.

- [`CQL.FoldIndex.outerBox_open`](../../CQL/FoldIndex/Total.lean#L25)
- [`CQL.FoldIndex.payoff_subset`](../../CQL/FoldIndex/Total.lean#L30)
- [`CQL.FoldIndex.clear_frontier`](../../CQL/FoldIndex/Total.lean#L34)
- [`CQL.FoldIndex.ambient_degree`](../../CQL/FoldIndex/Total.lean#L44)
- [`CQL.FoldIndex.total_degree`](../../CQL/FoldIndex/Total.lean#L58)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)

## Extra.B.arcs

Support · PDF 61–62 · TeX 2824–2882

For each fixed reduced tree the rational logit and response identities, functional transcendence on nonconstant analytic equilibrium arcs including constant scores and meromorphic coefficient germs, finite fibers, finite full Kronecker-sum determinant locus and its positive projection, hyperbolicity of both fields outside that projection, regular continuation, zero endpoint, local exhaustion and odd count hold by an alternative unconditional proof. The determinant test is necessary for nonhyperbolicity. No general cell decomposition or full Ax theorem is claimed.

- [`CQL.ExceptionalArcs.graph_term`](../../CQL/ExceptionalArcs/Locus.lean#L41)
- [`CQL.ExceptionalArcs.denominators`](../../CQL/ExceptionalArcs/Weights.lean#L37)
- [`CQL.ExceptionalArcs.share_weights`](../../CQL/ExceptionalArcs/Weights.lean#L26)
- [`CQL.ExceptionalArcs.rational_formula`](../../CQL/ExceptionalArcs/Weights.lean#L46)
- [`CQL.ExceptionalArcs.G_quotient`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L45)
- [`CQL.ExceptionalArcs.equilibrium_weights`](../../CQL/ExceptionalArcs/Weights.lean#L64)
- [`CQL.ExceptionalArcs.G_differentiable`](../../CQL/ExceptionalArcs/Weights.lean#L72)
- [`CQL.ExceptionalArcs.response_formula`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L54)
- [`CQL.ExceptionalArcs.response_quotient`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L70)
- [`CQL.ExceptionalArcs.jacobian`](../../CQL/ExceptionalArcs/Weights.lean#L106)
- [`CQL.ExceptionalArcs.algebraic_pairs_countable`](../../CQL/ExceptionalArcs/Transcendence.lean#L42)
- [`CQL.ExceptionalArcs.Arc.frequently_transcendental`](../../CQL/ExceptionalArcs/Transcendence.lean#L103)
- [`CQL.ExceptionalArcs.Arc.rational_relation`](../../CQL/ExceptionalArcs/Relations.lean#L131)
- [`CQL.ExceptionalArcs.Arc.rational_germ`](../../CQL/ExceptionalArcs/Germs.lean#L42)
- [`CQL.ExceptionalArcs.Arc.no_fixed_sensitivity`](../../CQL/ExceptionalArcs/Transcendence.lean#L112)
- [`CQL.ExceptionalArcs.imaginary_root_test`](../../CQL/ExceptionalArcs/Kronecker.lean#L65)
- [`CQL.ExceptionalArcs.testDet_of_imaginary_root`](../../CQL/ExceptionalArcs/Pencil.lean#L93)
- [`CQL.ExceptionalArcs.functional_constant`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L87)
- [`CQL.ExceptionalArcs.functional_coefficient`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L91)
- [`CQL.ExceptionalArcs.functional_evaluation`](../../CQL/ExceptionalArcs/FunctionalPolynomial.lean#L95)
- [`CQL.ExceptionalArcs.testDet_algebraic`](../../CQL/ExceptionalArcs/Pencil.lean#L80)
- [`CQL.ExceptionalArcs.Arc.frequently_det_ne`](../../CQL/ExceptionalArcs/Locus.lean#L33)
- [`CQL.ExceptionalArcs.locus_term`](../../CQL/ExceptionalArcs/Locus.lean#L55)
- [`CQL.ExceptionalArcs.locus_iff`](../../CQL/ExceptionalArcs/Locus.lean#L60)
- [`CQL.ExceptionalArcs.levels_projection`](../../CQL/ExceptionalArcs/Locus.lean#L65)
- [`CQL.ExceptionalArcs.locus_finite`](../../CQL/ExceptionalArcs/Locus.lean#L78)
- [`CQL.ExceptionalArcs.exceptional_subset`](../../CQL/ExceptionalArcs/Locus.lean#L94)
- [`CQL.ExceptionalArcs.testDet_zero_sensitivity`](../../CQL/ExceptionalArcs/Pencil.lean#L88)
- [`CQL.ExceptionalArcs.finite_equilibria`](../../CQL/ExceptionalArcs/Application.lean#L24)
- [`CQL.ExceptionalArcs.exceptional_levels`](../../CQL/ExceptionalArcs/Application.lean#L33)
- [`CQL.ExceptionalArcs.regular_root`](../../CQL/ExceptionalArcs/Application.lean#L47)
- [`CQL.ExceptionalArcs.regular_level`](../../CQL/ExceptionalArcs/Application.lean#L59)
- [`CQL.ExceptionalArcs.zero_branch`](../../CQL/ExceptionalArcs/Application.lean#L82)

## Extra.B.hyper

Argument step · PDF 61–62 · TeX 2824–2882

The exact projection of equilibria with a normalized imaginary-axis root is finite for every tree. Singular levels are included and the relative joint field has the same hyperbolicity outside this set.

- [`CQL.ExpTangent.exceptional_projection`](../../CQL/Equilibrium/ExceptionalProjection.lean#L69)
- [`CQL.ExpTangent.countable_exceptional`](../../CQL/Equilibrium/ExceptionalCount.lean#L61)
- [`CQL.ExpTangent.regular_outside`](../../CQL/Equilibrium/RegularOutside.lean#L35)
- [`CQL.Direct.finite_exceptional`](../../CQL/Direct/AllFibers.lean#L49)
- [`CQL.Direct.hyperbolicity_all_trees`](../../CQL/Direct/AllFibers.lean#L55)

## Extra.B.degree

Support · PDF 62 · TeX 2884–2906

The graph and component claims, constancy of each component sum through exceptional levels, nonzero principal witness and joint persistence follow by signed counts on disjoint isolating balls and comparison at nearby regular sensitivities. This is an alternative proof of the passage's conclusions.

- [`CQL.Direct.equilibriumGraph`](../../CQL/Direct/GraphDimension.lean#L25)
- [`CQL.Direct.graph_coordinate_dimension`](../../CQL/Direct/GraphDimension.lean#L99)
- [`CQL.Direct.graph_dimension`](../../CQL/Direct/GraphDimension.lean#L79)
- [`CQL.Direct.connected_components`](../../CQL/Direct/ConnectedComponents.lean#L19)
- [`CQL.Direct.finite_all_fibers`](../../CQL/Direct/AllFibers.lean#L31)
- [`CQL.sveSet_nonempty_isCompact`](../../CQL/Equilibrium/Existence.lean#L32)
- [`CQL.isCompact_sveGraph_slice`](../../CQL/Equilibrium/Elementary.lean#L141)
- [`CQL.Degree.graph_closed`](../../CQL/Degree/Principal.lean#L21)
- [`CQL.Degree.component_near`](../../CQL/Degree/Principal.lean#L26)
- [`CQL.Degree.component_label`](../../CQL/Degree/Principal.lean#L55)
- [`CQL.Degree.Label.window`](../../CQL/Degree/Trace.lean#L55)
- [`CQL.Degree.Label.nearby`](../../CQL/Degree/Trace.lean#L72)
- [`CQL.Degree.Label.constancy`](../../CQL/Degree/ComponentDegree.lean#L33)
- [`CQL.Degree.Label.invariant`](../../CQL/Degree/ComponentDegree.lean#L41)
- [`CQL.Degree.family_close`](../../CQL/Degree/Persistence.lean#L23)
- [`CQL.Degree.index_certificate`](../../CQL/Degree/RegularTargets.lean#L42)
- [`CQL.Degree.near_regular_targets`](../../CQL/Degree/LocalDegree.lean#L65)
- [`CQL.Degree.equilibriumIndex`](../../CQL/Degree/Persistence.lean#L43)
- [`CQL.Degree.index_small`](../../CQL/Degree/RegularTargets.lean#L72)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)
- [`CQL.Degree.regular_rule`](../../CQL/Degree/Persistence.lean#L52)
- [`CQL.Degree.indexSum`](../../CQL/Degree/Trace.lean#L27)
- [`CQL.Degree.principal`](../../CQL/Degree/Principal.lean#L48)
- [`CQL.Degree.index_zero`](../../CQL/Degree/Application.lean#L20)
- [`CQL.Degree.component_degree`](../../CQL/Degree/Application.lean#L38)
- [`CQL.Degree.principal_nonzero`](../../CQL/Degree/Application.lean#L54)
- [`CQL.Degree.essential`](../../CQL/Degree/Persistence.lean#L69)
- [`CQL.Degree.principal_essential`](../../CQL/Degree/Application.lean#L67)
- [`CQL.parametersHomeomorphProd`](../../CQL/Core/ParameterSpace.lean#L169)

## Extra.B.closest

Argument step · PDF 62–63 · TeX 2908–2929

All regular intervals outside the finite exceptional set and every fixed tree. Simultaneous valuation and logit limits exhaust the limiting pairs. Greediness, zero-mass balance, closed projection and uniform distance hold. Direct convergence proof and separate finite description of the component graphs.

- [`CQL.ValuationLimits.connected_sheets`](../../CQL/ValuationLimits/Branches.lean#L73)
- [`CQL.ValuationLimits.exact_pairs`](../../CQL/ValuationLimits/Branches.lean#L23)
- [`CQL.ValuationLimits.projected_limits`](../../CQL/ValuationLimits/Branches.lean#L50)
- [`CQL.ValuationLimits.finite_pairs`](../../CQL/ValuationLimits/Branches.lean#L55)
- [`CQL.ValuationLimits.pair_conventions`](../../CQL/ValuationLimits/Branches.lean#L60)
- [`CQL.ValuationLimits.closest`](../../CQL/ValuationLimits/Branches.lean#L85)
- [`CQL.Direct.analytic_intervals`](../../CQL/Direct/HighBranches.lean#L24)
- [`CQL.Direct.high_branches`](../../CQL/Direct/HighBranches.lean#L35)
- [`CQL.Direct.continuous_tail_limits`](../../CQL/Direct/TailLimits.lean#L45)
- [`CQL.isVE_of_tendsto_logitProfile`](../../CQL/Equilibrium/HighSensitivity.lean#L52)
- [`CQL.exists_subseq_isLSVE_isVE`](../../CQL/Equilibrium/HighSensitivity.lean#L74)
- [`CQL.ExpTangent.residual_term`](../../CQL/Equilibrium/FiberProjection.lean#L33)
- [`CQL.ExpTangent.residual_zero`](../../CQL/Equilibrium/FiberProjection.lean#L27)
- [`CQL.ExpTangent.probability_term`](../../CQL/Equilibrium/FiberProjection.lean#L66)
- [`CQL.Projection.unary_projection`](../../CQL/Projection/Projection.lean#L21)

## Extra.B.sard

Argument step · PDF 63 · TeX 2931–2956

Both parameter regimes on every fixed support. The universal analytic manifold has dimension d+1. The projection is regular exactly by (B.8), with null, nowhere dense, lower-dimensional exponential critical values. Every regular fiber is an embedded analytic curve through its unique zero-sensitivity boundary point. The transfer applies to finite existential exponential tests. Later exceptional loci and bifurcations are separate.

- [`CQL.RegularParameters.fixed_parameters`](../../CQL/RegularParameters/Application.lean#L98)
- [`CQL.RegularParameters.joint_parameters`](../../CQL/RegularParameters/Application.lean#L104)
- [`CQL.RegularParameters.Regime.lift_iff`](../../CQL/RegularParameters/Charts.lean#L155)
- [`CQL.RegularParameters.projectionDerivative_curve`](../../CQL/RegularParameters/Geometry.lean#L146)
- [`CQL.RegularParameters.Regime.bad_iff`](../../CQL/RegularParameters/Charts.lean#L174)
- [`CQL.RegularParameters.bad_image`](../../CQL/RegularParameters/Encoding.lean#L44)
- [`CQL.RegularParameters.term_test`](../../CQL/RegularParameters/Projection.lean#L35)
- [`CQL.RegularParameters.null_test`](../../CQL/RegularParameters/Projection.lean#L212)
- [`CQL.RegularParameters.finite_null_tests`](../../CQL/RegularParameters/Projection.lean#L224)
- [`CQL.RegularParameters.generic_fixed`](../../CQL/RegularParameters/Application.lean#L114)
- [`CQL.RegularParameters.generic_joint`](../../CQL/RegularParameters/Application.lean#L144)
- [`CQL.RegularParameters.joint_relative`](../../CQL/RegularParameters/Application.lean#L126)

## Extra.B.folds

Support · PDF 63–64 · TeX 2958–3007

On both generic parameter spaces the critical points are exactly the singular SVE. Each has a nondegenerate analytic fold, zero local index and a nearby pair with opposite indices on one side and no local roots on the other. The fold set is finite. The proof uses the augmented determinant chart.

- [`CQL.FoldIndex.fixed_tests`](../../CQL/FoldIndex/Tests.lean#L44)
- [`CQL.FoldIndex.joint_tests`](../../CQL/FoldIndex/Tests.lean#L50)
- [`CQL.FoldIndex.fold_index`](../../CQL/FoldIndex/Sensitivity.lean#L33)
- [`CQL.FoldIndex.singular_finite`](../../CQL/FoldIndex/Finiteness.lean#L24)
- [`CQL.Folds.Coordinate.neighborhoods`](../../CQL/Folds/Manifold.lean#L23)
- [`CQL.Degree.regular_rule`](../../CQL/Degree/Persistence.lean#L52)

## Extra.B.perturb

Support · PDF 64 · TeX 3009–3036

On a Morse graph each fold admits arbitrarily small root-removing changes of sensitivity, incidence payoffs or normalized positive menu probabilities separately, with fixed support. Explicit analytic paths and uniform exclusion in a valuation neighborhood implement the perturbation argument. Nonzero index gives joint persistence.

- [`CQL.FoldIndex.matching`](../../CQL/FoldIndex/Matching.lean#L27)
- [`CQL.FoldIndex.path_test`](../../CQL/FoldIndex/Joint.lean#L47)
- [`CQL.FoldIndex.shift_match`](../../CQL/FoldIndex/Payoff.lean#L41)
- [`CQL.FoldIndex.tilted_match`](../../CQL/FoldIndex/Tilting.lean#L64)
- [`CQL.FoldIndex.payoff_removes`](../../CQL/FoldIndex/Payoff.lean#L46)
- [`CQL.FoldIndex.mass_removes`](../../CQL/FoldIndex/TiltPath.lean#L22)
- [`CQL.FoldIndex.sensitivity_removes`](../../CQL/FoldIndex/Sensitivity.lean#L20)
- [`CQL.FoldIndex.essential_of_index`](../../CQL/FoldIndex/Families.lean#L63)

## Extra.B.determinant

Support · PDF 64–65 · TeX 3038–3081

Component restriction and normalization, singular-point denominator separation at every sensitivity in both genericity regimes, active row forms and connectivity, complex irreducibility of each nonconstant block at separated bases, and the coprime codimension and varying-base null-image argument by coordinate projections and smooth reconstruction. No disposition of the subsequent critical-value or bifurcation passages.

- [`CQL.BlockDeterminants.whole_menu`](../../CQL/BlockDeterminants/Components.lean#L53)
- [`CQL.BlockDeterminants.original_iff`](../../CQL/BlockDeterminants/Support.lean#L60)
- [`CQL.BlockDeterminants.connected_local`](../../CQL/BlockDeterminants/Support.lean#L95)
- [`CQL.BlockDeterminants.block_weight`](../../CQL/BlockDeterminants/Normalize.lean#L68)
- [`CQL.BlockDeterminants.block_assessment`](../../CQL/BlockDeterminants/Normalize.lean#L77)
- [`CQL.BlockDeterminants.rescale_assessment`](../../CQL/BlockDeterminants/Normalize.lean#L87)
- [`CQL.BlockDeterminants.sve_blocks`](../../CQL/BlockDeterminants/Normalize.lean#L99)
- [`CQL.BlockDeterminants.block_jacobian`](../../CQL/BlockDeterminants/Normalize.lean#L110)
- [`CQL.BlockDeterminants.off_block`](../../CQL/BlockDeterminants/Normalize.lean#L122)
- [`CQL.BlockDeterminants.residual_product`](../../CQL/BlockDeterminants/Normalize.lean#L130)
- [`CQL.BlockDeterminants.polynomial_block_product`](../../CQL/BlockDeterminants/Forms.lean#L114)
- [`CQL.BlockDeterminants.recover_extract`](../../CQL/BlockDeterminants/Coordinates.lean#L146)
- [`CQL.BlockDeterminants.recover_sve`](../../CQL/BlockDeterminants/Coordinates.lean#L168)
- [`CQL.BlockDeterminants.extract_recover`](../../CQL/BlockDeterminants/Coordinates.lean#L178)
- [`CQL.BlockDeterminants.response_actual`](../../CQL/BlockDeterminants/Derivative.lean#L59)
- [`CQL.BlockDeterminants.determinant_singular`](../../CQL/BlockDeterminants/Application.lean#L79)
- [`CQL.BlockDeterminants.block_actual`](../../CQL/BlockDeterminants/Application.lean#L48)
- [`CQL.BlockDeterminants.symmetric_difference`](../../CQL/BlockDeterminants/Base.lean#L51)
- [`CQL.BlockDeterminants.determinant_null`](../../CQL/BlockDeterminants/Application.lean#L73)
- [`CQL.BlockDeterminants.fixed_nondegenerate`](../../CQL/BlockDeterminants/Application.lean#L135)
- [`CQL.BlockDeterminants.joint_nondegenerate`](../../CQL/BlockDeterminants/Application.lean#L140)
- [`CQL.BlockDeterminants.inactive_jacobian`](../../CQL/BlockDeterminants/Application.lean#L22)
- [`CQL.BlockDeterminants.form_ne`](../../CQL/BlockDeterminants/Forms.lean#L74)
- [`CQL.BlockDeterminants.active_connected`](../../CQL/BlockDeterminants/Components.lean#L58)
- [`CQL.BlockDeterminants.block_degree`](../../CQL/BlockDeterminants/Blocks.lean#L64)
- [`CQL.BlockDeterminants.zero_sensitivity`](../../CQL/BlockDeterminants/Application.lean#L54)
- [`CQL.BlockDeterminants.block_constant`](../../CQL/BlockDeterminants/Blocks.lean#L79)
- [`CQL.BlockDeterminants.nonconstant_irreducible`](../../CQL/BlockDeterminants/Application.lean#L64)
- [`CQL.BlockDeterminants.cofactor_coprime`](../../CQL/BlockDeterminants/Blocks.lean#L141)
- [`CQL.BlockDeterminants.eliminate_coordinate`](../../CQL/BlockDeterminants/Elimination.lean#L65)
- [`CQL.BlockDeterminants.projection_null`](../../CQL/BlockDeterminants/Projection.lean#L103)
- [`CQL.BlockDeterminants.projection_empty_interior`](../../CQL/BlockDeterminants/Projection.lean#L111)
- [`CQL.BlockDeterminants.no_common_zero`](../../CQL/BlockDeterminants/Projection.lean#L39)
- [`CQL.BlockDeterminants.constant_nonzero`](../../CQL/BlockDeterminants/Projection.lean#L36)
- [`CQL.BlockDeterminants.varying_base_null`](../../CQL/BlockDeterminants/VaryingBase.lean#L96)
- [`CQL.BlockDeterminants.bad_negligible`](../../CQL/BlockDeterminants/Tests.lean#L111)
- [`CQL.BlockDeterminants.fixed_test`](../../CQL/BlockDeterminants/Application.lean#L96)
- [`CQL.BlockDeterminants.joint_test`](../../CQL/BlockDeterminants/Application.lean#L103)

## Extra.B.distinct

Support · PDF 64–65 · TeX 3083–3121

For every fixed positive mass distribution and jointly, a residual conull parameter set works at all finite sensitivities. Connected components have distinct fold levels and analytic incidence gradients with recovery from normalized left nullvectors. Different components avoid simultaneous folds. The full multiplicity M is the odd product of all other regular fiber counts. The two regular side counts differ by 2M, with the midpoint at the critical level and M = 1 for connected competition.

- [`CQL.DistinctFolds.fixed_distinct`](../../CQL/DistinctFolds/Application.lean#L143)
- [`CQL.DistinctFolds.joint_distinct`](../../CQL/DistinctFolds/Application.lean#L149)
- [`CQL.DistinctFolds.cofactors`](../../CQL/DistinctFolds/Cofactors.lean#L62)
- [`CQL.DistinctFolds.Cofactors.kernels`](../../CQL/DistinctFolds/Cofactors.lean#L84)
- [`CQL.DistinctFolds.branch_exists`](../../CQL/DistinctFolds/Sections.lean#L97)
- [`CQL.DistinctFolds.Branch.gradient`](../../CQL/DistinctFolds/Gradient.lean#L117)
- [`CQL.DistinctFolds.Branch.row_sum`](../../CQL/DistinctFolds/Recovery.lean#L37)
- [`CQL.DistinctFolds.Branch.recover_row`](../../CQL/DistinctFolds/Recovery.lean#L48)
- [`CQL.DistinctFolds.weight_one`](../../CQL/DistinctFolds/Recovery.lean#L25)
- [`CQL.DistinctFolds.Branch.identify`](../../CQL/DistinctFolds/Recovery.lean#L62)
- [`CQL.DistinctFolds.Branch.transverse`](../../CQL/DistinctFolds/Recovery.lean#L77)
- [`CQL.DistinctFolds.clash_null`](../../CQL/DistinctFolds/Coincidences.lean#L40)
- [`CQL.DistinctFolds.fixed_collision_null`](../../CQL/DistinctFolds/Coincidences.lean#L77)
- [`CQL.DistinctFolds.joint_collision_null`](../../CQL/DistinctFolds/Coincidences.lean#L82)
- [`CQL.DistinctFolds.Formula.fixed_term`](../../CQL/DistinctFolds/Definability.lean#L125)
- [`CQL.DistinctFolds.Formula.joint_term`](../../CQL/DistinctFolds/Definability.lean#L135)
- [`CQL.DistinctFolds.Formula.projection`](../../CQL/DistinctFolds/Definability.lean#L152)
- [`CQL.DistinctFolds.Formula.joint_projection`](../../CQL/DistinctFolds/Definability.lean#L156)
- [`CQL.DistinctFolds.AllTests.separate`](../../CQL/DistinctFolds/Separation.lean#L123)
- [`CQL.DistinctFolds.scale_block_laws`](../../CQL/DistinctFolds/Rescaling.lean#L150)
- [`CQL.DistinctFolds.scale_other`](../../CQL/DistinctFolds/Rescaling.lean#L39)
- [`CQL.DistinctFolds.scale_transverse`](../../CQL/DistinctFolds/Rescaling.lean#L158)
- [`CQL.DistinctFolds.total_count`](../../CQL/DistinctFolds/Product.lean#L111)
- [`CQL.DistinctFolds.UniqueCritical.equiv`](../../CQL/DistinctFolds/Repetitions.lean#L79)
- [`CQL.DistinctFolds.UniqueCritical.count`](../../CQL/DistinctFolds/Repetitions.lean#L83)
- [`CQL.DistinctFolds.UniqueCritical.same_side`](../../CQL/DistinctFolds/Orientation.lean#L22)
- [`CQL.DistinctFolds.one_fold`](../../CQL/DistinctFolds/Counting.lean#L28)
- [`CQL.DistinctFolds.Jump.common`](../../CQL/DistinctFolds/Application.lean#L120)

## Extra.B.saddle

Support · PDF 65 · TeX 3123–3152

At every generic singular SVE both fields have a simple zero, no further imaginary-axis spectrum and matching nonzero parameter and quadratic pairings. The two nearby equilibria are hyperbolic and their unstable dimensions differ by exactly one in both fields.

- [`CQL.Saddle.fixed_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L29)
- [`CQL.Saddle.joint_bifurcations`](../../CQL/Saddle/DimensionChange.lean#L35)
- [`CQL.Saddle.common_tests`](../../CQL/Saddle/Joint.lean#L39)
- [`CQL.Saddle.local_count`](../../CQL/Saddle/LocalCount.lean#L47)

## Extra.B.tail

Support · PDF 65–66 · TeX 3154–3168

In both generic regimes the principal component is a ray and each other noncompact component a line. Proper projection, the single and paired analytic high branches with their signs and limits, and positive minimum folds with local births on nonprincipal components hold simultaneously.

- [`CQL.Ends.fixed_ends`](../../CQL/Ends/Main.lean#L50)
- [`CQL.Ends.joint_ends`](../../CQL/Ends/Main.lean#L56)
- [`CQL.Ends.shape`](../../CQL/Ends/Shape.lean#L137)
- [`CQL.Ends.tails`](../../CQL/Ends/Classification.lean#L143)
- [`CQL.Ends.Component.minimum_fold`](../../CQL/Ends/Minimum.lean#L167)
- [`CQL.Ends.graph_proper`](../../CQL/Ends/Shape.lean#L36)

## Extra.B.essential

Support · PDF 66 · TeX 3170–3192

For every SVE at finite nonnegative sensitivity with valuation residual corank at most one, each of payoff-only, probability-only and joint fixed-support essentiality is equivalent to nonzero local Brouwer index. The rank bounds cover every tree with at most two classes or at most two supported menus. No sensitivity-only converse is asserted.

- [`CQL.CorankOne.equivalences`](../../CQL/CorankOne/Application.lean#L27)
- [`CQL.CorankOne.corank_bounds`](../../CQL/CorankOne/Ranks.lean#L49)
- [`CQL.CorankOne.small_tree`](../../CQL/CorankOne/Application.lean#L37)

## Extra.B.witness

Support · PDF 66–67 · TeX 3194–3256

At sensitivity one the specified 18-class, 15-menu tree with one physical alternative per incidence has an isolated SVE of corank three and local Brouwer index zero for the actual valuation residual. Every valuation neighborhood contains an SVE for all sufficiently small simultaneous changes of supported masses, all incidence means and sensitivity on this fixed support. Exact central jets, continuous sparse persistence and orientation reversal give the example without a genericity hypothesis.

- [`CQL.SingularIndex.essential_index_zero`](../../CQL/SingularIndex/Application.lean#L18)
- [`CQL.SingularIndex.isolated`](../../CQL/SingularIndex/Degree.lean#L34)
- [`CQL.SingularIndex.mem_kernel`](../../CQL/SingularIndex/Kernel.lean#L14)
- [`CQL.SingularIndex.corank`](../../CQL/SingularIndex/Kernel.lean#L39)
- [`CQL.SingularIndex.rank`](../../CQL/SingularIndex/Kernel.lean#L43)
- [`CQL.SingularIndex.separation`](../../CQL/SingularIndex/Separation.lean#L49)
- [`CQL.SingularIndex.index_vanishes`](../../CQL/SingularIndex/Degree.lean#L29)
- [`CQL.WitnessTree.sizes`](../../CQL/WitnessTree/Menus.lean#L71)
- [`CQL.WitnessTree.aux_unique`](../../CQL/WitnessTree/Menus.lean#L75)
- [`CQL.WitnessTree.central_aux`](../../CQL/WitnessTree/Payments.lean#L57)
- [`CQL.WitnessTree.aux_assessment`](../../CQL/WitnessTree/Payments.lean#L61)
- [`CQL.WitnessTree.factor_pos`](../../CQL/WitnessTree/Rows.lean#L19)
- [`CQL.WitnessTree.row_eq`](../../CQL/WitnessTree/Groups.lean#L24)
- [`CQL.WitnessTree.block_at_center`](../../CQL/WitnessTree/Groups.lean#L66)
- [`CQL.WitnessTree.sparse`](../../CQL/WitnessTree/Lift.lean#L44)
- [`CQL.WitnessTree.reduced`](../../CQL/WitnessTree/Lift.lean#L74)
- [`CQL.WitnessTree.center_reduction`](../../CQL/WitnessTree/Coordinates.lean#L51)
- [`CQL.WitnessTree.origin_sve`](../../CQL/WitnessTree/Coordinates.lean#L46)
- [`CQL.WitnessTree.joint_essential`](../../CQL/WitnessTree/Application.lean#L29)
- [`CQL.WitnessTree.Physical.sole_menu`](../../CQL/WitnessTree/Incidences.lean#L79)
- [`CQL.WitnessTree.Physical.row`](../../CQL/WitnessTree/Incidences.lean#L45)
- [`CQL.WitnessTree.Physical.probability`](../../CQL/WitnessTree/Physical.lean#L29)
- [`CQL.WitnessTree.Physical.support_exact`](../../CQL/WitnessTree/Physical.lean#L34)
- [`CQL.WitnessTree.Physical.reduced`](../../CQL/WitnessTree/Physical.lean#L59)
- [`CQL.WitnessTree.Physical.example_realization`](../../CQL/WitnessTree/Physical.lean#L75)
- [`CQL.WitnessJets.exists_payoffs`](../../CQL/WitnessJets/Payoffs.lean#L74)
- [`CQL.WitnessJets.payPair_spec`](../../CQL/WitnessJets/Payoffs.lean#L96)
- [`CQL.WitnessJets.payT_spec`](../../CQL/WitnessJets/Payoffs.lean#L100)
- [`CQL.WitnessJets.payX_spec`](../../CQL/WitnessJets/Payoffs.lean#L105)
- [`CQL.WitnessJets.k_neg`](../../CQL/WitnessJets/Payoffs.lean#L80)
- [`CQL.WitnessJets.T_axis_cubic`](../../CQL/WitnessJets/Application.lean#L76)
- [`CQL.WitnessJets.X_axis_cubic`](../../CQL/WitnessJets/Application.lean#L84)
- [`CQL.WitnessJets.T_cubic`](../../CQL/WitnessJets/Application.lean#L54)
- [`CQL.WitnessJets.X_cubic`](../../CQL/WitnessJets/Application.lean#L66)
- [`CQL.SparseBox.quadratic_lower`](../../CQL/SparseBox/Quadratic.lean#L73)
- [`CQL.SparseBox.quadratic_signs`](../../CQL/SparseBox/Quadratic.lean#L120)
- [`CQL.SparseBox.exists_zero`](../../CQL/SparseBox/Existence.lean#L49)
- [`CQL.SparseBox.eventually_exists_zero_of_quadratic`](../../CQL/SparseBox/Application.lean#L142)
- [`CQL.IndexSymmetry.determinant`](../../CQL/IndexSymmetry/Reflection.lean#L44)
- [`CQL.IndexSymmetry.replace_local`](../../CQL/IndexSymmetry/Replacement.lean#L59)
- [`CQL.IndexSymmetry.cancellation`](../../CQL/IndexSymmetry/Cancellation.lean#L48)
- [`CQL.IndexSymmetry.index_zero_of_comparison`](../../CQL/IndexSymmetry/Application.lean#L14)
- [`CQL.Degree.regular_targets`](../../CQL/Degree/RegularTargets.lean#L48)

## Lemma B.2

**A robust continuum of VE valuations** · `B.2`

PDF 67 · TeX 3260–3270 · Proof 3271–3308

The cyclic example has a robust local interval of fully mixed diagonal VE valuations and exactly the half-vector as finite SVE and LSVE at its center.

- [`CQL.CyclicTriangle.tree_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L106)
- [`CQL.CyclicTriangle.fullyMixedDiagonalVE_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L206)
- [`CQL.CyclicTriangle.robust_fullyMixedDiagonalVE`](../../CQL/Equilibrium/CyclicTriangle.lean#L377)
- [`CQL.CyclicTriangle.sveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L274)
- [`CQL.CyclicTriangle.lsveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L280)

### B.2.diagonal

Obligation · PDF 67 · TeX 3262–3264 · Proof 3271–3308

At the symmetric cyclic triangle each diagonal score t strictly between zero and one has a fully mixed VE profile.

- [`CQL.CyclicTriangle.tree_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L106)
- [`CQL.CyclicTriangle.fullyMixedDiagonalVE_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L206)

### B.2.robust-continuum

Obligation · PDF 67 · TeX 3264–3267 · Proof 3271–3308

A common open interval of diagonal valuations works for every mass and payoff table in one relative open neighborhood at fixed support.

- [`CQL.CyclicTriangle.robust_fullyMixedDiagonalVE`](../../CQL/Equilibrium/CyclicTriangle.lean#L377)

### B.2.unique-sve

Obligation · PDF 67 · TeX 3267–3268 · Proof 3271–3308

At the symmetric primitives the entire SVE fiber consists of the half-vector for each finite sensitivity, including zero.

- [`CQL.CyclicTriangle.sveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L274)

### B.2.unique-lsve

Obligation · PDF 67 · TeX 3268–3269 · Proof 3271–3308

The LSVE set at the symmetric primitives consists of the half-vector alone.

- [`CQL.CyclicTriangle.lsveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L280)

## Extra.B.cycle

Example · PDF 67 · TeX 3260–3308

The same three supported binary menus exhibit a persistent interval of ordinary VE valuations but a singleton limiting set at the symmetric specification.

- [`CQL.CyclicTriangle.tree_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L106)
- [`CQL.CyclicTriangle.fullyMixedDiagonalVE_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L206)
- [`CQL.CyclicTriangle.robust_fullyMixedDiagonalVE`](../../CQL/Equilibrium/CyclicTriangle.lean#L377)
- [`CQL.CyclicTriangle.sveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L274)
- [`CQL.CyclicTriangle.lsveSet_of_symmetric`](../../CQL/Equilibrium/CyclicTriangle.lean#L280)

## Lemma B.3

**The stated odds restrictions characterize logit** · `B.3`

PDF 67–68 · TeX 3310–3324 · Proof 3325–3337

Both directions hold on the rich domain with common context-independent odds for distinct available labels, including uniform logit.

- [`CQL.Odds.Conditions`](../../CQL/Equilibrium/LogitOdds.lean#L21)
- [`CQL.Odds.exists_logit_of_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L180)
- [`CQL.Odds.logit_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L77)

### B.3.logit-necessity

Obligation · PDF 67 · TeX 3312–3322 · Proof 3325–3337

One supported menu with at least three labels and the common positive continuous odds restrictions yield a single nonnegative logit scale on the whole domain.

- [`CQL.Odds.Conditions`](../../CQL/Equilibrium/LogitOdds.lean#L21)
- [`CQL.Odds.exists_logit_of_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L180)

### B.3.logit-converse

Obligation · PDF 68 · TeX 3323 · Proof 3325–3337

Every nonnegative logit scale satisfies the stated odds, continuity, positivity, common-shift and weak own-monotonicity conditions.

- [`CQL.Odds.Conditions`](../../CQL/Equilibrium/LogitOdds.lean#L21)
- [`CQL.Odds.logit_conditions`](../../CQL/Equilibrium/LogitOdds.lean#L77)

## Lemma B.4

**Closest-loss concentration** · `B.4`

PDF 68 · TeX 3339–3357 · Proof 3358–3380

Unrestricted concentration for arbitrary convergent paths implies the coordinate convex-hull restriction for limiting equilibria.

- [`CQL.tendsto_sum_conditionalWeight_outside_closestMenus`](../../CQL/Equilibrium/ClosestConcentration.lean#L179)
- [`CQL.IsLSVE.mem_convexHull_closestMenus`](../../CQL/Equilibrium/ClosestConcentration.lean#L209)

### B.4.concentration

Obligation · PDF 68 · TeX 3341–3351 · Proof 3358–3380

For arbitrary converging valuation paths and diverging sensitivity the conditional weight outside the limiting closest-loss menus tends to zero.

- [`CQL.tendsto_sum_conditionalWeight_outside_closestMenus`](../../CQL/Equilibrium/ClosestConcentration.lean#L179)

### B.4.convex-hull

Obligation · PDF 68 · TeX 3352–3356 · Proof 3358–3380

Every LSVE coordinate belongs to the convex hull of payoffs from all its least-loss menus, including always-losing classes.

- [`CQL.IsLSVE.mem_convexHull_closestMenus`](../../CQL/Equilibrium/ClosestConcentration.lean#L209)

## Extra.B.logit_envelope

Argument step · PDF 68 · TeX 3358–3370

On every supported incidence the exponential of negative sensitivity times loss bounds the logit above, and dividing by the class count bounds it below.

- [`CQL.logit_loss_envelope`](../../CQL/Equilibrium/ClosestConcentration.lean#L32)
- [`CQL.eventually_sum_conditionalWeight_outside_le_exp_gap`](../../CQL/Equilibrium/ClosestConcentration.lean#L155)
- [`CQL.propensity_lower_bound_minimumMenuLoss`](../../CQL/Equilibrium/ClosestConcentration.lean#L98)

## Lemma B.5

**Payoff and derivative estimates near a strict VE** · `B.5`

PDF 68–69 · TeX 3394–3414 · Proof 3415–3437

Under December strictness, one positive radius, prefactor and rate give the center, winning-coordinate and all four maximum absolute row-sum bounds simultaneously for every β ≥ 1.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.IsStrictSelector.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L20)
- [`CQL.TiedBounds`](../../CQL/Equilibrium/TiedBounds.lean#L19)

### B.5.winner-pinning

Obligation · PDF 68 · TeX 3396–3402 · Proof 3415–3437

For every point in one ambient closed sup ball all winning coordinates of the assessment differ from the VE by at most C exp(−βη). No consistency of losing classes is needed.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.pin`](../../CQL/Equilibrium/TiedBounds.lean#L31)
- [`CQL.IsStrictSelector.closestAssessment_eq_of_winner`](../../CQL/Equilibrium/TiedWinners.lean#L35)

### B.5.center

Obligation · PDF 68 · TeX 3396–3399 · Proof 3415–3437

For β ≥ 1 the sup norm error from the full closest-mass average at the center is bounded by C exp(−βη), even with distinct tied minimizing labels.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.center`](../../CQL/Equilibrium/TiedBounds.lean#L29)
- [`CQL.TiedBounds.weights`](../../CQL/Equilibrium/TiedBounds.lean#L25)
- [`CQL.IsStrictSelector.conditionalWeight_error_at_center`](../../CQL/Equilibrium/TiedWeights.lean#L73)

### B.5.loser-columns

Obligation · PDF 69 · TeX 3403–3413 · Proof 3415–3437

Summing absolute derivatives over any subset of losing columns in any row costs at most C β exp(−βη) on the same closed ball. Empty column sets give zero.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.loserCols`](../../CQL/Equilibrium/TiedBounds.lean#L36)
- [`CQL.IsStrictSelector.tied_subrow_bound`](../../CQL/Equilibrium/TiedDerivative.lean#L85)

### B.5.loser-winner-block

Obligation · PDF 69 · TeX 3403–3413 · Proof 3415–3437

Each absolute row sum is at most C β on the common ball, hence so is the restriction to winning columns of any losing row, including tied minimizing winners.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.row`](../../CQL/Equilibrium/TiedBounds.lean#L40)
- [`CQL.sum_abs_assessment_partial_le`](../../CQL/Equilibrium/Derivatives.lean#L273)

### B.5.winner-rows

Obligation · PDF 69 · TeX 3403–3413 · Proof 3415–3437

For a winning output the entire absolute derivative row sum is at most C β exp(−βη) uniformly, which bounds both blocks of winning rows with the same constants.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.winnerRow`](../../CQL/Equilibrium/TiedBounds.lean#L33)
- [`CQL.IsStrictSelector.tied_subrow_bound`](../../CQL/Equilibrium/TiedDerivative.lean#L85)

## Extra.B.multimin

Argument step · PDF 69 · TeX 3415–3437

For every fixed positive tube coefficient, one common tail gives all-class conditional weights within O(β exp(−βη)) in absolute sum of the mass law on all limiting closest menus. The scaled factor off that set is O(exp(−βη)). The tube contains every root in the fixed ball when the coefficient is at least the pinning constant.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.weights`](../../CQL/Equilibrium/TiedBounds.lean#L25)
- [`CQL.assessment_partial_eq_centered_sub`](../../CQL/Equilibrium/Derivatives.lean#L227)
- [`CQL.tube_factorization`](../../CQL/Equilibrium/TiedTubeFactor.lean#L20)
- [`CQL.TiedBounds.tube_factor_error`](../../CQL/Equilibrium/TiedTubeFactor.lean#L35)
- [`CQL.TiedBounds.tube_estimates`](../../CQL/Equilibrium/TiedTubeRates.lean#L46)
- [`CQL.TiedBounds.tube_limits`](../../CQL/Equilibrium/TiedTube.lean#L20)
- [`CQL.TiedBounds.fixed_mem_tube`](../../CQL/Equilibrium/TiedSegment.lean#L55)

## Theorem B.6

**Closest-loss consistency and local stability** · `B.6`

PDF 69 · TeX 3439–3442 · Proof 3443–3474

The all-class equivalence and one branch with fixed-neighborhood uniqueness, exponential approximation and both actual local exponential stability conclusions hold under menu-wise strictness alone at an ordinary VE.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.IsClosestConsistent`](../../CQL/Core/ClosestLoss.lean#L74)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)

### B.6.exponential-rate

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

The same roots have sup norm distance at most 2 exp(−βη/2) on one real sensitivity tail with η positive and fixed independently of β.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.TiedBounds.eventual_solution`](../../CQL/Equilibrium/TiedFixedPoint.lean#L78)
- [`CQL.TiedBounds.stable_branch`](../../CQL/Equilibrium/TiedPersistence.lean#L27)

### B.6.joint-stability

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

At each sufficiently large fixed sensitivity the joint equilibrium at the selected root and its propensity is locally exponentially stable for all admissible nearby initial valuations and frequency vectors.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.PositiveDiagonal.joint`](../../CQL/Dynamics/DiagonalStability.lean#L42)
- [`CQL.jointDrift_eq_zero_iff`](../../CQL/Core/Dynamics.lean#L122)

### B.6.local-uniqueness

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

For every sufficiently large β the same original open ball contains one SVE. The uniqueness comparison covers the original closed ball, even though the contraction used for existence uses scaled distances.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.TiedBounds.eventual_solution`](../../CQL/Equilibrium/TiedFixedPoint.lean#L78)
- [`CQL.PositiveDiagonal.fixed_point`](../../CQL/Equilibrium/TiedFixedPoint.lean#L29)

### B.6.necessity

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

Winner pinning controls the scaled perturbation for arbitrary convergent sequences of roots. All classes therefore satisfy the mass-weighted closest-loss averages at a strict VE limit.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.TiedBounds.necessity`](../../CQL/Equilibrium/TiedNecessity.lean#L47)
- [`CQL.TiedBounds.scaled_distance`](../../CQL/Equilibrium/TiedNecessity.lean#L27)

### B.6.normalized-stability

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

For each such fixed β the selected SVE is locally exponentially stable for the normalized drift gβ minus the current valuation under arbitrary sufficiently small ambient valuation perturbations.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.PositiveDiagonal.normalized`](../../CQL/Dynamics/DiagonalStability.lean#L26)

### B.6.sufficiency

Obligation · PDF 69 · TeX 3441 · Proof 3443–3474

Consistency gives the selected tail and hence a sequence of roots on the fixed tree converging to the strict VE as sensitivity diverges.

- [`CQL.MenuWiseStrict.closestPersistence`](../../CQL/Equilibrium/TiedPersistence.lean#L57)
- [`CQL.TiedBounds.stable_branch`](../../CQL/Equilibrium/TiedPersistence.lean#L27)
- [`CQL.HasStableSVEBranch.isLSVE`](../../CQL/Equilibrium/TiedPersistence.lean#L46)

## Extra.B.iteration

Support · PDF 69–70 · TeX 3443–3474

The segment and distinct-point product bounds hold on the original closed ball. Under consistency the shrinking tube is invariant and the second iterate contracts there with bound 2 C² β² exp(−βη) tending to zero. Its unique fixed point is the unique SVE in the original ball and has both stability conclusions.

- [`CQL.MenuWiseStrict.tied_estimates`](../../CQL/Equilibrium/TiedEstimates.lean#L77)
- [`CQL.TiedBounds.segment`](../../CQL/Equilibrium/TiedSegment.lean#L23)
- [`CQL.TiedBounds.tube_error`](../../CQL/Equilibrium/TiedSegment.lean#L61)
- [`CQL.TiedBounds.derivative_product`](../../CQL/Equilibrium/TiedProduct.lean#L74)
- [`CQL.TiedBounds.product_rate`](../../CQL/Equilibrium/TiedIteration.lean#L52)
- [`CQL.TiedBounds.eventual_invariant`](../../CQL/Equilibrium/TiedIteration.lean#L37)
- [`CQL.TiedBounds.second_iterate`](../../CQL/Equilibrium/TiedIteration.lean#L64)
- [`CQL.TiedBounds.second_root`](../../CQL/Equilibrium/TiedSecondRoot.lean#L18)
- [`CQL.TiedBounds.eventual_solution`](../../CQL/Equilibrium/TiedFixedPoint.lean#L78)

## Corollary B.7

**Coverage, including full singleton support** · `B.7`

PDF 70 · TeX 3476–3479 · Proof 3480–3482

Menu-wise strictness and coverage give closest consistency, LSVE membership and all deterministic B.6 branch conclusions, including the singleton case.

- [`CQL.veSet`](../../CQL/Core/Equilibrium.lean#L44)
- [`CQL.MenuWiseStrict`](../../CQL/Core/Equilibrium.lean#L121)
- [`CQL.menuWiseStrict_iff_exists_strictSelector`](../../CQL/Core/Equilibrium.lean#L153)
- [`CQL.IsStrictSelector.greedy_iff`](../../CQL/Core/Equilibrium.lean#L167)
- [`CQL.IsStrictSelector.closest_iff_wins_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L19)
- [`CQL.IsStrictSelector.closestConsistent_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L39)
- [`CQL.IsStrictSelector.stablePersistence_of_covers`](../../CQL/Equilibrium/StablePersistence.lean#L76)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)
- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)

### B.7.covered-branch

Obligation · PDF 70 · TeX 3478 · Proof 3480–3482

Every covered strict selector has one locally unique tail branch with a uniform exponential valuation bound and local exponential stability under both fields.

- [`CQL.IsStrictSelector.stablePersistence_of_covers`](../../CQL/Equilibrium/StablePersistence.lean#L76)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)

### B.7.covered-lsve

Obligation · PDF 70 · TeX 3478 · Proof 3480–3482

Under coverage the closest menus are exactly the won menus. VE balance then gives the closest-loss average and the valuation is an LSVE.

- [`CQL.IsStrictSelector.closest_iff_wins_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L19)
- [`CQL.IsStrictSelector.closestConsistent_of_covers`](../../CQL/Equilibrium/CoveredPersistence.lean#L39)
- [`CQL.IsStrictSelector.stablePersistence_of_covers`](../../CQL/Equilibrium/StablePersistence.lean#L76)

### B.7.full-singletons

Obligation · PDF 70 · TeX 3478 · Proof 3480–3482

All singleton menus suffice, with arbitrary additional supported menus and possible ties between their winning labels.

- [`CQL.stablePersistence_of_fullSingletons`](../../CQL/Equilibrium/StablePersistence.lean#L83)
- [`CQL.HasStableSVEBranch`](../../CQL/Equilibrium/StablePersistence.lean#L38)

## Lemma B.8

**Generic ordering of winning classes** · `B.8`

PDF 70 · TeX 3484–3488 · Proof 3489–3504

For every fixed support one relatively open dense set of full affine measure in the joint parameters works for every menu-wise strict VE. Distinct winning labels then have distinct valuations. No ranking is required of unused labels.

- [`CQL.WinnerOrder.generic_ordering`](../../CQL/Equilibrium/WinningOrder.lean#L95)
- [`CQL.WinnerOrder.stratum`](../../CQL/Equilibrium/WinningOrder.lean#L67)
- [`CQL.WinnerOrder.generic_strict_iff`](../../CQL/Equilibrium/WinningOrder.lean#L103)

### B.8.winning-order

Obligation · PDF 70 · TeX 3486–3487 · Proof 3489–3504

Each selector and pair of distinct winners has a relatively closed affine-null tie locus in the joint parameter space. A single finite union covers all possible winning ties of menu-wise strict VE, even when winners never compete.

- [`CQL.WinnerOrder.generic_ordering`](../../CQL/Equilibrium/WinningOrder.lean#L95)
- [`CQL.WinnerOrder.tie_closed`](../../CQL/Equilibrium/WinningOrder.lean#L23)
- [`CQL.WinnerOrder.tie_null`](../../CQL/Equilibrium/WinningOrder.lean#L35)
- [`CQL.WinnerOrder.tied`](../../CQL/Equilibrium/WinnerComparison.lean#L88)
