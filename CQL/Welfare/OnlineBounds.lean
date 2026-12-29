module

public import CQL.Welfare.OnlinePath
public import CQL.Welfare.OnlineWeights
public import CQL.Welfare.OnlineObservations

/-!
# Chronological online welfare bounds under endpoint calibration

Appendix F.5 and F.9, PDF pp. 100 and 102–103. The policies may change
forever, including through private randomization before the menu is drawn.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace CQL.OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
variable {T : ReducedTree S} {P : Measure Ω} [IsProbabilityMeasure P]

/-- In a deterministic tree the selected cell's reward belongs to the interval
of its actual class, so arbitrary own-observation weights suffice. -/
theorem OwnWeights.deterministic_intervalCalibrated (W : OwnWeights S Ω) (X : Process T P)
    {s : S} (h : W.Aggregates X s) (hdet : X.DeterministicRewards) : X.IntervalCalibrated s := by
  apply W.intervalCalibrated X h
  filter_upwards [hdet, X.choiceAvailable] with x hr ha j hj
  have hav := ha j
  rw [hj] at hav
  rw [hr j, hj]
  exact ⟨payoffMin_le T s (mem_menusFor.mpr hav), le_payoffMax T s (mem_menusFor.mpr hav)⟩

/-- Deterministic-reward version of F.5 with the actual prior and observation
weights at just the two endpoints. -/
theorem path_bounds_of_weights (X : Process T P) (W : OwnWeights S Ω) {b : Selector T.support}
    {d : ℕ} (p : EfficientPath b d) (best : UniqueBest T b)
    (acyclic : ComparisonAcyclic (EfficientEdge b)) (hd : 2 ≤ d)
    (separated : payoffMax T (p.node 0) < payoffMin T (p.node (Fin.last d)))
    (hdet : X.DeterministicRewards) (first : W.Aggregates X (p.node 0))
    (last : W.Aggregates X (p.node (Fin.last d))) (policy : X.UsesLogit ∨ X.UsesPathBinary p) :
    X.Bounds (coarseWelfare T - p.cost T) :=
  path_bounds X p best acyclic hd separated (W.deterministic_intervalCalibrated X first hdet)
    (W.deterministic_intervalCalibrated X last hdet) policy

open ConflictingMenus ConflictingMenus.Label

/-- F.9, (F.15). Convergence of the two homogeneous coordinates eventually
orders them strictly. The C score and the binary rule have no limiting hypothesis. -/
theorem family_bounds (F : Family) (X : Process F.tree P)
    (hA : X.CalibratedAt A F.a) (hB : X.CalibratedAt B F.b)
    (policy : X.UsesCommonBinary ∨ X.UsesLogit) : X.Bounds F.ceiling := by
  have ordered : ∀ᵐ x ∂P, ∀ᶠ k in atTop, X.score k x B < X.score k x A := by
    filter_upwards [hA, hB] with x ha hb
    exact hb.eventually_lt ha F.b_lt_a
  apply X.bounds_of_eventual_welfare
  rcases policy with hc | ⟨β, _, implements⟩
  · obtain ⟨Q, _, implements⟩ := hc.familyProfile
    filter_upwards [ordered, implements] with x horder hpolicy
    filter_upwards [horder] with k hk
    rw [hpolicy k]
    exact F.binary_welfare_le (Q k x) (X.score k x) hk.le
  · filter_upwards [ordered, implements] with x horder hpolicy
    filter_upwards [horder] with k hk
    rw [hpolicy k, ← binaryProfile_logit]
    exact F.binary_welfare_le _ (X.score k x) hk.le

/-- F.9, (F.16)–(F.17). Pathwise finite weights can depend on all earlier
menus and rewards. The endpoint denominators need only eventually be positive. -/
theorem family_bounds_of_weights (F : Family) (X : Process F.tree P) (W : OwnWeights Label Ω)
    (hdet : X.DeterministicRewards) (hA : W.Aggregates X A) (hB : W.Aggregates X B)
    (policy : X.UsesCommonBinary ∨ X.UsesLogit) : X.Bounds F.ceiling :=
  family_bounds F X
    (W.calibratedAt X hA (X.constantObservations_of_homogeneous hdet (homogeneous_A F)))
    (W.calibratedAt X hB (X.constantObservations_of_homogeneous hdet (homogeneous_B F))) policy

/-- Every admissible deterministic run in (F.12) has both bounds, already
under calibration restricted to its structurally homogeneous classes. -/
theorem family_bounds_of_calibratesHomogeneous (F : Family) (X : Process F.tree P)
    (hdet : X.DeterministicRewards) (hcal : X.CalibratesHomogeneous)
    (policy : X.UsesCommonBinary ∨ X.UsesLogit) : X.Bounds F.ceiling :=
  family_bounds F X
    (hcal A F.a (homogeneous_A F) (X.constantObservations_of_homogeneous hdet (homogeneous_A F)))
    (hcal B F.b (homogeneous_B F) (X.constantObservations_of_homogeneous hdet (homogeneous_B F))) policy

end CQL.OnlineWelfare
