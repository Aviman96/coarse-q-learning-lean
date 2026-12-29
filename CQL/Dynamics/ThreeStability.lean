module

public import CQL.Dynamics.ThreeRoots
public import CQL.Dynamics.HyperbolicStability

/-!
# Three-class local stability and absence of stable equilibria

For the local classification only the current SVE must be hyperbolic.
All-root hyperbolicity enters the comparison over the full fiber.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass
open Set

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

abbrev normalizedStable : Prop :=
  LocallyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) v

abbrev jointStable : Prop :=
  LocallyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (v, propensity T β v)

def bothExponential : Prop :=
  LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) v ∧
  LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (v, propensity T β v)

theorem normalized_test (hs : Fintype.card S = 3) (hv : IsSVE T β v)
    (hh : HyperbolicSpectrum (normalized T β v)) :
    normalizedStable T β v ↔ 0 < d T β v ∧ statistic T β v < 0 := by
  have dn := fderiv_normalizedDrift_eq_normalizedJacobian T β v
  have nh := hyperbolicLinearization (Valuation S) univ (normalizedDrift T β) v isOpen_univ
    (mem_univ _) ((contDiff_normalizedDrift T β).of_le (by simp)).contDiffOn
    ((normalizedDrift_eq_zero_iff T β v).mpr hv) (by simpa only [dn] using hh)
  have he : (fun (γ : ℝ → Valuation S) (I : Set ℝ) =>
      MapsTo γ I univ ∧ IsIntegralCurveOn γ (fun _ => normalizedDrift T β) I) =
      IsNormalizedTrajectoryOn T β := by
    funext γ I
    simp [IsNormalizedTrajectoryOn]
  simp only [dn, he] at nh
  exact nh.1.trans (negative_iff T β v hs hh)

theorem stability (hs : Fintype.card S = 3) (hv : IsSVE T β v)
    (hh : HyperbolicSpectrum (normalized T β v)) :
    let criterion := 0 < d T β v ∧ statistic T β v < 0
    (normalizedStable T β v ↔ criterion) ∧ (jointStable T β v ↔ criterion) ∧
      (bothExponential T β v ↔ criterion) := by
  obtain ⟨hn, hj⟩ := localStabilityCorrespondence T β v hv hh
  have he := normalized_test T β v hs hv hh
  exact ⟨he, hj.trans (hn.symm.trans he), hn.symm.trans he⟩

def Hyperbolic : Prop := ∀ v, IsSVE T β v → HyperbolicSpectrum (normalized T β v)

def Test : Prop := ∀ v, IsSVE T β v → 0 < d T β v → 0 < statistic T β v

theorem absence (hs : Fintype.card S = 3) (hh : Hyperbolic T β) :
    ((¬∃ v, IsSVE T β v ∧ normalizedStable T β v) ↔ Test T β) ∧
      ((¬∃ v, IsSVE T β v ∧ jointStable T β v) ↔ Test T β) := by
  have key (P : Valuation S → Prop) (h : ∀ v, IsSVE T β v →
      (P v ↔ 0 < d T β v ∧ statistic T β v < 0)) :
      (¬∃ v, IsSVE T β v ∧ P v) ↔ Test T β := by
    constructor
    · intro hn v hv hd
      have ht : 0 ≤ statistic T β v :=
        le_of_not_gt fun hlt => hn ⟨v, hv, (h v hv).mpr ⟨hd, hlt⟩⟩
      exact (positive_unstable T β v hs (hh v hv) hd ht).1
    · rintro ht ⟨v, hv, hp⟩
      obtain ⟨hd, hn⟩ := (h v hv).mp hp
      exact hn.not_gt (ht v hv hd)
  exact ⟨key _ fun v hv => (stability T β v hs hv (hh v hv)).1,
    key _ fun v hv => (stability T β v hs hv (hh v hv)).2.1⟩

end CQL.ThreeClass
