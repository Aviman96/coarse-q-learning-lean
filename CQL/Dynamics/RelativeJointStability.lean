module

public import CQL.Dynamics.RelativeJointDynamics
public import CQL.Dynamics.Stability

/-!
# Relative stability in the affine joint chart

The chart in Proposition A.7 (appendix pp. 51–52) preserves distance, the
entire admissible domain, and forward trajectories. Thus uniform exponential
estimates and local asymptotic stability transfer in both directions.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

private theorem stability_iff_of_isometric_chart {E F : Type*} [MetricSpace E] [MetricSpace F]
    {U : Set E} {D : Set F} (a : (ℝ → E) → Set ℝ → Prop) (b : (ℝ → F) → Set ℝ → Prop)
    {f : E → F} (hi : Isometry f) (hb : BijOn f U D)
    (hfwd : ∀ γ, a γ (Ici 0) → b (f ∘ γ) (Ici 0))
    (hlift : ∀ r η, η 0 = f r → b η (Ici 0) →
      ∃ γ, γ 0 = r ∧ a γ (Ici 0) ∧ EqOn (f ∘ γ) η (Ici 0)) (p : E) :
    (LocallyAsymptoticallyStable U a p ↔ LocallyAsymptoticallyStable D b (f p)) ∧
      (LocallyExponentiallyStable U a p ↔ LocallyExponentiallyStable D b (f p)) := by
  have hall (r : E) (P : (ℝ → E) → Prop) (Q : (ℝ → F) → Prop)
      (hpq : ∀ γ η, EqOn (f ∘ γ) η (Ici 0) → (P γ ↔ Q η)) :
      AllForwardFrom a r P ↔ AllForwardFrom b (f r) Q := by
    constructor
    · rintro ⟨⟨w, hw₀, hw⟩, hP⟩
      refine ⟨⟨f ∘ w, congrArg f hw₀, hfwd w hw⟩, fun η hη₀ hη => ?_⟩
      obtain ⟨γ, hγ₀, hγ, he⟩ := hlift r η hη₀ hη
      exact (hpq γ η he).mp (hP γ hγ₀ hγ)
    · rintro ⟨⟨η, hη₀, hη⟩, hQ⟩
      obtain ⟨w, hw₀, hw, _⟩ := hlift r η hη₀ hη
      exact ⟨⟨w, hw₀, hw⟩, fun γ hγ₀ hγ => (hpq γ (f ∘ γ) (fun _ _ => rfl)).mpr
        (hQ (f ∘ γ) (congrArg f hγ₀) (hfwd γ hγ))⟩
  have hstart (δ : ℝ) (P : E → Prop) (Q : F → Prop) (h : ∀ r ∈ U, P r ↔ Q (f r)) :
      (∀ r ∈ U, dist r p < δ → P r) ↔ ∀ z ∈ D, dist z (f p) < δ → Q z := by
    rw [hb.forall]
    exact forall_congr' fun r => forall_congr' fun hr => by
      rw [hi.dist_eq]
      exact forall_congr' fun _ => h r hr
  have hd {γ : ℝ → E} {η : ℝ → F} (he : EqOn (f ∘ γ) η (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
      dist (η t) (f p) = dist (γ t) p := by
    rw [← he ht]
    exact hi.dist_eq _ _
  have hlyap : LyapunovStable U a p ↔ LyapunovStable D b (f p) := by
    refine forall_congr' fun ε => forall_congr' fun _ => exists_congr fun δ => and_congr_right fun _ => ?_
    apply hstart δ
    intro r _
    apply hall r
    intro γ η he
    exact forall_congr' fun t => forall_congr' fun ht => by rw [hd he ht]
  constructor
  · refine and_congr hlyap (exists_congr fun δ => and_congr_right fun _ => ?_)
    apply hstart δ
    intro r _
    apply hall r
    intro γ η he
    exact hi.tendsto_nhds_iff.trans (tendsto_congr' ((eventually_ge_atTop (0 : ℝ)).mono
      (fun _ ht => he ht)))
  · refine exists_congr fun δ => and_congr_right fun _ => exists_congr fun C => and_congr_right fun _ =>
      exists_congr fun α => and_congr_right fun _ => ?_
    apply hstart δ
    intro r _
    apply hall r
    intro γ η he
    exact forall_congr' fun t => forall_congr' fun ht => by rw [hd he ht, hi.dist_eq]

theorem stability_iff_jointTangentChart {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) {q : Valuation S × Valuation S} (hq : q ∈ jointStateDomain S) :
    (LocallyAsymptoticallyStable (jointTangentChartDomain q) (IsRelativeJointTrajectoryOn T β q) 0 ↔
      LocallyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) q) ∧
    (LocallyExponentiallyStable (jointTangentChartDomain q) (IsRelativeJointTrajectoryOn T β q) 0 ↔
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) q) := by
  simpa only [jointTangentChart_zero] using stability_iff_of_isometric_chart
    (IsRelativeJointTrajectoryOn T β q) (IsJointTrajectoryOn T β)
    (isometry_jointTangentChart q) (bijOn_jointTangentChart hq)
    (fun _ hw => IsRelativeJointTrajectoryOn.toJoint T β hq hw)
    (fun _ _ h₀ hz => IsJointTrajectoryOn.exists_relative_lift T β hq h₀ hz) 0

end CQL
