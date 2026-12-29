module

public import CQL.Math.WeightedEstimate
public import CQL.Math.CompactContinuation

/-!
# A finite-time exit argument for decaying modes

The trajectory is arbitrary on each test interval. The bound is used
only up to the first hitting time of the sphere in the approximation ball.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem first_contact {T r : ℝ} {γ : ℝ → E} {p : E} (h : ContinuousOn γ (Icc 0 T))
    (h0 : dist (γ 0) p < r) (hex : ∃ t ∈ Icc 0 T, r ≤ dist (γ t) p) :
    ∃ t ∈ Icc 0 T, dist (γ t) p = r ∧ MapsTo γ (Icc 0 t) (closedBall p r) := by
  let K := {t ∈ Icc 0 T | dist (γ t) p = r}
  have hd : ContinuousOn (fun t => dist (γ t) p) (Icc 0 T) := by
    simp only [dist_eq_norm]
    exact (h.sub continuousOn_const).norm
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hd continuousOn_const) (fun _ hx => hx.1)
  have hit {t : ℝ} (ht : t ∈ Icc 0 T) (hr : r ≤ dist (γ t) p) :
      ∃ s ∈ K, s ≤ t := by
    have hu : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht.1 (hd.mono hu) (show r ∈ _ from ⟨h0.le,hr⟩)
    exact ⟨s,⟨hu hs,eq⟩,hs.2⟩
  obtain ⟨x,hx,he⟩ := hex
  obtain ⟨s,hs,_⟩ := hit hx he
  obtain ⟨t,ht,hmin⟩ := hk.exists_isLeast ⟨s,hs⟩
  refine ⟨t,ht.1,ht.2,?_⟩
  intro u hu
  rw [mem_closedBall]
  by_contra! hbad
  obtain ⟨a,ha,hle⟩ := hit ⟨hu.1,hu.2.trans ht.1.2⟩ hbad.le
  exact hbad.ne' (by rw [le_antisymm hu.2 ((hmin ha).trans hle)]; exact ht.2)

variable [FiniteDimensional ℝ E]
variable {A : Module.End ℝ E} {α d C T r : ℝ} {F : E → E} {p : E} {γ : ℝ → E}

theorem Control.trap (h : Control A α d C) (ha : 0 < α) (hd : 0 < d)
    (hs : ∀ z ∈ A.charpoly.aroots ℂ, z.re + α < 0)
    (hr : Remainder F A p d r) (h0 : dist (γ 0) p < r)
    (hm : C * dist (γ 0) p < r)
    (hc : IsIntegralCurveOn γ (fun _ => F) (Icc 0 T)) :
    MapsTo γ (Icc 0 T) (closedBall p r) := by
  intro x hx
  rw [mem_closedBall]
  by_contra! hex
  obtain ⟨t,ht,heq,hk⟩ := first_contact hc.continuousOn h0 ⟨x,hx,hex.le⟩
  have hw := (h hr hd.le le_rfl ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) hk
    (fun z hz hp => False.elim ((hs z hz).not_ge hp.le))).1 t (right_mem_Icc.mpr ht.1)
  rw [weighted_norm] at hw
  have he := Real.one_le_exp_iff.mpr (mul_nonneg ha.le ht.1)
  exact (ne_of_lt ((le_mul_of_one_le_left dist_nonneg he).trans_lt (hw.trans_lt hm))) heq

end CQL.LinearStability
