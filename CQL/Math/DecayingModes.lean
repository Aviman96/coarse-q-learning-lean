module

public import CQL.Math.ExponentialTrap
public import CQL.Math.ShiftSpectrum
public import CQL.Dynamics.ExponentialStability

/-!
# Negative real parts imply uniform local exponential decay

A closed ball strictly inside the open domain suffices for continuation.
The uniform constants apply to every forward solution from each nearby start.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solution (U : Set E) (F : E → E) (γ : ℝ → E) (I : Set ℝ) : Prop :=
  MapsTo γ I U ∧ IsIntegralCurveOn γ (fun _ => F) I

variable [FiniteDimensional ℝ E] {U : Set E} {F : E → E} {p : E}

theorem exponential (hu : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 F U)
    (hz : F p = 0)
    (hs : ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re < 0) :
    LocallyExponentiallyStable U (Solution U F) p := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨α,ha,hs'⟩ := shift_up _ hs
  obtain ⟨d,hd,C,hC,h⟩ := control (fderiv ℝ F p).toLinearMap α
    (fun z hz => (hs' z hz).ne)
  have diff (x) (hx : x ∈ U) := (hf x hx).contDiffAt (hu.mem_nhds hx)
  obtain ⟨r, hr, hU, hrem⟩ := remainder_ball (hu.mem_nhds hp)
    ((diff p hp).differentiableAt (by simp)) hz hd
  refine ⟨min r (r/C),lt_min hr (div_pos hr hC),C,hC,α,ha,?_⟩
  intro q _ hq
  obtain ⟨hq0,hq1⟩ := lt_min_iff.mp hq
  have hqC := (lt_div_iff₀' hC).mp hq1
  have trap (T : ℝ) (_hT : 0 ≤ T) (γ : ℝ → E) (h0 : γ 0 = q)
      (hc : IsIntegralCurveOn γ (fun _ => F) (Icc 0 T)) :
      MapsTo γ (Icc 0 T) (closedBall p r) :=
    h.trap ha hd hs' hrem (h0.symm ▸ hq0) (h0.symm ▸ hqC) hc
  constructor
  · obtain ⟨γ,h0,hc,_⟩ := exists_unique_forward_of_compact F (closedBall p r) q
      (isCompact_closedBall _ _) (mem_closedBall.mpr hq0.le) (fun x hx => diff x (hU hx)) trap
    refine ⟨γ,h0,?_,hc⟩
    intro t ht
    exact hU (trap t ht γ h0 (hc.mono Icc_subset_Ici_self) (right_mem_Icc.mpr ht))
  · intro γ h0 hc t ht
    have hc' : IsIntegralCurveOn γ (fun _ => F) (Icc 0 t) := hc.2.mono Icc_subset_Ici_self
    have hw := (h hrem hd.le le_rfl ht hc' (trap t ht γ h0 hc')
      (fun z hz he => False.elim ((hs' z hz).not_ge he.le))).1 t (right_mem_Icc.mpr ht)
    rw [weighted_norm,h0] at hw
    rw [Real.exp_neg, mul_comm C, mul_assoc, ← div_eq_inv_mul]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hw

end CQL.LinearStability
