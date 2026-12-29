module

public import CQL.Math.LeftObservation
public import CQL.Math.UnstableExit
public import CQL.Math.DecayingModes

/-!
# A growing characteristic mode contradicts Lyapunov stability

Pick a nonzero left observation and a direction where it is visible.
Take sufficiently small positive multiples inside the open state space.
The ratio of the observed to the total displacement is independent of
the size of the starting perturbation.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Filter Metric Isolation
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem visible_direction {L : Obs E} (hn : L ≠ 0)
    {z C d : ℝ} (hz : 0 < z) (hd : 0 < d) :
    ∃ δ > (0:ℝ), δ ≤ d ∧ ∃ v : E, L v ≠ 0 ∧
      ‖L‖ * (δ * (C * ‖v‖)) < |z| * ‖L v‖ := by
  obtain ⟨v,hv⟩ : ∃ v : E, L v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  have hc : Continuous (fun t : ℝ => ‖L‖ * (t * (C * ‖v‖))) := by fun_prop
  have h0 : ‖L‖ * ((0:ℝ) * (C * ‖v‖)) < |z| * ‖L v‖ := by
    rw [zero_mul,mul_zero]
    exact mul_pos (abs_pos.mpr hz.ne') (norm_pos_iff.mpr hv)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖L‖ * (t * (C * ‖v‖)) < |z| * ‖L v‖ :=
    (hc.continuousWithinAt.tendsto.eventually_lt_const h0)
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < d := Ioo_mem_nhdsGT hd
  obtain ⟨δ,⟨hδ,hle⟩,h⟩ := (hi.and hh).exists
  exact ⟨δ,hδ,le_of_lt hle,v,hv,h⟩

variable [FiniteDimensional ℝ E] {U : Set E} {F : E → E} {p : E}

theorem unstable (hu : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 F U)
    (h0 : F p = 0)
    (hs : ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0)
    {z : ℂ} (hz : z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ) (hpos : 0 < z.re) :
    ¬ LyapunovStable U (Solution U F) p := by
  let A := (fderiv ℝ F p).toLinearMap
  obtain ⟨α,ha,hza,hn⟩ := shift_down _ hs hz hpos
  obtain ⟨L,hL,hobs⟩ := left_observation A hz
  obtain ⟨d,hd,C,_,h⟩ := control A α hn
  obtain ⟨δ,hδ,hle,v,hv,hh⟩ := visible_direction (C := C) hL hza hd
  have hp' := hu.mem_nhds hp
  obtain ⟨r, hr, hU, hrem⟩ := remainder_ball hp'
    (((hf p hp).contDiffAt hp').differentiableAt (by simp)) h0 hδ
  intro hstab
  obtain ⟨ρ,hρ,stay⟩ := hstab r hr
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => hv (by simp [he]))
  let a := (min ρ r / 2) / ‖v‖
  have hmin := lt_min hρ hr
  have hap : 0 < a := div_pos (half_pos hmin) hv'
  have hat : a * ‖v‖ < min ρ r := (div_mul_cancel₀ _ hv'.ne').le.trans_lt (half_lt_self hmin)
  let q := p + a • v
  have hq : q - p = a • v := add_sub_cancel_left _ _
  have hnorm : dist q p = a * ‖v‖ := by
    rw [dist_eq_norm,hq,norm_smul,Real.norm_of_nonneg hap.le]
  have hqU : q ∈ U := hU (mem_closedBall.mpr (hnorm.trans_le
    (hat.le.trans (min_le_right _ _))))
  obtain ⟨⟨γ,hγ,hc⟩,hall⟩ := stay q hqU (hnorm.trans_lt (hat.trans_le (min_le_left _ _)))
  have hk : MapsTo γ (Ici 0) (closedBall p r) :=
    fun t ht => mem_closedBall.mpr (hall γ hγ hc t ht).le
  have hneq : L (γ 0 - p) ≠ 0 := by
    rw [hγ,hq,map_smul]
    exact smul_ne_zero hap.ne' hv
  have hm := h.obstruction ha hza hobs hrem hδ.le hle hc.2 hk hneq
  rw [hγ,hq,map_smul,norm_smul,Real.norm_of_nonneg hap.le,hnorm] at hm
  exact (not_lt.mpr hm) (by
    convert mul_lt_mul_of_pos_left hh hap using 1 <;> ring)

end CQL.LinearStability
