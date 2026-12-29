module

public import CQL.Hopf.Asymptotics
public import CQL.Examples.CyclingJointSpectrum
public import CQL.Examples.CyclingRepeller
import Mathlib.Tactic.Linarith

/-! # The crossing and the right-hand parameter interval of E.1(iv) -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

/-- Uniform quantification in β, with the critical endpoint excluded. -/
def AboveEight (P : Sensitivity → Prop) : Prop :=
  ∃ δ > (0:ℝ), ∀ β : Sensitivity, (β:ℝ) ∈ Ioo 8 (8+δ) → P β

def scale (β : Sensitivity) := √(((β:ℝ)-8)/(8*k))

theorem beta_scale {β : Sensitivity} (hβ : 8 ≤ (β:ℝ)) : beta (scale β) = β := by
  apply NNReal.eq
  change 8+8*k*(scale β)^2 = (β:ℝ)
  have hk : 0 < 8*k := mul_pos (by norm_num) k_pos
  rw [scale,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hβ) hk.le),
    mul_div_cancel₀ _ hk.ne',add_sub_cancel]

theorem scale_above {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[>] (0:ℝ), P s) :
    AboveEight (fun β => P (scale β)) := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hk : 0 < 8*k := mul_pos (by norm_num) k_pos
  refine ⟨8*k*r^2,mul_pos hk (sq_pos_of_pos hr),fun β hβ => ?_⟩
  have hv := div_pos (sub_pos.mpr hβ.1) hk
  exact h ⟨Real.sqrt_pos_of_pos hv,(Real.sqrt_lt hv.le hr.le).mpr
    ((div_lt_iff₀ hk).mpr (by linarith [hβ.2]))⟩

/-- The equilibrium, actual spectrum, transverse crossing and change of the
sign of the energy derivative in punctured neighborhoods. -/
structure Crossing : Prop where
  equilibrium : ∀ β, planarDrift β center = 0
  spectrum : ∀ β, complexCharacteristicRoots (fderiv ℝ (planarDrift β) center).toLinearMap =
    {positiveRoot β,negativeRoot β}
  critical : ∀ β : Sensitivity, (β:ℝ) = 8 →
    positiveRoot β = ⟨0,√3⟩ ∧ negativeRoot β = ⟨0,-√3⟩
  real_parts : ∀ β : Sensitivity, (positiveRoot β).re = (β:ℝ)/8-1 ∧
    (negativeRoot β).re = (β:ℝ)/8-1
  derivative : HasDerivAt (fun b : ℝ => b/8-1) (1/8) 8
  sink : ∀ β : Sensitivity, (β:ℝ) < 8 → ∃ r > (0:ℝ), ∀ p ∈ Metric.ball center r,
    energySlope (p-center) (planarDrift β p) ≤ ((β:ℝ)/8-1)*planarEnergy (p-center)
  source : ∀ β : Sensitivity, 8 < (β:ℝ) → ∃ r > (0:ℝ), ∀ p ∈ Metric.ball center r,
    ((β:ℝ)/8-1)*planarEnergy (p-center) ≤ energySlope (p-center) (planarDrift β p)

theorem crossing : Crossing := ⟨planarDrift_center,actual_planar_roots,critical_roots,
  root_real_parts,((hasDerivAt_id' (8:ℝ)).div_const 8).sub_const 1,
  attracting_energy_neighborhood,repelling_energy_neighborhood⟩

/-- The parameter s is a deterministic function of β. The phase does not
enter the period or the uniform amplitude estimates. -/
def Produced (β : Sensitivity) (q : ℝ → Pair) (P : ℝ) : Prop :=
  ∃ (Y : ℝ → ℝ) (T : ℝ ≃o ℝ), Branch (scale β) Y ∧ Clock (tempo (scale β) Y) T ∧
    q = path (scale β) Y T ∧ P = T turn

theorem scaled_asymptotics {ε : ℝ} (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ Y T, Branch s Y → Clock (tempo s Y) T →
      |T turn - 2*π/√3| < ε ∧ ∀ t, dist (path s Y T t) center < ε ∧
        |radiusSq (path s Y T t) / ((beta s:ℝ)-8) - 27/776| < ε := by
  filter_upwards [amplitude_near he,mem_nhdsWithin_of_mem_nhds (period_near he),
    mem_nhdsWithin_of_mem_nhds (shrinking he)] with s ha hp hs Y T hy ht
  exact ⟨hp Y T ht hy,fun t =>
    ⟨hs (direction (T.symm t),Y (T.symm t)) ⟨direction_unit _,hy.band_mem _⟩,ha Y hy T t⟩⟩

theorem produced_asymptotics {ε : ℝ} (he : 0 < ε) :
    AboveEight (fun β => ∀ q P, Produced β q P →
      |P - 2*π/√3| < ε ∧ ∀ t, dist (q t) center < ε ∧
        |radiusSq (q t) / ((β:ℝ)-8) - 27/776| < ε) := by
  obtain ⟨δ,hδ,h⟩ := scale_above (scaled_asymptotics he)
  refine ⟨δ,hδ,?_⟩
  rintro β hβ q P ⟨Y,T,hy,ht,rfl,rfl⟩
  have hh := h β hβ Y T hy ht
  rw [beta_scale hβ.1.le] at hh
  exact hh

end CQL.Cycling.Hopf
