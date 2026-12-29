module

public import CQL.Examples.RobustFocusEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative repulsion for nonlinear trajectories

At a repelling level, every solution segment ending in the open
sublevel has stayed there throughout. Its displacement energy grew
at least exponentially. Thus a forward solution from another point
eventually stays outside a fixed neighborhood. All derivatives at
interval endpoints are relative to the interval.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

theorem continuous_energy (p : ℝ × ℝ) :
    Continuous (fun q => planarEnergy (q-p)) := by
  unfold planarEnergy
  fun_prop

theorem energy_hasDerivWithinAt (p : ℝ × ℝ)
    {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt γ w s t) :
    HasDerivWithinAt (fun x => planarEnergy (γ x-p)) (energySlope (γ t-p) w) s t := by
  have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h).sub_const p.1
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t h).sub_const p.2
  apply (((h₁.pow 2).sub (h₁.mul h₂)).add (h₂.pow 2)).congr_deriv
  dsimp [energySlope]
  ring

namespace RepellingLevel

variable {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {ε : ℝ} (h : RepellingLevel F p ε)
    {s t : ℝ} {γ : ℝ → ℝ × ℝ}

include h

theorem neighborhood : {q | planarEnergy (q-p) < ε} ∈ 𝓝 p := by
  apply (isOpen_lt (continuous_energy p) continuous_const).mem_nhds
  simpa [planarEnergy] using h.pos

theorem compact : IsCompact {q | planarEnergy (q-p) ≤ ε} := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_le (continuous_energy p) continuous_const) ?_
  intro q hq
  have hm := h.inside q hq
  exact ⟨Ioo_subset_Icc_self hm.1, Ioo_subset_Icc_self hm.2⟩

theorem outward {q : ℝ × ℝ} (hq : planarEnergy (q-p) = ε) :
    0 < energySlope (q-p) (F q) :=
  h.pos.trans_le (hq ▸ h.expands q hq.le)

/-- Growth while the solution stays below the chosen level. The open
time interval suffices in the sublevel condition. -/
theorem growth (hst : s ≤ t)
    (hγ : ∀ x ∈ Icc s t, HasDerivWithinAt γ (F (γ x)) (Icc s t) x)
    (hstay : ∀ x ∈ Ioo s t, planarEnergy (γ x-p) ≤ ε) :
    Real.exp (t-s) * planarEnergy (γ s-p) ≤ planarEnergy (γ t-p) := by
  let G (x : ℝ) := Real.exp (t-x) * planarEnergy (γ x-p)
  let dG (x : ℝ) := Real.exp (t-x) *
    (energySlope (γ x-p) (F (γ x)) - planarEnergy (γ x-p))
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivWithinAt G (dG x) (Icc s t) x := by
    have hex := ((hasDerivAt_id x).const_sub t).exp
    apply (hex.hasDerivWithinAt.mul (energy_hasDerivWithinAt p (hγ x hx))).congr_deriv
    dsimp [dG]
    ring
  have hmono : MonotoneOn G (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h.expands _ (hstay x hx)))
  simpa [G] using hmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- A last visit to the complement would violate the above estimate on
the remaining time interval. No trajectory enters the open sublevel. -/
theorem no_entry (_hst : s ≤ t)
    (hγ : ∀ x ∈ Icc s t, HasDerivWithinAt γ (F (γ x)) (Icc s t) x)
    (ht : planarEnergy (γ t-p) < ε) :
    ∀ x ∈ Icc s t, planarEnergy (γ x-p) < ε := by
  let K := {x ∈ Icc s t | ε ≤ planarEnergy (γ x-p)}
  have hc : ContinuousOn (fun x => planarEnergy (γ x-p)) (Icc s t) :=
    fun x hx => (energy_hasDerivWithinAt p (hγ x hx)).continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hc) (fun _ hx => hx.1)
  intro x hx
  by_contra! hbad
  obtain ⟨u, hu, hmax⟩ := hK.exists_isGreatest ⟨x, hx, hbad⟩
  have hus : Icc u t ⊆ Icc s t := Icc_subset_Icc_left hu.1.1
  have hstay (y : ℝ) (hy : y ∈ Ioo u t) : planarEnergy (γ y-p) ≤ ε := by
    by_contra! he
    exact hy.1.not_ge (hmax ⟨hus (Ioo_subset_Icc_self hy), he.le⟩)
  have hg := h.growth hu.1.2 (fun y hy => (hγ y (hus hy)).mono hus) hstay
  have hex : 1 ≤ Real.exp (t-u) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hu.1.2)
  exact ht.not_ge ((le_mul_of_one_le_left h.pos.le hex).trans
    ((mul_le_mul_of_nonneg_left hu.2 (Real.exp_pos _).le).trans hg))

/-- The final energy bound alone implies an exponential estimate for
the entire earlier history. -/
theorem backward_bound (hst : s ≤ t)
    (hγ : ∀ x ∈ Icc s t, HasDerivWithinAt γ (F (γ x)) (Icc s t) x)
    (ht : planarEnergy (γ t-p) < ε) :
    Real.exp (t-s) * planarEnergy (γ s-p) ≤ planarEnergy (γ t-p) :=
  h.growth hst hγ (fun x hx => (h.no_entry hst hγ ht x (Ioo_subset_Icc_self hx)).le)

/-- Outside the equilibrium, a forward solution eventually remains
outside the same neighborhood. No prior confinement is required. -/
theorem eventual_exit (hne : γ 0 ≠ p)
    (hγ : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt γ (F (γ x)) (Ici 0) x) :
    ∀ᶠ t in atTop, ε ≤ planarEnergy (γ t-p) := by
  have he := energy_pos (sub_ne_zero.mpr hne)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (ε / planarEnergy (γ 0-p))] with t ht he'
  by_contra! hlt
  have hg := h.backward_bound ht
    (fun x hx => (hγ x hx.1).mono (fun _ hu => hu.1)) hlt
  rw [sub_zero] at hg
  have hx : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  exact hlt.not_ge (((div_le_iff₀ he).mp (he'.trans hx)).trans hg)

end RepellingLevel

end CQL.Cycling.Robust
