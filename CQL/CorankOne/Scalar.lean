module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # A tilt with no new zeros on a scalar section -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set

variable {f : ℝ → ℝ} {a : ℝ}

theorem opposite (hc : ContinuousOn f (Ioo (-a) a)) (h₀ : f 0 = 0)
    (hz : ∀ x ∈ Ioo (-a) a, f x = 0 → x = 0)
    {x y : ℝ} (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a)
    (hm : f x < 0) (hp : 0 < f y) :
    (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  have hs : uIcc x y ⊆ Ioo (-a) a := ordConnected_Ioo.uIcc_subset hx hy
  obtain ⟨z,hz',hf⟩ := isPreconnected_uIcc.intermediate_value
    left_mem_uIcc right_mem_uIcc (hc.mono hs) (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hm.le,hp.le⟩)
  obtain rfl := hz z (hs hz') hf
  have hnx : x ≠ 0 := fun h => hm.ne ((congrArg f h).trans h₀)
  have hny : y ≠ 0 := fun h => hp.ne ((congrArg f h).trans h₀).symm
  rcases mem_uIcc.mp hz' with h|h
  · exact .inl ⟨lt_of_le_of_ne h.1 hnx,lt_of_le_of_ne h.2 hny.symm⟩
  · exact .inr ⟨lt_of_le_of_ne h.2 hnx.symm,lt_of_le_of_ne h.1 hny⟩

theorem tilt_sign (hc : ContinuousOn f (Ioo (-a) a)) (h₀ : f 0 = 0)
    (hz : ∀ x ∈ Ioo (-a) a, f x = 0 → x = 0)
    (hm : ∃ x ∈ Ioo (-a) a, f x < 0) (hp : ∃ y ∈ Ioo (-a) a, 0 < f y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ Ioo (-a) a, ∀ t : ℝ, 0 ≤ t → f z = t * (c*z) → z = 0 := by
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨y,hy,hy'⟩ := hp
  rcases opposite hc h₀ hz hx hy hx' hy' with h|h
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    intro z hZ t ht he
    rcases lt_trichotomy (f z) 0 with hf|hf|hf
    · have hlt := (opposite hc h₀ hz hZ hy hf hy').resolve_right (fun k => h.2.not_ge k.2.le)
      exact (hf.not_ge (he.symm ▸ mul_nonneg ht (by linarith [hlt.1]))).elim
    · exact hz z hZ hf
    · have hgt := (opposite hc h₀ hz hx hZ hx' hf).resolve_right (fun k => h.1.not_ge k.1.le)
      exact (hf.not_ge (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos ht (by linarith [hgt.2]))).elim
  · refine ⟨1,one_ne_zero,?_⟩
    intro z hZ t ht he
    rw [one_mul] at he
    rcases lt_trichotomy (f z) 0 with hf|hf|hf
    · have hgt := (opposite hc h₀ hz hZ hy hf hy').resolve_left (fun k => h.2.not_ge k.2.le)
      exact (hf.not_ge (he.symm ▸ mul_nonneg ht hgt.1.le)).elim
    · exact hz z hZ hf
    · have hlt := (opposite hc h₀ hz hx hZ hx' hf).resolve_left (fun k => h.1.not_ge k.1.le)
      exact (hf.not_ge (he.symm ▸ mul_nonpos_of_nonneg_of_nonpos ht hlt.2.le)).elim

end CQL.CorankOne
