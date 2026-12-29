module

public import CQL.Bayesian.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Exact posterior after one observation

The size-biased law is Dirichlet with the observed coordinate
incremented by one and every other shape unchanged. The identity
is for arbitrary nonnegative measurable tests on the whole simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open ProbabilityTheory MeasureTheory
open scoped ENNReal

variable {Y : Type*} [DecidableEq Y]
    {a : Y → ℝ} {s : Finset Y} {μ : Measure (Y → ℝ)} {j : Y}

theorem Dirichlet.update (h : Dirichlet a s μ) (ha : ∀ i, 0 < a i) (hj : j ∈ s) :
    ∃ ν, Dirichlet (raiseShape a j) s ν ∧ Tilt j (a j / massOn a s) μ ν := by
  induction h with
  | point i =>
    obtain rfl := Finset.mem_singleton.mp hj
    refine ⟨_,.point _,fun f hf => ?_⟩
    have hw : Measurable (fun x => ENNReal.ofReal (x j) * f x) :=
      (measurable_pi_apply j).ennreal_ofReal.mul hf
    rw [lintegral_dirac' _ hw,lintegral_dirac' _ hf]
    simp [massOn,(ha j).ne']
  | @insert s μ i hi hs h ih =>
    let _ := h.probability ha
    have hm := mass_pos ha hs
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · have he (k) (hk : k ∈ s) : a k = raiseShape a j k := by
        have hn : k ≠ j := fun e => hi (e ▸ hk)
        simp [raiseShape,hn]
      have hd : massOn a s = massOn (raiseShape a j) s := Finset.sum_congr rfl he
      refine ⟨_,.insert j hi hs (h.congr he),?_⟩
      rw [← hd,mass_insert _ hi,show raiseShape a j j = a j + 1 by simp [raiseShape]]
      exact stick_first (ha j) hm j
    · obtain ⟨ν,hν,ht⟩ := ih hj'
      let _ := hν.probability (raise_pos ha j)
      have hn : j ≠ i := fun e => hi (e ▸ hj')
      refine ⟨_,.insert i hi hs hν,?_⟩
      rw [mass_raise _ hj',mass_insert _ hi,
        show raiseShape a j i = a i by simp [raiseShape,hn.symm]]
      have hc : a j / (a i + massOn a s) = (a j / massOn a s) *
          (massOn a s / (a i + massOn a s)) := by field_simp
      rw [hc]
      exact stick_later (ha i) hm (div_pos (ha j) hm).le hn ht

omit [DecidableEq Y] in
theorem Tilt.mean {ν : Measure (Y → ℝ)} [IsProbabilityMeasure ν] {c : ℝ} (h : Tilt j c μ ν) :
    ∫⁻ x, ENNReal.ofReal (x j) ∂μ = ENNReal.ofReal c := by
  simpa using h (fun _ => 1) measurable_const

theorem Dirichlet.mean (h : Dirichlet a s μ) (ha : ∀ i, 0 < a i) (hj : j ∈ s) :
    ∫⁻ x, ENNReal.ofReal (x j) ∂μ = ENNReal.ofReal (a j / massOn a s) := by
  obtain ⟨ν,hν,ht⟩ := h.update ha hj
  let _ := hν.probability (raise_pos ha j)
  exact ht.mean

theorem Dirichlet.second (h : Dirichlet a s μ) (ha : ∀ i, 0 < a i) (hj : j ∈ s) :
    ∫⁻ x, ENNReal.ofReal (x j) * ENNReal.ofReal (x j) ∂μ =
      ENNReal.ofReal (a j / massOn a s) * ENNReal.ofReal ((a j+1)/(massOn a s+1)) := by
  obtain ⟨ν,hν,ht⟩ := h.update ha hj
  rw [ht _ (measurable_pi_apply j).ennreal_ofReal, hν.mean (raise_pos ha j) hj,
    mass_raise _ hj,show raiseShape a j j = a j+1 by simp [raiseShape]]

end CQL.Bayesian
