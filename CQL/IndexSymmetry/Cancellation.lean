module

public import CQL.Degree.Persistence
import Mathlib.Tactic.Linarith

/-! # Cancellation of the local degree by a reversing symmetry -/

@[expose] public section
noncomputable section
namespace CQL.IndexSymmetry
open CQL.Orientation Degree Filter Metric Set
open scoped ContDiff Topology Classical
variable {ι : Type*} [Fintype ι] {H : Space ι → Space ι} {p : Space ι} {r : ℝ}

/-- The symmetry is a smooth bijection preserving distance to p. Only
the determinant of the symmetry needs to have prescribed sign. -/
structure Reversal (p : Space ι) where
  map : Space ι ≃ Space ι
  smooth : ContDiff ℝ ∞ map
  distance : ∀ x, dist (map x) p = dist x p
  determinant : ∀ x, jac map x = -1

variable (R : Reversal p)

theorem marker_opposite (h : Good H)
    (he : ∀ x ∈ ball p r, H (R.map x) = H x) (x : Space ι) :
    marker H (ball p r) (R.map x) = -marker H (ball p r) x := by
  have hb : R.map x ∈ ball p r ↔ x ∈ ball p r := by
    rw [mem_ball,mem_ball,R.distance]
  by_cases hx : x ∈ ball p r
  · have hz : R.map x ∈ zeros H ↔ x ∈ zeros H := by
      simp only [zeros,mem_ofPred_eq,he x hx]
    by_cases h₀ : x ∈ zeros H
    · have hcomp : H ∘ R.map =ᶠ[𝓝 x] H := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy using he y hy
      have hj : jac H x = -jac H (R.map x) := by
        have hh : jac (H ∘ R.map) x = jac H x :=
          congrArg (fun A : Space ι →L[ℝ] Space ι => A.det) hcomp.fderiv_eq
        rw [jac_comp R.smooth h.smooth,R.determinant,mul_neg_one] at hh
        exact hh.symm
      simp only [marker,hb,hx,hz,h₀,and_self,ite_true,orientation]
      rcases lt_or_gt_of_ne (h.regular x h₀) with hn|hn
      · rw [ite_eq_right hn.not_gt,ite_eq_left (show 0 < jac H (R.map x) by linarith),neg_neg]
      · rw [ite_eq_left hn,ite_eq_right (show ¬ 0 < jac H (R.map x) by linarith)]
    · simp [marker,hz,h₀]
  · simp [marker,hb,hx]

theorem cancellation (h : Good H)
    (he : ∀ x ∈ ball p r, H (R.map x) = H x) : tally H (ball p r) = 0 := by
  have ht : tally H (ball p r) = -tally H (ball p r) := by
    calc
      _ = ∑ᶠ x, marker H (ball p r) (R.map x) := (finsum_comp_equiv R.map).symm
      _ = ∑ᶠ x, -marker H (ball p r) x := congrArg finsum (funext (marker_opposite R h he))
      _ = _ := finsum_neg_distrib _
  omega

theorem index_zero (h : Admissible H) (hr : 0 < r) (ha : Alone H p r)
    (he : ∀ᶠ x in 𝓝 p, H (R.map x) = H x) : index H p = 0 := by
  obtain ⟨a,hat,hl⟩ := nhds_basis_closedBall.mem_iff.mp he
  obtain ⟨ε,hε,hc⟩ := index_certificate h (lt_min hr hat) (ha.mono (min_le_left r a))
  obtain ⟨b,hb,hg⟩ := h.regular hε
  rw [← hc hg (close_shifted H p _ hb)]
  apply cancellation R hg
  intro x hx
  have hx' := hl (show x ∈ closedBall p a from
    mem_closedBall.mpr ((mem_ball.mp hx).le.trans (min_le_right _ _)))
  exact congrArg (· - b) hx'

end CQL.IndexSymmetry
