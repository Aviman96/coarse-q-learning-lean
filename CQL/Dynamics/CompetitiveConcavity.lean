module

public import CQL.Dynamics.CompetitiveEntropy

/-!
# Weakly favorable singleton premia

December 24, lines 680 and 3509–3549. Strict concavity holds for any
positive sensitivity on the actual product of interior supported
simplexes, including an empty collection of competitive menus.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable {u v : RawProfile T.support} {a c : ℝ} {b : S → ℝ}

theorem total_affine (u v : RawProfile T.support) (a c : ℝ) (i : S) :
    total T (a • u + c • v) i = a * total T u i + c * total T v i := by
  simp only [total,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

def benefit (b : S → ℝ) (u : RawProfile T.support) : ℝ :=
  ∑ i, (b i * total T u i + premium T b i * Real.log (total T u i))

theorem benefit_concave (hd : ∀ i, 0 ≤ premium T b i) (hu : Positive u) (hv : Positive v)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a + c = 1) :
    a * benefit T b u + c * benefit T b v ≤ benefit T b (a • u + c • v) := by
  rw [benefit,benefit,benefit,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [total_affine]
  have h := mul_le_mul_of_nonneg_left (strictConcaveOn_log_Ioi.concaveOn.2
    (total_pos T hu i) (total_pos T hv i) ha hc he) (hd i)
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem potential_strictConcave (β : Sensitivity) (hβ : 0 < (β : ℝ))
    (hd : ∀ i, 0 ≤ premium T b i) :
    StrictConcaveOn ℝ (interiorProfiles T.support) (potential T β b) := by
  refine ⟨convex_interiorProfiles T.support,?_⟩
  intro u hu v hv hne a c ha hc he
  have h := benefit_concave T hd hu.2 hv.2 ha.le hc.le he
  have e := mul_lt_mul_of_pos_left (cost_strict T hu.1 hv.1 hne ha hc he) (inv_pos.mpr hβ)
  change a * (benefit T b u - (β : ℝ)⁻¹ * cost T u) +
    c * (benefit T b v - (β : ℝ)⁻¹ * cost T v) <
    benefit T b (a • u + c • v) - (β : ℝ)⁻¹ * cost T (a • u + c • v)
  linarith only [h,e]

end CQL.Competitive
