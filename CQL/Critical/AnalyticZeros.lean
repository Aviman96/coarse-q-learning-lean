module

public import CQL.Critical.Radial
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A countable regular cover of a proper analytic zero set

Every zero has finite order on the ray from a common witness of
nonvanishing. The preceding radial derivative then has a regular
zero. Translation invariance of the original test along any line
is inherited by all these scalar equations.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℝ} {a x : E}

theorem finite_ray_order (hq : ∀ y, AnalyticAt ℝ q y) (ha : q a ≠ 0) (x : E) :
    analyticOrderAt (q ∘ ray a x) 0 ≠ ⊤ := by
  intro ht
  have he : AnalyticOnNhd ℝ (q ∘ ray a x) univ :=
    fun t _ => (hq _).comp (analytic_ray a x t)
  have hz : EqOn (q ∘ ray a x) 0 univ :=
    he.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      (analyticOrderAt_eq_top.mp ht)
  have hl := (hq a).continuousAt.tendsto.comp (ray_limit a x)
  exact ha (tendsto_nhds_unique hl
    (tendsto_const_nhds.congr (fun t => (hz (mem_univ t)).symm)))

theorem regular_jet (hq : ∀ y, AnalyticAt ℝ q y) (ha : q a ≠ 0) (hx : q x = 0) :
    ∃ n : ℕ, jet a q n x = 0 ∧ fderiv ℝ (jet a q n) x ≠ 0 := by
  have hu : AnalyticAt ℝ (q ∘ ray a x) 0 := (hq _).comp (analytic_ray a x 0)
  have hf := finite_ray_order hq ha x
  obtain ⟨k,hk⟩ : ∃ k : ℕ, analyticOrderAt (q ∘ ray a x) 0 = k :=
    ⟨_,(ENat.natCast_toNat hf).symm⟩
  have hj := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hu).mp hk
  cases k with
  | zero =>
    exact (hj.2 (by simp [ray_zero,hx])).elim
  | succ n =>
    have h := hj.1 n (Nat.lt_succ_self _)
    have h' := hj.2
    simp only [jet_derivative hq,ray_zero] at h h'
    refine ⟨n,h,fun he => h' ?_⟩
    change fderiv ℝ (jet a q n) x (x-a) = 0
    rw [he]
    rfl

def Ignores (q : E → ℝ) (v : E) : Prop :=
  ∀ y t, q (y + (t : ℝ) • v) = q y

theorem Ignores.jet {v : E} (h : Ignores q v) (hq : ∀ y, AnalyticAt ℝ q y) (a : E) (n : ℕ) :
    Ignores (Critical.jet a q n) v := by
  intro y t
  have he : q ∘ ray a (y+t • v) = q ∘ ray a y := by
    funext s
    have hh := h (ray a y s) (Real.exp s * t)
    simpa only [Function.comp_apply,ray,add_sub_right_comm,smul_add,mul_smul,add_assoc] using hh
  have hh := congrFun (congrArg (iteratedDeriv n) he) 0
  simpa only [jet_derivative hq,ray_zero] using hh

end CQL.Critical
