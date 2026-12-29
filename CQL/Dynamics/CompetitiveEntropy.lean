module

public import CQL.Dynamics.CompetitiveVariance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Strict concavity on the product of supported simplex interiors

The potential of C.1 is defined for positive sensitivity. Singleton
premia may vanish. Distinct supported profiles differ at an actual
incidence because unavailable coordinates are constrained to zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {H : MenuSupport S} {q r : RawProfile H} {a c : ℝ}

def interiorProfiles (H : MenuSupport S) : Set (RawProfile H) :=
  {u | Feasible u ∧ Positive u}

theorem convex_interiorProfiles (H : MenuSupport S) : Convex ℝ (interiorProfiles H) := by
  intro q hq r hr a c ha hc he
  refine ⟨fun ω => ⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ha ((hq.1 ω).1 i)) (mul_nonneg hc ((hr.1 ω).1 i))
  · intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,(hq.1 ω).2.1 i hi,
      (hr.1 ω).2.1 i hi,mul_zero,add_zero]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,(hq.1 ω).2.2,(hr.1 ω).2.2,mul_one,he]
  · intro ξ i hi
    have hx := hq.2 ξ i hi
    have hy := hr.2 ξ i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases ha.eq_or_lt with h|h
    · subst a
      simpa only [zero_add,zero_mul,show c = 1 from (zero_add _).symm.trans he,one_mul] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hc hy.le)

theorem supported_ne (hq : Feasible q) (hr : Feasible r) (hne : q ≠ r) :
    ∃ ω : Menu H, ∃ i ∈ ω.val, q ω i ≠ r ω i := by
  by_contra! h
  apply hne
  funext ω i
  by_cases hi : i ∈ ω.val
  · exact h ω i hi
  · exact ((hq ω).2.1 i hi).trans ((hr ω).2.1 i hi).symm

def rowCost (q : RawProfile H) (ω : Menu H) : ℝ :=
  ∑ i ∈ ω.val, q ω i * Real.log (q ω i)

theorem rowCost_bound (hq : Feasible q) (hr : Feasible r)
    (ha : 0 < a) (hc : 0 < c) (he : a + c = 1) (ω : Menu H) :
    rowCost (a • q + c • r) ω ≤ a * rowCost q ω + c * rowCost r ω := by
  rw [rowCost,rowCost,rowCost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    Real.convexOn_mul_log.2 ((hq ω).1 i) ((hr ω).1 i) ha.le hc.le he

theorem rowCost_strict (hq : Feasible q) (hr : Feasible r)
    (ha : 0 < a) (hc : 0 < c) (he : a + c = 1) {ω : Menu H}
    {i : S} (hi : i ∈ ω.val) (hne : q ω i ≠ r ω i) :
    rowCost (a • q + c • r) ω < a * rowCost q ω + c * rowCost r ω := by
  rw [rowCost,rowCost,rowCost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun j _ =>
    Real.convexOn_mul_log.2 ((hq ω).1 j) ((hr ω).1 j) ha.le hc.le he)
    ⟨i,hi,Real.strictConvexOn_mul_log.2 ((hq ω).1 i) ((hr ω).1 i) hne ha hc he⟩

variable (T : ReducedTree S)

def cost (u : RawProfile T.support) : ℝ := ∑ ω, T.parameters.mass ω * rowCost u ω

theorem cost_strict {u v : RawProfile T.support} (hu : Feasible u) (hv : Feasible v)
    (hne : u ≠ v) (ha : 0 < a) (hc : 0 < c) (he : a + c = 1) :
    cost T (a • u + c • v) < a * cost T u + c * cost T v := by
  rw [cost,cost,cost,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro ω _
    rw [mul_left_comm a,mul_left_comm c,← mul_add]
    exact mul_le_mul_of_nonneg_left (rowCost_bound hu hv ha hc he ω) (T.parameters.mass_pos ω).le
  obtain ⟨ω,i,hi,hd⟩ := supported_ne hu hv hne
  refine ⟨ω,Finset.mem_univ _,?_⟩
  rw [mul_left_comm a,mul_left_comm c,← mul_add]
  exact mul_lt_mul_of_pos_left (rowCost_strict hu hv ha hc he hi hd) (T.parameters.mass_pos ω)

end CQL.Competitive
