module

public import CQL.Core.ParameterSpace
public import CQL.Core.Equilibrium
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Comparing the values of two winners

For a fixed pure menu selector, compare conditional payoffs after
multiplication by both masses. The test only has to separate distinct
winners. A class shift supplies a nonzero value of this linear form
even for supports lacking one or all singleton menus.
-/

@[expose] public section
noncomputable section
namespace CQL.WinnerOrder
open MeasureTheory Set
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
variable (a : Selector H) (m : Menu H → ℝ)

def mass (i : S) : ℝ := ∑ ω, m ω * (pureProfile a).val ω i

def reward (i : S) : (Incidence H → ℝ) →ₗ[ℝ] ℝ :=
  ∑ ω : Menu H, (m ω * (pureProfile a).val ω i) •
    LinearMap.proj (⟨ω,a ω⟩ : Incidence H)

def comparison (i j : S) : (Incidence H → ℝ) →ₗ[ℝ] ℝ :=
  mass a m j • reward a m i - mass a m i • reward a m j

theorem mass_pos {i : S} (hi : i ∈ WinningClasses a) (hm : ∀ ω, 0 < m ω) :
    0 < mass a m i := by
  obtain ⟨ω,rfl⟩ := hi
  apply Finset.sum_pos' (fun ν _ => mul_nonneg (hm ν).le ((pureProfile a).nonneg ν _))
  exact ⟨ω,Finset.mem_univ _,by simpa using hm ω⟩

theorem reward_apply (i : S) (π : Incidence H → ℝ) :
    reward a m i π = ∑ ω, m ω * (pureProfile a).val ω i * π ⟨ω,a ω⟩ := by
  rw [reward,LinearMap.sum_apply]
  rfl

theorem reward_shift (i : S) (u : S → ℝ) :
    reward a m i (fun e => u e.2.val) = mass a m i * u i := by
  rw [reward_apply,mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : i = (a ω).val <;> simp [h]

theorem comparison_ne_zero {i j : S} (hi : i ∈ WinningClasses a)
    (hj : j ∈ WinningClasses a) (hij : i ≠ j) (hm : ∀ ω, 0 < m ω) :
    comparison a m i j ≠ 0 := by
  intro hz
  let u := fun s : S => if s = i then (1:ℝ) else 0
  have he := DFunLike.congr_fun hz (fun e : Incidence H => u e.2.val)
  simp only [comparison,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    reward_shift,LinearMap.zero_apply] at he
  exact (mul_pos (mass_pos a m hj hm) (mass_pos a m hi hm)).ne'
    (by simpa [u,hij.symm] using he)

theorem comparison_null {i j : S} (hi : i ∈ WinningClasses a)
    (hj : j ∈ WinningClasses a) (hij : i ≠ j) (hm : ∀ ω, 0 < m ω) :
    volume {π | comparison a m i j π = 0} = 0 := by
  have hk : (comparison a m i j).ker ≠ ⊤ :=
    fun h => comparison_ne_zero a m hi hj hij hm (LinearMap.ker_eq_top.mp h)
  exact Measure.addHaar_submodule volume _ hk

variable (p : Parameters H)

theorem reward_eq (i : S) :
    reward a p.mass i p.payoff = profileRewardMass ⟨H,p⟩ (pureProfile a) i := by
  rw [reward_apply,profileRewardMass_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : i = (a ω).val
  · subst i
    rw [payoff0_of_mem (⟨H,p⟩ : ReducedTree S) ω.property (a ω).property]
  · simp [h]

theorem balance {v : Valuation S} (ha : IsStrictSelector H v a) (hv : v ∈ veSet ⟨H,p⟩)
    (i : S) : reward a p.mass i p.payoff = v i * mass a p.mass i := by
  obtain ⟨q,hq⟩ := hv
  obtain rfl : q = pureProfile a := (ha.greedy_iff q).mp hq.1
  rw [reward_eq,← hq.2 i,selectionMass_eq_sum_univ]
  rfl

theorem tied {v : Valuation S} (ha : IsStrictSelector H v a) (hv : v ∈ veSet ⟨H,p⟩)
    {i j : S} (he : v i = v j) : comparison a p.mass i j p.payoff = 0 := by
  rw [comparison,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,balance a p ha hv i,balance a p ha hv j,he,sub_eq_zero]
  ac_rfl

end CQL.WinnerOrder
