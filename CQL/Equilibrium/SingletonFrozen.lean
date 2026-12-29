module

public import CQL.Equilibrium.SingletonShareMargin

/-! Appendix D, equation (D.12). Full singleton support gives every finite
selector a unique consistent valuation, including at the unshifted tree. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem selection_pos_of_singletons (single : ∀ s : S, {s} ∈ T.support.menus)
    (q : ChoiceProfile T.support) (s : S) : 0 < selectionMass T q s := by
  let row : Menu T.support := ⟨{s},single s⟩
  have certain : q.val row s = 1 := by
    have he := q.sum_row row
    change ∑ i ∈ ({s} : Finset S), q.val row i = 1 at he
    simpa only [sum_singleton] using he
  have bound := single_le_sum (f := fun ω : Menu T.support => T.parameters.mass ω*q.val ω s)
    (fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s)) (mem_univ row)
  rw [selectionMass_eq_sum_univ]
  rw [certain,mul_one] at bound
  exact (T.parameters.mass_pos row).trans_le bound

def selectorValues (a : Selector T.support) (z : ℝ) : Valuation S := fun s =>
  baseMean T (pureProfile a) s + singletonShare T (pureProfile a) s*z

theorem selectorValues_balance (single : ∀ s : S, {s} ∈ T.support.menus) (a : Selector T.support) (z : ℝ) (s : S) :
    selectorValues T a z s * selectionMass (shift T z) (pureProfile a) s = profileRewardMass (shift T z) (pureProfile a) s := by
  rw [profileRewardMass_singletonShift]
  have hp := selection_pos_of_singletons T single (pureProfile a) s
  change (profileRewardMass T (pureProfile a) s/selectionMass T (pureProfile a) s +
    mass0 T {s}/selectionMass T (pureProfile a) s*z)*selectionMass T (pureProfile a) s = _
  field_simp [hp.ne']

theorem strict_valuations_finite (single : ∀ s : S, {s} ∈ T.support.menus) :
    {u : Valuation S | IsStrictVE T u}.Finite := by
  let f := fun (a : Selector T.support) (s : S) => baseMean T (pureProfile a) s
  apply (Set.finite_range f).subset
  intro v hv
  obtain ⟨a,_,eq,_⟩ := hv
  refine ⟨a,funext fun s => ?_⟩
  exact (div_eq_iff (selection_pos_of_singletons T single (pureProfile a) s).ne').2 (eq.2 s).symm

end CQL.HighSingleton
