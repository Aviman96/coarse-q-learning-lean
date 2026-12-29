module

public import CQL.Critical.Intervention

/-!
# Propagation through the active subgraph

An intervening vertex belonging to only one menu can be skipped.
Its two incident edges must occur in that same menu. This also
covers empty active subgraphs and graphs with one active vertex.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {i j k : S}

theorem Together.skip (ha : ¬Active H j) (h : Together H i j) (h' : Together H j k) :
    Together H i k := by
  obtain ⟨ω,hi,hj⟩ := h
  obtain ⟨τ,hj',hk⟩ := h'
  obtain rfl := single_menu ha hj hj'
  exact ⟨ω,hi,hk⟩

theorem propagate {P : S → Prop} (hc : HighSingleton.Connected T)
    (hi : Active T.support i) (hp : P i)
    (step : ∀ a b, Active T.support a → Active T.support b →
      Together T.support a b → a ≠ b → P a → P b)
    (hj : Active T.support j) : P j := by
  have move (a b : S) (ha : Active T.support a) (hb : Active T.support b)
      (h : Together T.support a b) (h₁ : P a) : P b := by
    by_cases he : a = b
    · exact he ▸ h₁
    exact step a b ha hb h he h₁
  have reach (x : S) : ∃ a, Active T.support a ∧ P a ∧ Together T.support a x := by
    induction hc i x with
    | refl => exact ⟨i,hi,hp,Together.same _ _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨a,ha,h₁,hab⟩ := ih
      obtain ⟨ω,hω⟩ := hbc.2
      have ht : Together T.support b c := ⟨ω,(mem_pairMenus T b c).mp hω⟩
      by_cases hb : Active T.support b
      · exact ⟨b,hb,move a b ha hb hab h₁,ht⟩
      exact ⟨a,ha,h₁,hab.skip hb ht⟩
  obtain ⟨a,ha,h₁,haj⟩ := reach j
  exact move a j ha hj haj h₁

theorem constant_assessment (h : ¬Active T.support i) (v w : Valuation S) :
    assessment T 1 v i = assessment T 1 w i := by
  obtain ⟨ω,hω⟩ := menusFor_nonempty T.support i
  have he (z : Valuation S) : assessment T 1 z i = payoff0 T ω.val i := by
    calc
      _ = ∑ τ ∈ menusFor T.support i, conditionalWeight T 1 z i τ * payoff0 T ω.val i := by
        rw [assessment_eq_weightedSum]
        apply Finset.sum_congr rfl
        intro τ hτ
        rw [single_menu h (mem_menusFor.mp hτ) (mem_menusFor.mp hω)]
      _ = _ := by rw [← Finset.sum_mul,sum_conditionalWeight,one_mul]
  exact (he v).trans (he w).symm

end CQL.Critical
