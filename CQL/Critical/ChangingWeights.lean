module

public import CQL.Critical.Intervention
public import CQL.Folds.PayoffTransfer

/-!
# An incidence payoff with a nonzero response

Use the rival's choice probability on each menu as the payoff on
that menu. In the focal row the assessment derivative is then the
negative of a strictly positive variance. Only the original payoff
coordinates are used.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

theorem state_entry (T : ReducedTree S) (v : Valuation S) (i j : S) :
    stateMatrix (evaluate T) (v,1) i j =
      fderiv ℝ (assessment T 1) v (Pi.single j 1) i := by
  have he : (fun y => evaluate T (y,(1:ℝ))) = assessment T 1 := by
    funext y
    simp [evaluate]
  have hh := (analytic_evaluate T (v,1)).differentiableAt.hasFDerivAt.comp
    (f := fun y : Valuation S => (y,(1:ℝ))) v (hasFDerivAt_prodMk_left v (1:ℝ))
  simp only [Function.comp_def,he] at hh
  rw [hh.fderiv]
  rfl

theorem variance (T : ReducedTree S) (v : Valuation S)
    (hp : ∀ ω : Menu T.support, i ∈ ω.val → payoff0 T ω.val i = logit 1 v ω.val j)
    (hv : ∃ ω τ : Menu T.support, i ∈ ω.val ∧ i ∈ τ.val ∧
      logit 1 v ω.val j ≠ logit 1 v τ.val j) :
    stateMatrix (evaluate T) (v,1) i j ≠ 0 := by
  let c := assessment T 1 v i
  rw [state_entry,assessment_partial_eq_centered_sub T 1 v i j c]
  apply mul_ne_zero (by norm_num)
  apply ne_of_gt
  obtain ⟨ω,τ,hω,hτ,hne⟩ := hv
  obtain ⟨σ,hσ,hn⟩ : ∃ σ : Menu T.support, i ∈ σ.val ∧ logit 1 v σ.val j ≠ c := by
    by_cases h : logit 1 v ω.val j = c
    · exact ⟨τ,hτ,fun he => hne (h.trans he.symm)⟩
    exact ⟨ω,hω,h⟩
  apply Finset.sum_pos'
  · intro r hr
    have hi := mem_menusFor.mp hr
    rw [hp r hi,mul_assoc,← sq]
    exact mul_nonneg ((conditionalWeight_pos_iff T 1 v i r).mpr hi).le (sq_nonneg _)
  · refine ⟨σ,mem_menusFor.mpr hσ,?_⟩
    rw [hp σ hσ,mul_assoc,← sq]
    exact mul_pos ((conditionalWeight_pos_iff T 1 v i σ).mpr hσ)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

def response (m : PositiveSimplex (Menu H)) (i j : S) (x : Plane S)
    (π : Incidence H → ℝ) :=
  stateMatrix (evaluate ⟨H,table m π⟩) x i j

theorem response_witness (m : PositiveSimplex (Menu H)) (ha : Active H i)
    (hp : Together H i j) : ∃ x π, response m i j x π ≠ 0 := by
  obtain ⟨v,ω,τ,hω,hτ,hv⟩ := varying ha hp
  let π : Incidence H → ℝ := fun u => logit 1 v u.1.val j
  refine ⟨(v,1),π,variance ⟨H,table m π⟩ v ?_ ⟨ω,τ,hω,hτ,hv⟩⟩
  intro σ hσ
  rw [payoff0_of_mem _ σ.property hσ]
  rfl

end CQL.Critical
