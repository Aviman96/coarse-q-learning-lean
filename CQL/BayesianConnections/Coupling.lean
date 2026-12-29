module

public import CQL.BayesianConnections.History

/-!
# Adaptive choices and arbitrary initial values

December §6, line 1859, Appendix H, lines 9110–9128, footnote 44.
A common decision rule can use the full past list and the current
valuation. Exogenous inputs such as menus and randomization are fixed
pathwise. A reward label is read only after the class is chosen.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.BayesianConnections
open Bayesian NormalLearning

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    (κ : Prior S) (v₀ : Valuation S) (r : Y → ℝ)

/-- The choices themselves coincide when the history and mean vectors
enter the same policy with the same exogenous inputs. -/
theorem adaptive [Nonempty Y] {a : S → Y → ℝ} (ha : PositiveShapes a)
    (hm : ∀ s, shapeMass a s = κ.val s ∧ prediction r a s = v₀ s) (w : Noise S)
    (choose : ℕ → List (S × Y) → Valuation S → S) (draw : ℕ → S → Y)
    (c d : ℕ → S)
    (hc : ∀ k, let l := observations c (fun j => draw j (c j)) k
      c k = choose k l (prediction r (post a l)))
    (hd : ∀ k, let y := fun j => draw j (d j)
      d k = choose k (observations d y k) (estimate w κ v₀ d (r ∘ y) k)) :
    c = d ∧ ∀ k,
      prediction r (post a (observations c (fun j => draw j (c j)) k)) =
        estimate w κ v₀ d (fun j => r (draw j (d j))) k := by
  have he : c = d := by
    funext k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hl : observations c (fun j => draw j (c j)) k =
          observations d (fun j => draw j (d j)) k := by
        apply List.map_congr_left
        intro j hj
        simp only [ih j (List.mem_range.mp hj)]
      rw [hc k,hd k,hl,finite_mean κ v₀ d r ha hm,estimate_eq]
  subst d
  refine ⟨rfl,fun k => ?_⟩
  rw [finite_mean κ v₀ c r ha hm,estimate_eq]
  rfl

/-- On every feasible logit prefix the menu and adaptive choice factors
in the two likelihoods agree. Their common positive value can be used
as the factor in `common_history`, also at zero sensitivity. -/
theorem logit_factor [Nonempty Y] {a : S → Y → ℝ} (ha : PositiveShapes a)
    (hm : ∀ s, shapeMass a s = κ.val s ∧ prediction r a s = v₀ s) (w : Noise S)
    (β : Sensitivity) (c : ℕ → S) (y : ℕ → Y) (k : ℕ)
    (menu : ℕ → Finset S) (p : ℕ → ℝ) (hp : ∀ j < k, 0 < p j ∧ c j ∈ menu j) :
    let b := ∏ j ∈ Finset.range k, p j *
      logit β (prediction r (post a (observations c y j))) (menu j) (c j)
    0 < b ∧ b = ∏ j ∈ Finset.range k, p j *
      logit β (estimate w κ v₀ c (r ∘ y) j) (menu j) (c j) := by
  refine ⟨Finset.prod_pos fun j hj => ?_,Finset.prod_congr rfl fun j _ => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hp j (Finset.mem_range.mp hj)
    exact mul_pos h₁ ((logit_pos_iff _ _ _ _).mpr h₂)
  · rw [estimate_eq,finite_mean κ v₀ c r ha hm]

/-- Two bracketing labels suffice for the whole family of classes. Every
original objective law pushes forward to the same real reward distribution
as tested by arbitrary real functions. The full enlarged prior has positive
predictive mass at every label, including the two new ones. -/
theorem arbitrary_initial_values :
    ∃ l u : ℝ, (∀ j, l < r j ∧ r j < u) ∧ (∀ s, l < v₀ s ∧ v₀ s < u) ∧
      (∀ p : Law Y, p.pad.mass none = 0 ∧ p.pad.mass (some none) = 0 ∧
        (∀ j, p.pad.mass (some (some j)) = p.mass j) ∧
        ∀ f : ℝ → ℝ, ∑ j, p.pad.mass j * f (pad l u r j) = ∑ j, p.mass j * f (r j)) ∧
      ∃ a : S → Option (Option Y) → ℝ, ∃ P, PositiveShapes a ∧ ProductPrior a P ∧
        IsProbabilityMeasure P ∧ (∀ s j, 0 < predictive a s j) ∧
        (∀ s, shapeMass a s = κ.val s ∧ prediction (pad l u r) a s = v₀ s) ∧
        ∀ (c : ℕ → S) (y : ℕ → Y) (k : ℕ),
          prediction (pad l u r) (post a (observations c (fun j => some (some (y j))) k)) =
            learningValuation κ v₀ c (r ∘ y) k := by
  obtain ⟨l,u,hr,hv,a,ha,hm⟩ := initial_values r v₀ κ.val κ.property
  obtain ⟨P,hP⟩ := ProductPrior.exists_prior a
  refine ⟨l,u,hr,hv,fun p => ⟨rfl,rfl,fun _ => rfl,p.pad_preserves r l u⟩,
    a,P,ha,hP,hP.probability ha,ha.predictive,hm,fun c y k => ?_⟩
  exact finite_mean κ v₀ c _ ha hm (fun j => some (some (y j))) k

end CQL.BayesianConnections
