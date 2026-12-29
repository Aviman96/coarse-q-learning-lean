module

public import CQL.Bayesian.BerkNash

/-!
# Behavioral rules and all plan mixtures

December §6, line 1859, Appendix H, lines 9157–9193, 9274–9307.
Singleton menus identify even those classes that are never chosen
in larger menus. Zero outcome probabilities are retained throughout.
-/

@[expose] public section
noncomputable section

namespace CQL.BayesianConnections
open Bayesian

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

/-- Every plan lottery has exactly one feasible behavioral rule. -/
theorem behavior (α : Law (Selector T.support)) :
    ∃! σ, Marginals α σ := by
  let q : RawProfile T.support := fun ω s => ∑ φ, α.mass φ * (pureProfile φ).val ω s
  have hq : Feasible q := by
    intro ω
    refine ⟨fun s => Finset.sum_nonneg fun φ _ =>
      mul_nonneg (α.nonneg φ) ((pureProfile φ).nonneg ω s),fun s hs => ?_,?_⟩
    · exact Finset.sum_eq_zero fun φ _ => by rw [(pureProfile φ).of_notMem ω hs,mul_zero]
    · unfold q
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,ChoiceProfile.sum_row,mul_one,α.total]
  exact ⟨⟨q,hq⟩,fun _ _ => rfl,fun _ h =>
    Subtype.ext (funext fun ω => funext fun s => (h ω s).symm)⟩

/-- Identification by observed joint frequencies is equivalent to KL
minimization. Each equality applies also at zero joint mass. -/
theorem identification (h : Marginals α σ) (q : S → Law Y) :
    (∀ s, 0 < mass0 T {s} ∧ mass0 T {s} ≤ selectionMass T σ s) ∧
    (D.Minimizer α q ↔ q = D.pool σ) ∧
    (q = D.pool σ ↔ ∀ s y, selectionMass T σ s * (q s).mass y = D.joint σ s y) := by
  refine ⟨D.selection_floor σ,D.minimizer h q,?_,?_⟩
  · rintro rfl
    exact D.pool_mass σ
  · intro hm
    exact funext fun s => Law.ext fun y => mul_left_cancel₀ (D.selected σ s).ne'
      ((hm s y).trans (D.pool_mass σ s y).symm)

/-- Each mixture has the same equivalence. With a specified valuation,
consistency is necessary in addition to optimality. -/
theorem mixture (h : Marginals α σ) (v : Valuation S) :
    (D.BerkNash α ↔ D.StronglyUniform α) ∧
      (IsVE T v σ ↔ v = D.value σ ∧ D.StronglyUniform α) := by
  refine ⟨D.strong_uniformity h,?_⟩
  rw [← D.strong_uniformity h,← D.equilibrium_iff h]
  constructor
  · intro hv
    exact ⟨D.value_unique hv,D.value_unique hv ▸ hv⟩
  · rintro ⟨rfl,hv⟩
    exact hv

/-- Every feasible rule has a realizing lottery. Quantification includes
arbitrary correlations between the rows of a plan. -/
theorem correspondence (σ : ChoiceProfile T.support) (v : Valuation S) :
    (∃ α, Marginals α σ) ∧
    (IsVE T v σ ↔ v = D.value σ ∧
      ∀ α, Marginals α σ → D.BerkNash α ∧ D.StronglyUniform α) := by
  refine ⟨⟨_,independent_marginals σ⟩,?_,?_⟩
  · intro hv
    refine ⟨D.value_unique hv,fun α h => ?_⟩
    obtain ⟨hb,he⟩ := mixture D h v
    have hu := (he.mp hv).2
    exact ⟨hb.mpr hu,hu⟩
  · rintro ⟨he,h⟩
    have hi := independent_marginals σ
    exact (mixture D hi v).2.mpr ⟨he,(h _ hi).2⟩

/-- Conversely every mixed Berk–Nash equilibrium gives an ordinary
VE with its own behavioral marginals and a uniquely determined value. -/
theorem converse (h : D.BerkNash α) :
    D.StronglyUniform α ∧ ∃ σ, Marginals α σ ∧ ∃! v, IsVE T v σ := by
  obtain ⟨σ,hm,_⟩ := behavior α
  exact ⟨(D.strong_uniformity hm).mp h,σ,hm,D.value σ,
    (D.equilibrium_iff hm).mpr h,fun _ hv => D.value_unique hv⟩

end CQL.BayesianConnections
