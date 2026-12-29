module

public import CQL.Bayesian.LogLikelihood
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed Berk–Nash equilibrium and strong uniformity

Every probability on the product of class simplices concentrated on
minimizers gives the same expected utilities. A Dirac probability witnesses
existence. We quantify over arbitrary plan mixtures with given marginals.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Filter

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]

instance : MeasurableSpace (Law Y) :=
  MeasurableSpace.comap Law.mass inferInstance

instance : MeasurableSingletonClass (Law Y) where
  measurableSet_singleton q := by
    refine ⟨{q.mass}, measurableSet_singleton _, ?_⟩
    ext p
    change p.mass = q.mass ↔ p = q
    exact ⟨fun h => Law.ext (congrFun h), congrArg Law.mass⟩

namespace Model
variable {T : ReducedTree S} (D : Model T Y)

def utility (q : S → Law Y) (φ : Selector T.support) : ℝ :=
  ∑ i : Menu T.support × Y, D.reward i.2 * (D.subjectiveLaw q φ).mass i

theorem utility_formula (q : S → Law Y) (φ : Selector T.support) :
    D.utility q φ = ∑ ω, D.subjective.val ω * D.beliefsValue q (φ ω).val := by
  rw [utility, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [beliefsValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [subjectiveLaw, outcome]
  ring

def Optimal (q : S → Law Y) (φ : Selector T.support) : Prop :=
  ∀ ψ, D.utility q ψ ≤ D.utility q φ

theorem optimal_iff (q : S → Law Y) (φ : Selector T.support) :
    D.Optimal q φ ↔ ∀ ω, Maximizes T.support (D.beliefsValue q) ω (φ ω).val := by
  constructor
  · intro h ω
    refine ⟨(φ ω).property, fun r hr => ?_⟩
    by_contra! hlt
    have hex (m : Menu T.support) :=
      Finset.exists_max_image m.val (D.beliefsValue q) (T.support.menu_ne _ m.property)
    let ψ : Selector T.support := fun m => ⟨(hex m).choose, (hex m).choose_spec.1⟩
    have hm (m : Menu T.support) : Maximizes T.support (D.beliefsValue q) m (ψ m).val :=
      (hex m).choose_spec
    have hh := h ψ
    rw [utility_formula, utility_formula] at hh
    exact hh.not_gt (Finset.sum_lt_sum
      (fun m _ => mul_le_mul_of_nonneg_left ((hm m).2 _ (φ m).property)
        (D.subjective.property.1 m).le)
      ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (hlt.trans_le ((hm ω).2 _ hr)) (D.subjective.property.1 ω)⟩)
  · intro h ψ
    rw [utility_formula, utility_formula]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left ((h m).2 _ (ψ m).property) (D.subjective.property.1 m).le

def StronglyUniform (α : Law (Selector T.support)) : Prop :=
  ∀ φ, 0 < α.mass φ → ∀ q, D.Minimizer α q → D.Optimal q φ

def BerkNash (α : Law (Selector T.support)) : Prop :=
  ∃ ν : Measure (S → Law Y), IsProbabilityMeasure ν ∧
    (∀ᵐ q ∂ν, D.Minimizer α q) ∧
    ∀ φ, 0 < α.mass φ → ∀ ψ,
      (∫ q, D.utility q ψ ∂ν) ≤ ∫ q, D.utility q φ ∂ν

variable {σ : ChoiceProfile T.support} {α : Law (Selector T.support)}

theorem belief_payoff (h : Marginals α σ) {ν : Measure (S → Law Y)}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ q ∂ν, D.Minimizer α q) (φ : Selector T.support) :
    (∫ q, D.utility q φ ∂ν) = D.utility (D.pool σ) φ := by
  calc
    _ = ∫ _ : S → Law Y, D.utility (D.pool σ) φ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hν] with q hq
      rw [(D.minimizer h q).mp hq]
    _ = _ := by simp

theorem strong_uniformity (h : Marginals α σ) :
    D.BerkNash α ↔ D.StronglyUniform α := by
  constructor
  · rintro ⟨ν,hp,hν,ho⟩ φ hφ q hq ψ
    rw [(D.minimizer h q).mp hq, ← D.belief_payoff h hν ψ, ← D.belief_payoff h hν φ]
    exact ho φ hφ ψ
  · intro hu
    have hm := (D.minimizer h _).mpr rfl
    have he : ∀ᵐ q ∂Measure.dirac (D.pool σ), D.Minimizer α q := by
      rw [ae_dirac_eq]
      exact hm
    refine ⟨Measure.dirac (D.pool σ), inferInstance, he, fun φ hp ψ => ?_⟩
    rw [D.belief_payoff h he, D.belief_payoff h he]
    exact hu φ hp _ hm ψ

theorem equilibrium_iff (h : Marginals α σ) :
    IsVE T (D.value σ) σ ↔ D.BerkNash α := by
  rw [D.equilibrium, h.greedy_iff, D.strong_uniformity h]
  constructor
  · intro hg φ hp q hq
    rw [(D.minimizer h q).mp hq, D.optimal_iff]
    exact hg φ hp
  · intro hu φ hp
    exact (D.optimal_iff _ _).mp (hu φ hp _ ((D.minimizer h _).mpr rfl))

theorem any_mixture (σ : ChoiceProfile T.support) :
    IsVE T (D.value σ) σ ↔ ∀ α, Marginals α σ → D.BerkNash α := by
  exact ⟨fun hv _ h => (D.equilibrium_iff h).mp hv,
    fun hb => (D.equilibrium_iff (independent_marginals σ)).mpr
      (hb _ (independent_marginals σ))⟩

end Model
end CQL.Bayesian
