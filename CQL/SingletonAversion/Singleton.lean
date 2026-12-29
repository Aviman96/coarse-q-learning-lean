module

public import CQL.SingletonAversion.Assessment

/-!
# A signed adjustment for the absence of between-class choice

The test concerns the image of the physical menu under the class map.
It is performed before the restriction to classes of positive availability.
-/

@[expose] public section
noncomputable section
namespace CQL.SingletonAversion
open HighSingleton

variable {A S : Type*} [DecidableEq A] [DecidableEq S]

def singletonBonus (ρ : A → S) (z : ℝ) (ψ : PhysicalMenu A) : ℝ :=
  if (ψ.val.image ρ).card = 1 then z else 0

theorem physical_adjustment (ρ : A → S) (μ : PhysicalMenu A → A → ℝ)
    (z : ℝ) (ψ : PhysicalMenu A) (a : A) :
    ((ψ.val.image ρ).card = 1 →
      (0 < z → μ ψ a < addCommon μ (singletonBonus ρ z) ψ a) ∧
      (z < 0 → addCommon μ (singletonBonus ρ z) ψ a < μ ψ a)) ∧
    (2 ≤ (ψ.val.image ρ).card → addCommon μ (singletonBonus ρ z) ψ a = μ ψ a) := by
  constructor
  · intro hs
    rw [addCommon, singletonBonus, ite_eq_left hs]
    exact ⟨lt_add_of_pos_right _, add_lt_of_neg_right _⟩
  · intro hc
    rw [addCommon, singletonBonus, ite_eq_right (show (ψ.val.image ρ).card ≠ 1 by omega), add_zero]

variable [Fintype A] [Fintype S] (D : ObjectiveModel A S)

theorem singleton_fiber (z : ℝ) (ω : Menu D.reducedSupport) :
    fiberMean D (singletonBonus D.classOf z) ω = if ω.val.card = 1 then z else 0 := by
  have hc (ψ : PhysicalMenu A)
      (hψ : ψ ∈ Finset.univ.filter fun p : PhysicalMenu A =>
        p.val.image D.classOf = D.originalMenu ω.val) :
      D.mass ψ * singletonBonus D.classOf z ψ =
        D.mass ψ * (if ω.val.card = 1 then z else 0) := by
    rw [singletonBonus, (Finset.mem_filter.mp hψ).2, ObjectiveModel.originalMenu, Finset.card_map]
  rw [fiberMean, D.sum_fiber_eq_original, Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← D.fiberMass_eq_original, mul_div_cancel_left₀ _ ((D.mem_reducedSupport _).mp ω.property).ne']

variable (μ : PhysicalMenu A → A → ℝ) (z : ℝ)

/-- The physical modification gives exactly the reduced shift in equation (11). -/
theorem singleton_tree :
    tree D (addCommon μ (singletonBonus D.classOf z)) = shift (tree D μ) z := by
  suffices he : (tree D (addCommon μ (singletonBonus D.classOf z))).parameters.payoff =
      (shift (tree D μ) z).parameters.payoff from congrArg (withPayoffs D.reducedTree) he
  funext i
  have hc : i.1.val.card = 1 ↔ i.1.val = {i.2.val} := by
    constructor
    · intro h
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨i.2.property, fun _ hs =>
        Finset.card_le_one.mp h.le _ hs _ i.2.property⟩
    · exact fun h => (congrArg Finset.card h).trans (Finset.card_singleton _)
  refine (incidence_change D μ (singletonBonus D.classOf z) i).trans ?_
  rw [singleton_fiber]
  change _ = (tree D μ).parameters.payoff i + if i.1.val = {i.2.val} then z else 0
  simp only [hc]

theorem menu_law (ω : Finset D.ActiveClass) :
    mass0 (tree D (addCommon μ (singletonBonus D.classOf z))) ω = mass0 (tree D μ) ω := rfl

theorem competitive_payoff (ω : Menu D.reducedSupport) (hc : 2 ≤ ω.val.card) (s : D.ActiveClass) :
    payoff0 (tree D (addCommon μ (singletonBonus D.classOf z))) ω.val s =
      payoff0 (tree D μ) ω.val s := by
  have hn : ω.val ≠ {s} := by
    intro he
    rw [he, Finset.card_singleton] at hc
    omega
  rw [singleton_tree, payoff0_singletonShift (tree D μ) (fun _ => z) ω s, ite_eq_right hn, add_zero]

theorem singleton_payoff (s : D.ActiveClass) (hs : {s} ∈ D.reducedSupport.menus) :
    payoff0 (tree D (addCommon μ (singletonBonus D.classOf z))) {s} s =
      payoff0 (tree D μ) {s} s + z := by
  rw [singleton_tree]
  exact (payoff0_singletonShift (tree D μ) (fun _ => z) ⟨{s}, hs⟩ s).trans
    (congrArg (payoff0 (tree D μ) {s} s + ·) (ite_eq_left rfl))

theorem singleton_difference (s t : D.ActiveClass)
    (hs : {s} ∈ D.reducedSupport.menus) (ht : {t} ∈ D.reducedSupport.menus) :
    payoff0 (tree D (addCommon μ (singletonBonus D.classOf z))) {s} s -
      payoff0 (tree D (addCommon μ (singletonBonus D.classOf z))) {t} t =
        payoff0 (tree D μ) {s} s - payoff0 (tree D μ) {t} t := by
  rw [singleton_payoff D μ z s hs, singleton_payoff D μ z t ht, add_sub_add_right_eq_sub]

theorem singleton_assessment (β : Sensitivity) (v : Valuation D.ActiveClass) (s : D.ActiveClass) :
    assessment (tree D (addCommon μ (singletonBonus D.classOf z))) β v s =
      assessment (tree D μ) β v s + mass0 (tree D μ) {s} * z / propensity (tree D μ) β v s := by
  rw [singleton_tree, assessment_shift]

end CQL.SingletonAversion
