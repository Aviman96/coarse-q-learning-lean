module

public import CQL.Quotient.PoincareBendixson

/-!
# Periodic limits after entry into a compact trap

No smoothness on the entire ambient plane is required. The initial
part of the trajectory need not be contained in the compact set.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarLimit
open Set Filter CQL.Persistence
open scoped Topology

theorem limits_time_shift {E : Type*} [MetricSpace E] (γ : ℝ → E) (s : ℝ) :
    realTimeLimits (fun t => γ (t+s)) = realTimeLimits γ := by
  ext x
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨fun n => t n + s,tendsto_atTop_add_const_right _ _ ht,he⟩
  · rintro ⟨t,ht,he⟩
    refine ⟨fun n => t n - s,?_,?_⟩
    · simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) ht
    simpa only [sub_add_cancel] using he

variable {F : Plane → Plane} {D : Set Plane} {γ : ℝ → Plane}

theorem eventually_periodic_limit (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) (hD : IsCompact D)
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Ici 0)) (hm : ∀ᶠ t in atTop, γ t ∈ D)
    (hreg : ∀ q ∈ realTimeLimits γ, F q ≠ 0) :
    ∃ η : ℝ → Plane, ∃ T > (0 : ℝ), (∀ t, HasDerivAt η (F (η t)) t) ∧
      Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits γ = range η := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hm.and (eventually_ge_atTop (0 : ℝ)))
  have hu : Solution univ F γ := ⟨fun _ _ => mem_univ _,hγ⟩
  have huv : Solution D F (fun t => γ (t+s)) :=
    ⟨fun t ht => (hs _ (le_add_of_nonneg_left ht)).1,(hu.shift (hs s le_rfl).2).curve⟩
  rw [← limits_time_shift γ s] at hreg ⊢
  exact poincare_bendixson hf hD huv hreg

end CQL.PlanarLimit
