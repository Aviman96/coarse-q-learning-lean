module

public import CQL.Bayesian.Following
import Mathlib.Tactic.Linarith

/-!
# Robust menu-wise optimality under the recommended plan

The margin is chosen before the prior and the shock stream. It may
depend on the known bonus.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support} {τ : ℝ}

def strictPlan (α : Law (Selector T.support)) (σ : ChoiceProfile T.support) (τ : ℝ) : Prop :=
  ∀ (z : α.Live) (ω : Menu T.support) s, s ∈ ω.val → s ≠ (z.val ω).val →
    D.value σ s + bonus τ z.val ω s <
      D.value σ (z.val ω).val + bonus τ z.val ω (z.val ω).val

theorem signal_strict (h : Marginals α σ) (hv : IsVE T (D.value σ) σ)
    (ht : 0 < τ) : D.strictPlan α σ τ :=
  fun z ω s hs hn => sub_pos.mp (ht.trans_le (D.bonus_gap h hv τ z ω s hs hn))

omit [Fintype Y] in
theorem pure_signal {φ : Selector T.support} (h : Marginals α (pureProfile φ))
    (z : α.Live) : z.val = φ := by
  funext ω
  apply Subtype.ext
  have hp := (h.positive ω (z.val ω).val).mpr ⟨z.val,z.property,rfl⟩
  by_contra hn
  simp [pureProfile_apply,hn] at hp

theorem pure_strict (φ : Selector T.support)
    (hs : IsStrictSelector T.support (D.value (pureProfile φ)) φ) :
    D.strictPlan (independent (pureProfile φ)) (pureProfile φ) 0 := by
  intro z ω s hm hn
  rw [pure_signal (pure_marginals φ).2 z] at hn ⊢
  simpa [bonus] using hs ω s hm hn

variable {D}

theorem strictPlan.margin (h : D.strictPlan α σ τ) :
    ∃ u > 0, ∀ (z : α.Live) (ω : Menu T.support) (v : Valuation S),
      (∀ s, |v s - D.value σ s| < 2*u) →
      ∀ s ∈ ω.val, s ≠ (z.val ω).val →
        v s + bonus τ z.val ω s < v (z.val ω).val + bonus τ z.val ω (z.val ω).val := by
  have he : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ (z : α.Live) (ω : Menu T.support) s,
      s ∈ ω.val → s ≠ (z.val ω).val →
      D.value σ s + bonus τ z.val ω s + 4*u <
        D.value σ (z.val ω).val + bonus τ z.val ω (z.val ω).val := by
    refine eventually_all.mpr fun z => eventually_all.mpr fun ω => eventually_all.mpr fun s => ?_
    by_cases hn : s ∈ ω.val ∧ s ≠ (z.val ω).val
    · have hp := h z ω s hn.1 hn.2
      have hh := div_pos (sub_pos.mpr hp) (by norm_num : (0 : ℝ) < 4)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with u hu
      intro _ _
      have h' := mem_Iio.mp hu
      linarith
    exact .of_forall fun _ h₁ h₂ => (hn ⟨h₁,h₂⟩).elim
  obtain ⟨u,hu,he'⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨u,hu,fun z ω v hv s hs hn => ?_⟩
  linarith only [he' z ω s hs hn,(abs_lt.mp (hv s)).2,
    (abs_lt.mp (hv (z.val ω).val)).1]

end CQL.Bayesian.Model
