module

public import CQL.Bayesian.Control
public import CQL.Bayesian.Traces

/-!
# Necessity under positive probability of eventual adherence

We allow arbitrary choices at ties, and an arbitrary finite prefix. The
positive-probability hypothesis can even use outer probability.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} {D : Model T Y}
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}
    {x : ℕ → Draw α Y} {a : S → Y → ℝ} {u : ℕ → S} {φ : Selector T.support}

omit [DecidableEq Y] [Nonempty Y] in
theorem Typical.recurrent (hx : D.Typical σ x) (ω : Menu T.support) :
    ∃ᶠ k in atTop, (x k).1 = ω := by
  intro hn
  have he : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] fun k => observedMenu ω (x k) := by
    filter_upwards [hn] with k hk
    simp [observedMenu,hk]
  have hl := limit_sum_change he (hx.menus ω) 0
  simp only [Finset.sum_const_zero,add_zero,zero_div] at hl
  exact (T.parameters.mass_pos ω).ne' (tendsto_nhds_unique hl tendsto_const_nhds)

theorem Typical.greedy (hx : D.Typical (pureProfile φ) x) (ha : PositiveShapes a)
    (hm : D.Myopic a 0 x u) (hp : ∀ᶠ k in atTop, u k = (φ (x k).1).val)
    (h : Marginals α (pureProfile φ)) :
    IsVE T (D.value (pureProfile φ)) (pureProfile φ) := by
  have hf : u =ᶠ[atTop] intended x := by
    filter_upwards [hp] with k hk
    rw [hk,intended,prescribed,pure_signal h]
  have ht := tendsto_pi_nhds.mp (hx.learn ha hf)
  apply (D.equilibrium _).mpr
  intro ω s hs
  have hs' : s = (φ ω).val := by
    by_contra hn
    simp [pureProfile_apply,hn] at hs
  subst s
  refine ⟨(φ ω).property,fun j hj => ?_⟩
  by_contra! hgt
  obtain ⟨k,hk,h₁,h₂⟩ := ((hx.recurrent ω).and_eventually
    (hp.and ((ht _).eventually_lt (ht _) hgt))).exists
  have h₃ := (hm k).2 j (by rw [hk]; exact hj)
  rw [h₁,hk] at h₃
  exact h₂.not_ge (by simpa [score,bonus] using h₃)

variable [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]

theorem eventual_plan (h : Marginals α (pureProfile φ)) (ha : PositiveShapes a)
    (hp : 0 < (D.experiment α).stream
      {x | ∃ u, D.Myopic a 0 x u ∧ ∀ᶠ k in atTop, u k = (φ (x k).1).val}) :
    IsVE T (D.value (pureProfile φ)) (pureProfile φ) := by
  by_contra hn
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp (D.typical h))
  rintro y ⟨u,hu,he⟩ hy
  exact hn (hy.greedy ha hu he h)

end CQL.Bayesian.Model
