module

public import CQL.Bayesian.Stability
public import CQL.Bayesian.Deviation

/-!
# Realized adherence, posterior means and menu frequencies on one event

We first fix a strict recommended plan, possibly made strict by a
bonus. The event and the prior radius are common to every positive
product prior in the specified neighborhood and every myopic choice.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open Filter MeasureTheory Set
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {T : ReducedTree S} {D : Model T Y} {α : Law (Selector T.support)}
    {a : S → Y → ℝ} {τ : ℝ} {x : ℕ → Draw α Y} {u : ℕ → S} {σ : ChoiceProfile T.support}

def shares (x : ℕ → Draw α Y) (u : ℕ → S) (ω : Menu T.support) (s : S) (n : ℕ) :=
  (∑ k ∈ Finset.range n, if (x k).1 = ω ∧ u k = s then (1:ℝ) else 0) /
    (∑ k ∈ Finset.range n, if (x k).1 = ω then (1:ℝ) else 0)

omit [Nonempty Y] [DecidableEq Y] in
theorem Typical.shares_limit (hx : D.Typical σ x) (hu : u = intended x)
    (ω : Menu T.support) (s : S) :
    Tendsto (shares x u ω s) atTop (𝓝 (σ.val ω s)) := by
  subst u
  refine (hx.conditional ω s).congr (fun n => ?_)
  rw [shares,totalAt,totalAt]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hm : (x k).1 = ω <;> simp [observedMenu,hm,hit,intended]

omit [Nonempty Y] in
theorem strictPlan.eventual_strict (hg : D.strictPlan α σ τ)
    (ht : Tendsto (D.values a x u) atTop (𝓝 (D.value σ))) :
    ∀ᶠ k in atTop, ∀ z : α.Live, ∀ ω : Menu T.support,
      ∀ s ∈ ω.val, s ≠ (z.val ω).val →
        D.values a x u k s + bonus τ z.val ω s <
          D.values a x u k (z.val ω).val + bonus τ z.val ω (z.val ω).val := by
  obtain ⟨r,hr,hg'⟩ := hg.margin
  have he : ∀ᶠ k in atTop, ∀ s, |D.values a x u k s - D.value σ s| < 2*r := by
    refine eventually_all.mpr fun s => ?_
    have hf := (tendsto_pi_nhds.mp ht s).sub_const (D.value σ s)
    rw [sub_self] at hf
    exact (hf.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity)))
  filter_upwards [he] with k hk z ω
  exact hg' z ω _ hk

variable [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]

theorem strictPlan.learn (hg : D.strictPlan α σ τ) (h : Marginals α σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (∃ b P, PositiveShapes b ∧ ProductPrior b P ∧ concentrated P (D.pool σ) δ) ∧
    ∃ E, MeasurableSet E ∧ 1 - ε < (D.experiment α).stream.real E ∧
      ∀ b P, PositiveShapes b → ProductPrior b P → concentrated P (D.pool σ) δ →
      ∀ y ∈ E, (∃ v, D.Myopic b τ y v) ∧
        ∀ v, D.Myopic b τ y v →
          v = intended y ∧ Tendsto (D.values b y v) atTop (𝓝 (D.value σ)) ∧
          ∀ ω s, Tendsto (shares y v ω s) atTop (𝓝 (σ.val ω s)) := by
  obtain ⟨E,hE,hp,he⟩ := hg.assurance h hε
  obtain ⟨δ,hd,hδ⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨δ,hδ,concentrated_exists _ hδ,E,hE,hp,?_⟩
  intro b P hb hP hz y hy
  obtain ⟨hx,hm,hf⟩ := hd b P hb hP hz y hy
  refine ⟨⟨intended y,hm⟩,fun v hv => ⟨hf v hv,?_,hx.shares_limit (hf v hv)⟩⟩
  exact hx.learn hb (.of_eq (hf v hv))

end CQL.Bayesian.Model
