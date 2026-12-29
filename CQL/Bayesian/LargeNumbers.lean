module

public import CQL.Bayesian.Results
public import CQL.Bayesian.Sampling

/-!
# Simultaneous laws on the prescribed process

These statements concern the potential observations if every signal is
followed. They are used before establishing any stability claim and do
not impose an assumption on the actual process.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Filter MeasureTheory Set
open scoped Topology

variable {I : Type*} {x : ℕ → I} {f g : I → ℝ} {a b : ℝ}

theorem Tracks.ratio (hf : Tracks x f a) (hg : Tracks x g b) (hb : b ≠ 0) :
    Tendsto (fun n => totalAt f x n / totalAt g x n) atTop (𝓝 (a/b)) := by
  refine (Tendsto.div hf hg hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0) _ _

theorem Tracks.positive (hf : Tracks x f a) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < totalAt f x n := by
  filter_upwards [Tendsto.eventually hf (lt_mem_nhds ha)] with n hn
  by_contra! h
  exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))

namespace Model
variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y) {α : Law (Selector T.support)}
    {σ : ChoiceProfile T.support}

structure Typical (σ : ChoiceProfile T.support) (x : ℕ → Draw α Y) : Prop where
  live : ∀ k, 0 < (D.experiment α).mass (x k)
  counts : ∀ s, Tracks x (hit s) (selectionMass T σ s)
  earnings : ∀ s, Tracks x (D.receipt s) (D.value σ s * selectionMass T σ s)
  menus : ∀ ω, Tracks x (observedMenu ω) (T.parameters.mass ω)
  pairs : ∀ ω s, Tracks x (fun d => observedMenu ω d * hit s d)
    (T.parameters.mass ω * σ.val ω s)

theorem typical [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]
    (h : Marginals α σ) : ∀ᵐ x ∂(D.experiment α).stream, D.Typical σ x := by
  have hc := ae_all_iff.mpr (fun s => (D.experiment α).tracks (hit s))
  have hr := ae_all_iff.mpr (fun s => (D.experiment α).tracks (D.receipt s))
  have hm := ae_all_iff.mpr (fun ω => (D.experiment α).tracks (observedMenu ω))
  have hp := ae_all_iff.mpr (fun ω => ae_all_iff.mpr (fun s =>
    (D.experiment α).tracks (fun d => observedMenu ω d * hit s d)))
  filter_upwards [(D.experiment α).support,hc,hr,hm,hp] with x hx h₁ h₂ h₃ h₄
  refine ⟨hx,fun s => ?_,fun s => ?_,fun ω => ?_,fun ω s => ?_⟩
  · rw [← D.experiment_hit h s]
    exact h₁ s
  · rw [← D.experiment_receipt h s]
    exact h₂ s
  · rw [← D.experiment_observedMenu α ω]
    exact h₃ ω
  · rw [← D.experiment_pair h ω s]
    exact h₄ ω s

variable {D} {x : ℕ → Draw α Y}

theorem Typical.ratio (hx : D.Typical σ x) (s : S) :
    Tendsto (fun n => totalAt (D.receipt s) x n / totalAt (hit s) x n)
      atTop (𝓝 (D.value σ s)) := by
  simpa only [mul_div_cancel_right₀ _ (D.selected σ s).ne'] using
    (hx.earnings s).ratio (hx.counts s) (D.selected σ s).ne'

theorem Typical.conditional (hx : D.Typical σ x) (ω : Menu T.support) (s : S) :
    Tendsto (fun n => totalAt (fun d => observedMenu ω d * hit s d) x n /
      totalAt (observedMenu ω) x n) atTop (𝓝 (σ.val ω s)) := by
  simpa only [mul_div_cancel_left₀ _ (T.parameters.mass_pos ω).ne'] using
    (hx.pairs ω s).ratio (hx.menus ω) (T.parameters.mass_pos ω).ne'

end Model
end CQL.Bayesian
