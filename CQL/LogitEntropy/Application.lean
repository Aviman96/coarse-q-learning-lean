module

public import CQL.LogitEntropy.Optimizer

/-! # The uniform limit and the simultaneous rule on all supported menus -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.LogitEntropy

variable {S : Type*} [DecidableEq S] (v : Valuation S)

theorem continuous_choice (w : Finset S) :
    Continuous (fun β : Sensitivity => logit β v w) := by
  apply continuous_pi
  intro s
  by_cases hs : s ∈ w
  · simp only [logit_of_mem _ _ hs, logitDenom]
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun β => (denom_pos β v ⟨s, hs⟩).ne'
  · simp only [logit_of_notMem _ _ hs]
    exact continuous_const

/-- From the right at zero, with the menu and valuations held fixed. -/
theorem uniform_limit (w : Finset S) :
    Tendsto (fun β : Sensitivity => logit β v w) (𝓝[>] 0)
      (𝓝 (fun s => if s ∈ w then 1 / (w.card : ℝ) else 0)) := by
  have e : logit 0 v w = (fun s => if s ∈ w then 1 / (w.card : ℝ) else 0) :=
    funext (logit_zero v w)
  rw [← e]
  exact ((continuous_choice v w).tendsto 0).mono_left nhdsWithin_le_nhds

variable [Fintype S] {H : MenuSupport S} {β : Sensitivity}

theorem feasible (q : ChoiceProfile H) (w : Menu H) : Row w.val (q.val w) :=
  q.property w

/-- Simultaneous maximization on each supported menu determines the
canonical logit profile, including the values at unavailable classes. -/
theorem choice_rule (hb : 0 < (β : ℝ)) (q : ChoiceProfile H) :
    (∀ w : Menu H, ∀ p : S → ℝ, Row w.val p →
        net β v w.val p ≤ net β v w.val (q.val w)) ↔ q = logitProfile H β v := by
  constructor
  · intro h
    apply Subtype.ext
    funext w
    exact (optimal_iff v (H.menu_ne _ w.property) hb (feasible q w)).mp (h w)
  · rintro rfl w
    exact (optimal_iff v (H.menu_ne _ w.property) hb
      (logit_row (H.menu_ne _ w.property) β v)).mpr rfl

end CQL.LogitEntropy
