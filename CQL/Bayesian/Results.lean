module

public import CQL.Bayesian.Experiment

/-!
# Population means for the prescribed plan
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} {H : MenuSupport S} {α : Law (Selector H)}

def hit (s : S) (d : Draw α Y) : ℝ := if prescribed d = s then 1 else 0

def observedMenu (ω : Menu H) (d : Draw α Y) : ℝ := if d.1 = ω then 1 else 0

namespace Model
variable (D : Model T Y) {σ : ChoiceProfile T.support}
    {α : Law (Selector T.support)}

def receipt (s : S) (d : Draw α Y) : ℝ :=
  if prescribed d = s then D.reward (d.2.2 s) else 0

theorem experiment_hit (h : Marginals α σ) (s : S) :
    ∑ d, (D.experiment α).mass d * hit s d = selectionMass T σ s := by
  simpa only [hit, mul_one,Law.total,selectionMass_eq_sum_univ] using
    D.experiment_arm h s (fun _ _ => 1)

theorem experiment_receipt (h : Marginals α σ) (s : S) :
    ∑ d, (D.experiment α).mass d * D.receipt s d =
      D.value σ s * selectionMass T σ s := by
  unfold receipt
  rw [D.experiment_arm h s (fun _ => D.reward)]
  unfold value beliefsValue
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, mul_comm ((D.pool σ s).mass _) (selectionMass T σ s),
    D.pool_mass, joint,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Y))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem experiment_observedMenu (α : Law (Selector T.support)) (ω : Menu T.support) :
    ∑ d, (D.experiment α).mass d * observedMenu ω d = T.parameters.mass ω := by
  simpa [observedMenu,← Finset.sum_mul,Law.total] using
    D.experiment_fixed α (fun m _ => if m = ω then 1 else 0)

theorem experiment_pair (h : Marginals α σ) (ω : Menu T.support) (s : S) :
    ∑ d, (D.experiment α).mass d * (observedMenu ω d * hit s d) =
      T.parameters.mass ω * σ.val ω s := by
  rw [show (∑ d, (D.experiment α).mass d * (observedMenu ω d * hit s d)) = _ from
    D.experiment_fixed α (fun m z =>
      (if m = ω then 1 else 0) * (if (z.val m).val = s then 1 else 0))]
  rw [Finset.sum_eq_single ω]
  · simpa using congrArg (fun t => T.parameters.mass ω * t) (signal_marginals h ω s)
  · intro m _ hn
    simp [hn]
  · simp

end Model
end CQL.Bayesian
