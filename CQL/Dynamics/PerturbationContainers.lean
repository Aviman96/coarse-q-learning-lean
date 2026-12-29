module

public import CQL.Dynamics.InvariantBoxes
public import CQL.Equilibrium.ContinuationBound
public import CQL.Equilibrium.ContinuationFields
public import CQL.Dynamics.NormalizedLimits

/-!
# Common compact containers under unrestricted changes of payoff

The menu distribution is fixed. On the common valuation box each
propensity therefore has the same positive minimum bound for every
perturbed payoff table. No restrictions on perturbed competitive means
or singleton premia enter.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Set Regularity.Continuation
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

def changePayoff (q : Incidence T.support → ℝ) : ReducedTree S :=
  ⟨T.support,{T.parameters with payoff := q}⟩

def container : Set (Valuation S) :=
  Icc (fun s => payoffMin T s - 1) (fun s => payoffMax T s + 1)

theorem compact_container : IsCompact (container T) := isCompact_Icc

theorem box_subset {q : Incidence T.support → ℝ} (hq : ‖q - T.parameters.payoff‖ ≤ 1) :
    payoffBox (changePayoff T q) ⊆ container T :=
  payoffBox_bound (payoffPoint T 0 T.parameters.payoff) (payoffPoint T 0 q) hq

theorem invariant_container : ∀ t ≥ 0, MapsTo (normalizedFlow T β t) (container T) (container T) := by
  intro t ht x hx
  have hp : payoffBox T ⊆ container T :=
    box_subset T (q := T.parameters.payoff) (by simp)
  have hc : IsNormalizedTrajectoryOn T β (fun a => normalizedFlow T β a x) (Icc 0 t) :=
    (normalizedFlow_trajectory T β x).mono Icc_subset_Ici_self
  have hv := hc.mapsTo_valuationTrappingBox (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [normalizedFlow_zero] at hv
  exact valuationTrappingBox_subset_Icc T hp hx hv

/-- All perturbed invariant chain sets lie in a fixed compact subset
of the positive relative domain. -/
theorem joint_container :
    ∃ D : Set (Valuation S × Valuation S), IsCompact D ∧ D ⊆ jointStateDomain S ∧
      ∀ q : Incidence T.support → ℝ, ‖q - T.parameters.payoff‖ < 1 →
      ∀ K, IsJointChainSet (changePayoff T q) β K → K ⊆ D := by
  choose f hf hprop using fun s => exists_pos_le_propensity_on_isCompact T β s (compact_container T)
  let A := Icc f (fun _ : S => (1:ℝ)) ∩ {x : Valuation S | ∑ s, x s = 1}
  have hc : IsCompact A := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  refine ⟨container T ×ˢ A, (compact_container T).prod hc, ?_, ?_⟩
  · intro z hz
    exact ⟨mem_univ _, fun s => (hf s).trans_le (hz.2.1.1 s),hz.2.2⟩
  intro q hq K hK z hz
  have hv : ∀ y ∈ K, y.1 ∈ container T :=
    fun _ hy => box_subset T hq.le (joint_box hK hy)
  have hx (s : S) : z.2 s ∈ Icc (f s) 1 :=
    frequency_bounds hK s (fun y hy => hprop s y.1 (hv y hy)) hz
  exact ⟨hv z hz,⟨fun s => (hx s).1,fun s => (hx s).2⟩,(hK.domain hz).2.2⟩

end CQL.Isolation
