module

public import CQL.MenuScores.Mixtures

/-! # The cell-specific draw and the update of its own coordinate -/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.MenuScores
open Probability
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem sum_cell {M : Type*} [AddCommMonoid M] (w : Menu T.support) (g : Incidence T.support → M) :
    (∑ i ∈ (cell w).val, g i) = ∑ s ∈ w.val.attach, g ⟨w,s⟩ := by
  change (∑ i ∈ w.val.attach.image (fun s => (⟨w,s⟩ : Incidence T.support)), g i) = _
  exact Finset.sum_image (fun _ _ _ _ he => Sigma.mk.inj he |>.2 |> eq_of_heq)

/-- Actual pre-choice scores restricted to the observed menu. -/
def row (v : Valuation (Incidence T.support)) (w : Menu T.support) : Valuation S :=
  fun s => if hs : s ∈ w.val then v ⟨w,s,hs⟩ else 0

theorem row_mem (v : Valuation (Incidence T.support)) (w : Menu T.support) (s : ↥w.val) :
    row T v w s.val = v ⟨w,s⟩ := dite_eq_left s.property

theorem choice_in_row (v : Valuation (Incidence T.support)) (w : Menu T.support)
    (s : ↥w.val) (β : Sensitivity) :
    logit β v (cell w).val ⟨w,s⟩ = logit β (row T v w) w.val s.val := by
  rw [logit_of_mem _ _ ((member w ⟨w,s⟩).mpr rfl),logit_of_mem _ _ s.property,row_mem]
  congr 1
  unfold logitDenom
  rw [sum_cell T]
  simp only [← row_mem T v w]
  exact Finset.sum_attach w.val (fun r => Real.exp (β * row T v w r))

theorem same_mean (w : Menu T.support) (s : ↥w.val) :
    T.parameters.payoff ⟨w,s⟩ = payoff0 T w.val s.val :=
  (payoff0_of_mem T w.property s.property).symm

theorem denom_cell (w : Menu T.support) (β : Sensitivity) :
    logitDenom β T.parameters.payoff (cell w).val =
      logitDenom β (payoff0 T w.val) w.val := by
  unfold logitDenom
  rw [sum_cell T]
  simp only [same_mean]
  exact Finset.sum_attach w.val (fun r => Real.exp (β * payoff0 T w.val r))

theorem logit_cell (w : Menu T.support) (s : ↥w.val) (β : Sensitivity) :
    logit β T.parameters.payoff (cell w).val ⟨w,s⟩ =
      logit β (payoff0 T w.val) w.val s.val := by
  rw [logit_of_mem _ _ ((member w ⟨w,s⟩).mpr rfl),logit_of_mem _ _ s.property,
    same_mean,denom_cell]

def informed (β : Sensitivity) : ℝ :=
  ∑ w : Menu T.support, T.parameters.mass w *
    ∑ s ∈ w.val, logit β (payoff0 T w.val) w.val s * payoff0 T w.val s

theorem separate_value (β : Sensitivity) :
    assessed T cell T.parameters.payoff β = informed T β := by
  unfold informed assessed
  refine Finset.sum_congr rfl fun w _ => congrArg (T.parameters.mass w * ·) ?_
  rw [sum_cell T]
  simp only [logit_cell,same_mean]
  exact Finset.sum_attach w.val (fun r => logit β (payoff0 T w.val) w.val r * payoff0 T w.val r)

theorem support {p : PhysicalMenu (Incidence T.support)} (hp : 0 < (separate T).mass p) :
    ∃ w, cell w = p := by
  by_contra hn
  change 0 < weight T cell p at hp
  have he : ∀ w : Menu T.support, cell w ≠ p := not_exists.mp hn
  simp [weight,he] at hp

variable {T} [MeasurableSpace (Incidence T.support)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {R : RewardLaws (Incidence T.support)} {X : Draws Ω (Incidence T.support) (Incidence T.support)}
  {κ : Prior (Incidence T.support)} {v₀ : Valuation (Incidence T.support)} {β : Sensitivity}

theorem actually_sampled (h : ObjectiveSampling (separate T) R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ k, X.menu k x = cell (X.choice k x).1 ∧ X.arm k x = X.choice k x := by
  filter_upwards [h.supportedArm,ae_all_iff.mpr h.menuMass_pos_ae] with x hx hp k
  obtain ⟨w,hw⟩ := support T (hp k)
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hx k)
  change X.arm k x = X.choice k x at he
  rw [← hw] at hi
  rw [← hw,← he,(member w _).mp hi]
  exact ⟨rfl,rfl⟩

omit [MeasurableSpace (Incidence T.support)] [MeasurableSpace Ω] in
theorem unchanged (i : Incidence T.support) (k : ℕ) (x : Ω) (h : X.choice k x ≠ i) :
    pathValue X κ v₀ (k+1) x i = pathValue X κ v₀ k x i := by
  simp [pathValue,learningValuation_succ,visitIndicator,h]

end CQL.MenuScores
