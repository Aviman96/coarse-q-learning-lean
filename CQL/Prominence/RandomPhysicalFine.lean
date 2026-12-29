module

public import CQL.Prominence.PhysicalLearning
public import CQL.Probability.ArmCalendar
public import CQL.Prominence.RandomShares
public import CQL.Prominence.FineLimits
public import CQL.Probability.ConstantTargetLearning

/-! December G.7. The identity partition on the actual physical menus.
Consumer types have identical state, availability and reward primitives.
Logits are evaluated at the finite-sensitivity limiting assessment. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Prominence.Uncapped
open Physical Probability
variable {J : ℕ} (M : Market J) (p : Rule J) (K : WithinClassKernel (@id (Alternative J)))
  (β : Sensitivity)

def fineMarket : ObjectiveModel (Alternative J) (Alternative J) where
  classOf := id
  mass := menuMass p
  mass_nonneg := menuMass_nonneg p
  sum_mass := by simpa [mean_const M] using sum_menuMass p (fun _ => 1)
  implementation := K
  mean := utility M

theorem fine_availability (a : Alternative J) :
    (∑ ψ : PhysicalMenu (Alternative J) with a ∈ ψ.val.image (fineMarket M p K).classOf,
      (fineMarket M p K).mass ψ) =
    Sum.elim (fun _ => 1/(J:ℝ)) (fun k => if k = 0 then 1-frequency p else 1) a := by
  rw [Finset.sum_filter]
  change (∑ ψ, if a ∈ ψ.val.image id then menuMass p ψ else 0) = _
  simp only [Finset.image_id]
  have eq := sum_menuMass p (fun ψ => if a ∈ ψ.val then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [eq]
  rcases a with i | k
  · have one (j : Fin J) :
        (if Sum.inl i ∈ (promoted j).val then (p j:ℝ) else 0) +
        (if Sum.inl i ∈ (competitive j).val then 1-(p j:ℝ) else 0) = if j=i then 1 else 0 := by
      by_cases h : j=i <;> simp [h,eq_comm (a:=i) (b:=j),promoted,competitive]
    simp_rw [one]
    simp [mean]
  fin_cases k
  · simpa [promoted,competitive] using mean_complement M p
  simpa [promoted,competitive] using mean_const M 1

theorem fine_stability :
    let D := fineMarket M p K
    let v := D.restrictValuation (utility M)
    let q := (v,propensity D.reducedTree β v)
    (∀ z, IsSVE D.reducedTree β z ↔ z = v) ∧ q ∈ jointStateDomain D.ActiveClass ∧
    (∀ z ∈ jointStateDomain D.ActiveClass, jointDrift D.reducedTree β z = 0 ↔ z = q) ∧
    GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass) (IsJointTrajectoryOn D.reducedTree β) q := by
  obtain ⟨assess,_,dom,uniq,_,stable⟩ :=
    (fineMarket M p K).homogeneous_stable (utility M) (fun _ => rfl) β
  exact ⟨fun z => by rw [IsSVE,assess]; rfl,dom,uniq,stable⟩

def fineFiniteCompetitor : ℝ := mean fun i =>
  (1-(p i:ℝ))*(expValue β M.competitor / fullDenom M β (M.product i))

def fineFiniteOutside : ℝ := mean fun i =>
  (p i:ℝ)*(1-promotedRate M β (M.product i)) +
    (1-(p i:ℝ))*(expValue β M.outside / fullDenom M β (M.product i))

private theorem sum_fine_row (f : Alternative J → ℝ) (ψ : PhysicalMenu (Alternative J)) :
    (∑ s, logit β (utility M) (ψ.val.image id) s * physicalMean K f ψ s) =
      ∑ s ∈ ψ.val, logit β (utility M) ψ.val s * f s := by
  rw [Finset.image_id,← Finset.sum_subset (Finset.subset_univ ψ.val)
    (f := fun s => logit β (utility M) ψ.val s * physicalMean K f ψ s)
    (fun s _ hs => by rw [logit_of_notMem _ _ hs,zero_mul])]
  apply Finset.sum_congr rfl
  intro s hs
  rw [physicalMean_of_class_mean K f (c := f s) (s := s) (ψ := ψ)
    (fun a ha => congrArg f ha) (by simpa using hs)]

/-- Any statistic of actual implemented arms, including the noisy reward
mean and platform cash flow. No unsupported menu is conditioned on. -/
theorem fine_arm_expectation (f : Alternative J → ℝ) :
    armExpectation (fineMarket M p K) β (utility M) f =
      (mean fun i => f (.inl i) * fineSales M p (some β) i) +
      f (.inr 0)*fineFiniteCompetitor M p β + f (.inr 1)*fineFiniteOutside M p β := by
  let row (ψ : PhysicalMenu (Alternative J)) :=
    ∑ s ∈ ψ.val, logit β (utility M) ψ.val s * f s
  have P (i : Fin J) : row (promoted i) =
      promotedRate M β (M.product i) * f (.inl i) +
        (1-promotedRate M β (M.product i)) * f (.inr 1) := by
    rw [← promoted_outside_eq]
    simp [row,promoted,logit,logitDenom,utility,promotedRate,expValue]
  have Q (i : Fin J) : row (competitive i) =
      competitiveRate M β (M.product i) * f (.inl i) +
      (expValue β M.competitor / fullDenom M β (M.product i)) * f (.inr 0) +
      (expValue β M.outside / fullDenom M β (M.product i)) * f (.inr 1) := by
    simp [row,competitive,logit,logitDenom,utility,competitiveRate,fullDenom,expValue,
      add_assoc,add_comm,add_left_comm]
  change (∑ ψ, menuMass p ψ * ∑ s, logit β (utility M) (ψ.val.image id) s * physicalMean K f ψ s) = _
  simp_rw [sum_fine_row]
  change (∑ ψ, menuMass p ψ * row ψ) = _
  rw [sum_menuMass,fineFiniteCompetitor,fineFiniteOutside,mul_comm (f (.inr 0)),mul_comm (f (.inr 1)),
    ← mean_mul_const,← mean_mul_const,← mean_add,← mean_add]
  apply congrArg mean
  funext i
  rw [P,Q]
  simp only [fineSales,fineRates,sales]
  ring

end CQL.Prominence.Uncapped
