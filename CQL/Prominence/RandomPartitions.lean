module

public import CQL.Prominence.RandomCalendar
public import CQL.Prominence.RandomPopulation

/-! December G.7. Active classes and uniqueness for the coarse and
finest partitions, and population means under an arbitrary coupling of
the two learning processes. The individual conclusions are available
separately, without coupling, in PhysicalLearning and RandomCalendar. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Prominence.Uncapped
open Physical Probability
variable {J : ℕ} (M : Market J) (p : Rule J) (K : WithinClassKernel (@classOf J))
  (L : WithinClassKernel (@id (Alternative J))) (β : Sensitivity) (s : Fraction)

theorem fine_active (a : Alternative J) :
    a ∈ (fineMarket M p L).activeLabels ↔ a ≠ .inr 0 ∨ frequency p < 1 := by
  rw [ObjectiveModel.mem_activeLabels_iff_pos_availability,fine_availability]
  rcases a with i | k
  · simp [M.card_pos]
  fin_cases k <;> simp [sub_pos]

private theorem joint_of_unique {U : Type*} [Fintype U] [DecidableEq U]
    (T : ReducedTree U) (v : Valuation U) (unique : ∀ z, IsSVE T β z ↔ z = v)
    (stable : GloballyAsymptoticallyStable (jointStateDomain U) (IsJointTrajectoryOn T β)
      (v,propensity T β v)) :
    let q := (v,propensity T β v)
    (∀ z, IsSVE T β z ↔ z = v) ∧ q ∈ jointStateDomain U ∧
    (∀ z ∈ jointStateDomain U, jointDrift T β z = 0 ↔ z = q) ∧
    GloballyAsymptoticallyStable (jointStateDomain U) (IsJointTrajectoryOn T β) q := by
  refine ⟨unique,⟨Set.mem_univ _,propensity_mem_positiveSimplex T β v⟩,?_,stable⟩
  rintro ⟨y,x⟩ hx
  rw [jointDrift_eq_zero_iff T β y ⟨x,hx.2⟩,unique]
  constructor
  · rintro ⟨rfl,rfl⟩
    rfl
  · intro h
    have hv : y = v := congrArg Prod.fst h
    exact ⟨hv,by rw [hv]; exact congrArg Prod.snd h⟩

theorem coarse_stability :
    let D := market M p K
    let v := valuation M p K β
    let q := (v,propensity D.reducedTree β v)
    (∀ z, IsSVE D.reducedTree β z ↔ z = v) ∧ q ∈ jointStateDomain D.ActiveClass ∧
    (∀ z ∈ jointStateDomain D.ActiveClass, jointDrift D.reducedTree β z = 0 ↔ z = q) ∧
    GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass) (IsJointTrajectoryOn D.reducedTree β) q :=
  joint_of_unique β (market M p K).reducedTree (valuation M p K β)
    (Physical.sve_iff M p K β) (Physical.global M p K β)

def populationFiniteWelfare : ℝ :=
  let v := equilibriumBranch M p β
  (s:ℝ) * welfare M (finiteSales M p β v) (competitorShare M p β v) (outsideShare M p β v) +
  (1-(s:ℝ)) * welfare M (fineSales M p (some β)) (fineFiniteCompetitor M p β) (fineFiniteOutside M p β)

theorem population_evaluation :
    Tendsto (fun b => populationProfit M (equilibriumBranch M) s (some b) p)
      atTop (𝓝 (mixedProfit M s p)) ∧
    Tendsto (fun b => populationFiniteWelfare M p b s) atTop (𝓝 (populationLimitWelfare M p s)) :=
  ⟨mixedProfit_limit M s p, ((equilibriumBranch_isBranch M p).welfare_tendsto.const_mul (s:ℝ)).add
    ((fine_evaluation_limits M p).2.2.2.2.const_mul (1-(s:ℝ)))⟩

theorem population_longrun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R S : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Fin 3)}
    {Y : Draws Ω (Alternative J) (Alternative J)}
    {κ : Prior (Fin 3)} {v₀ : Valuation (Fin 3)}
    {ρ : Prior (Alternative J)} {w₀ : Valuation (Alternative J)} {B D : ℝ}
    (hc : ObjectiveSampling (market M p K) R X P β κ v₀) (hB : RewardMoments (market M p K) R B)
    (hf : ObjectiveSampling (fineMarket M p L) S Y P β ρ w₀) (hD : RewardMoments (fineMarket M p L) S D) :
    ∀ᵐ x ∂P, ∀ t : Fraction,
      Tendsto (fun n : ℕ =>
        (t:ℝ)*((∑ k ∈ Finset.range n, cashFlow M (X.arm k x))/n) +
        (1-(t:ℝ))*((∑ k ∈ Finset.range n, cashFlow M (Y.arm k x))/n))
        atTop (𝓝 (populationProfit M (equilibriumBranch M) t (some β) p)) ∧
      Tendsto (fun n : ℕ =>
        (t:ℝ)*((∑ k ∈ Finset.range n, reward X k x)/n) +
        (1-(t:ℝ))*((∑ k ∈ Finset.range n, reward Y k x)/n))
        atTop (𝓝 (populationFiniteWelfare M p β t)) := by
  filter_upwards [Physical.longrun M p K β hc hB,fine_longrun M p L β hf hD] with x coarse fine
  intro t
  exact ⟨(coarse.2.2.2.1.const_mul (t:ℝ)).add (fine.2.2.2.1.const_mul (1-(t:ℝ))),
    (coarse.2.2.2.2.const_mul (t:ℝ)).add (fine.2.2.2.2.const_mul (1-(t:ℝ)))⟩

end CQL.Prominence.Uncapped
