module

public import CQL.Dynamics.CompleteJointTrajectory
public import CQL.Welfare.WithoutConvergence
public import CQL.Welfare.PeriodicLoss

/-!
# Periodic joint limit sets

24 December manuscript, Appendix F.2(iii), lines 6188–6195 and 6248–6259.
The two formulations below allow either a complete periodic solution or one
return of the positive-time joint flow. No measurable orbit selection,
minimal period or phase limit is required.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {γ : ℝ → Valuation S × Valuation S} {τ : ℝ}
  {L : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}

/-- Forward uniqueness at any real starting date of a complete solution. -/
theorem IsJointTrajectoryOn.forward_eq (h : IsJointTrajectoryOn T β γ univ)
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) : γ (s + t) = jointFlow T β s (γ t) := by
  have htrans : IsJointTrajectoryOn T β (fun r => γ (r+t)) (Ici 0) := by
    refine ⟨fun _ _ => h.1 (mem_univ _), fun r _ => ?_⟩
    have hd := (h.2 (r+t) (mem_univ _)).hasDerivAt univ_mem
    simpa only [one_smul, Function.comp_def] using
      (hd.scomp r ((hasDerivAt_id' r).add_const t)).hasDerivWithinAt (s := Ici 0)
  exact jointFlow_unique T β (h.1 (mem_univ t)) (by simp) htrans hs

/-- A single return and a single turn covering L yield a complete periodic
parametrization through the specified point. -/
theorem exists_complete_joint_period (hD : L ⊆ jointStateDomain S)
    (hInv : ∀ s ≥ 0, jointFlow T β s '' L = L) (hτ : 0 < τ)
    (hp : p ∈ L) (hret : jointFlow T β τ p = p)
    (hcover : L ⊆ (fun s => jointFlow T β s p) '' Icc 0 τ) :
    ∃ γ : ℝ → Valuation S × Valuation S, γ 0 = p ∧ IsJointTrajectoryOn T β γ univ ∧
      Function.Periodic γ τ ∧ range γ = L ∧ ∀ s ≥ 0, γ s = jointFlow T β s p := by
  obtain ⟨γ, h0, hγL, hγ⟩ := exists_complete_joint_trajectory hD hInv hp
  have hpos (s : ℝ) (hs : 0 ≤ s) : γ s = jointFlow T β s p := by
    simpa only [add_zero, h0] using hγ.forward_eq 0 hs
  refine ⟨γ, h0, hγ, ?_, Subset.antisymm (range_subset_iff.mpr hγL) ?_, hpos⟩
  · intro t
    rw [add_comm, hγ.forward_eq t hτ.le]
    obtain ⟨s, hs, he⟩ := hcover (hγL t)
    change jointFlow T β s p = γ t at he
    rw [← he, ← jointFlow_add T β (hD hp) hτ.le hs.1, add_comm,
      jointFlow_add T β (hD hp) hs.1 hτ.le, hret]
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hcover hx
    exact ⟨s, hpos s hs.1⟩

/-- The expected payoff averaged over one period in learning time. -/
def orbitMeanWelfare (T : ReducedTree S) (β : Sensitivity)
    (γ : ℝ → Valuation S × Valuation S) (τ : ℝ) : ℝ :=
  τ⁻¹ * ∫ s in (0 : ℝ)..τ, expectedWelfare T β (γ s)

/-- The two bounds of F.2(iii) with the same period and mean deficit. -/
def PeriodicLossBounds (τ oracle avg w : ℝ) : Prop :=
  τ / (Real.exp τ - 1) * (oracle - avg) ≤ oracle - w ∧
  oracle - w ≤ τ / (1 - Real.exp (-τ)) * (oracle - avg)

/-- The weighted deficit identity of lines 6251–6255 on the actual orbit. -/
theorem IsJointTrajectoryOn.periodic_deficit (hγ : IsJointTrajectoryOn T β γ univ)
    (hτ : 0 < τ) (hper : Function.Periodic γ τ) (t : ℝ) :
    coarseWelfare T - welfareStatistic (γ t) = 1 / (1 - Real.exp (-τ)) *
      ∫ s in (0 : ℝ)..τ, Real.exp (-s) * (coarseWelfare T - expectedWelfare T β (γ (t - s))) :=
  periodic_loss_eq (H := welfareStatistic ∘ γ) (W := expectedWelfare T β ∘ γ) hτ
    (fun s => congrArg welfareStatistic (hper s)) (continuousOn_univ.mp hγ.continuousOn_expectedWelfare)
    hγ.hasDerivAt_welfareStatistic t

variable {z : ℕ → Valuation S × Valuation S} {u : ℕ → ℝ}

/-- Every limiting value is covered. The orbit and period can be supplied
after the realized path, rather than chosen in advance. -/
theorem WelfareAccumulation.periodic_bounds (h : WelfareAccumulation T β z u)
    (hτ : 0 < τ) (hγ : IsJointTrajectoryOn T β γ univ)
    (hper : Function.Periodic γ τ) (hL : subsequentialLimits z = range γ)
    {w : ℝ} (hw : w ∈ subsequentialLimits u) :
    PeriodicLossBounds τ (coarseWelfare T) (orbitMeanWelfare T β γ τ) w := by
  rw [h.projection, hL] at hw
  obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hw
  exact periodic_loss_bounds (H := welfareStatistic ∘ γ) (W := expectedWelfare T β ∘ γ)
    hτ (fun s => congrArg welfareStatistic (hper s)) (fun s => congrArg (expectedWelfare T β) (hper s))
    (continuousOn_univ.mp hγ.continuousOn_expectedWelfare) hγ.hasDerivAt_welfareStatistic
    (fun s => expectedWelfare_le_coarse T β (γ s)) t

/-- The same result using a return of the forward flow alone. The mean is
integrated directly over the specified turn from p. -/
theorem WelfareAccumulation.periodic_bounds_of_return (h : WelfareAccumulation T β z u)
    (hτ : 0 < τ) (hp : p ∈ subsequentialLimits z) (hret : jointFlow T β τ p = p)
    (hcover : subsequentialLimits z ⊆ (fun s => jointFlow T β s p) '' Icc 0 τ)
    {w : ℝ} (hw : w ∈ subsequentialLimits u) :
    PeriodicLossBounds τ (coarseWelfare T)
      (orbitMeanWelfare T β (fun s => jointFlow T β s p) τ) w := by
  obtain ⟨γ, _, hγ, hper, hL, he⟩ :=
    exists_complete_joint_period h.subset_domain h.invariant hτ hp hret hcover
  have hmean : orbitMeanWelfare T β γ τ =
      orbitMeanWelfare T β (fun s => jointFlow T β s p) τ := by
    unfold orbitMeanWelfare
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hτ.le]
    exact fun s hs => congrArg _ (he s hs.1)
  rw [← hmean]
  exact h.periodic_bounds hτ hγ hper hL.symm hw

end CQL
