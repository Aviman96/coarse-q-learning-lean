module

public import CQL.Core.ObjectiveReduction
public import CQL.Welfare.Sharpness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Four objective alternatives for the conflicting menus

Appendix F.7, lines 4096–4125 (PDF p. 101). Every feasible fixed implementation
on the four alternatives yields the same reduced tree in original-label coordinates.
-/

@[expose] public section

noncomputable section

namespace CQL

/-- The informed objective-alternative benchmark, Appendix F, lines 3777–3792. -/
def ObjectiveModel.fullWelfare {A S : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
    (D : ObjectiveModel A S) : ℝ :=
  ∑ ψ : PhysicalMenu A, D.mass ψ * ψ.val.sup' ψ.property D.mean

namespace ConflictingMenus

open Label MeasureTheory

inductive Alternative | a₀ | b₀ | cH | cL
  deriving DecidableEq

open CQL.ConflictingMenus.Alternative

instance : Fintype Alternative where
  elems := {a₀, b₀, cH, cL}
  complete x := by cases x <;> decide

def classOf : Alternative → Label
  | a₀ => A
  | b₀ => B
  | cH | cL => C

def physicalAC : PhysicalMenu Alternative := ⟨{a₀, cH}, ⟨a₀, by decide⟩⟩
def physicalBC : PhysicalMenu Alternative := ⟨{b₀, cL}, ⟨b₀, by decide⟩⟩

theorem physicalAC_ne_physicalBC : physicalAC ≠ physicalBC := by decide
theorem physicalAC_image : physicalAC.val.image classOf = ac := by decide
theorem physicalBC_image : physicalBC.val.image classOf = bc := by decide

/-- The physical representative is unique for each of the four possible incidences. -/
theorem representatives_eq :
    representatives classOf physicalAC A = {a₀} ∧ representatives classOf physicalAC C = {cH} ∧
    representatives classOf physicalBC B = {b₀} ∧ representatives classOf physicalBC C = {cL} := by
  decide

private theorem mean_singleton (K : WithinClassKernel classOf) (μ : Alternative → ℝ)
    (ψ : PhysicalMenu Alternative) (s : Label) (x : Alternative)
    (hx : representatives classOf ψ s = {x}) : physicalMean K μ ψ s = μ x := by
  have havail := (representatives_nonempty_iff classOf ψ s).1 (hx ▸ Finset.singleton_nonempty x)
  have hk := K.sum_one ψ s havail
  rw [hx, Finset.sum_singleton] at hk
  simp [physicalMean, hx, hk]

namespace Family

variable (P : Family)

def reward : Alternative → ℝ
  | a₀ => P.a
  | b₀ => P.b
  | cH => P.h
  | cL => P.l

/-- Each physical alternative has one deterministic law, independent of the menu. -/
def rewardLaw (x : Alternative) : Measure ℝ := Measure.dirac (P.reward x)

def physicalMass (ψ : PhysicalMenu Alternative) : ℝ :=
  (if ψ = physicalAC then P.p else 0) + (if ψ = physicalBC then 1 - P.p else 0)

theorem sum_physicalMass_mul (f : PhysicalMenu Alternative → ℝ) :
    ∑ ψ, P.physicalMass ψ * f ψ = P.p * f physicalAC + (1 - P.p) * f physicalBC := by
  simp [physicalMass, add_mul, ite_mul, Finset.sum_add_distrib]

/-- The original model with its specified menu law and any feasible fixed implementation. -/
def objective (K : WithinClassKernel classOf) : ObjectiveModel Alternative Label where
  classOf := classOf
  mass := P.physicalMass
  mass_nonneg ψ := by
    unfold physicalMass
    split_ifs <;> linarith [P.p_pos, P.p_lt_one]
  sum_mass := by simpa using P.sum_physicalMass_mul (fun _ => 1)
  mean := P.reward
  implementation := K

theorem objective_mean (K : WithinClassKernel classOf) (x : Alternative) :
    ∫ r, r ∂P.rewardLaw x = (P.objective K).mean x :=
  integral_dirac _ _

theorem physical_means (K : WithinClassKernel classOf) :
    physicalMean K P.reward physicalAC A = P.a ∧ physicalMean K P.reward physicalAC C = P.h ∧
    physicalMean K P.reward physicalBC B = P.b ∧ physicalMean K P.reward physicalBC C = P.l :=
  ⟨mean_singleton K P.reward _ _ _ representatives_eq.1,
    mean_singleton K P.reward _ _ _ representatives_eq.2.1,
    mean_singleton K P.reward _ _ _ representatives_eq.2.2.1,
    mean_singleton K P.reward _ _ _ representatives_eq.2.2.2⟩

/-- The expected reward on physical alternatives agrees with the reduced welfare for every
feasible class policy. Its extension to zero-mass physical menus is unrestricted. -/
theorem objective_welfare_eq (K : WithinClassKernel classOf) (q : ChoiceProfile support)
    (choice : PhysicalMenu Alternative → Label → ℝ)
    (hAC : choice physicalAC = q.val menuAC) (hBC : choice physicalBC = q.val menuBC) :
    (∑ ψ : PhysicalMenu Alternative, (P.objective K).mass ψ *
        ∑ s ∈ ψ.val.image classOf, choice ψ s * physicalMean K P.reward ψ s) = welfare P.tree q := by
  change (∑ ψ : PhysicalMenu Alternative, P.physicalMass ψ * _) = _
  rw [P.sum_physicalMass_mul, physicalAC_image, physicalBC_image, sum_ac, sum_bc, hAC, hBC, P.welfare_rows]
  obtain ⟨hA, hCH, hB, hCL⟩ := P.physical_means K
  rw [hA, hCH, hB, hCL]

theorem active (K : WithinClassKernel classOf) (s : Label) : s ∈ (P.objective K).activeLabels := by
  rw [ObjectiveModel.mem_activeLabels]
  have hAC : 0 < (P.objective K).mass physicalAC := by
    simpa [objective, physicalMass, physicalAC_ne_physicalBC] using P.p_pos
  have hBC : 0 < (P.objective K).mass physicalBC := by
    simpa [objective, physicalMass, physicalAC_ne_physicalBC.symm] using sub_pos.mpr P.p_lt_one
  cases s with
  | A => exact ⟨physicalAC, hAC, by change _ ∈ physicalAC.val.image classOf; decide⟩
  | B => exact ⟨physicalBC, hBC, by change _ ∈ physicalBC.val.image classOf; decide⟩
  | C => exact ⟨physicalAC, hAC, by change _ ∈ physicalAC.val.image classOf; decide⟩

/-- No label is removed by the reduction to positive availability. -/
def activeEquiv (K : WithinClassKernel classOf) : (P.objective K).ActiveClass ≃ Label where
  toFun := Subtype.val
  invFun s := ⟨s, P.active K s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_original_fiber (ν : Finset Label) (f : PhysicalMenu Alternative → ℝ) :
    (∑ ψ : PhysicalMenu Alternative with ψ.val.image classOf = ν, P.physicalMass ψ * f ψ) =
      (if ac = ν then P.p * f physicalAC else 0) + (if bc = ν then (1 - P.p) * f physicalBC else 0) := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ ψ, P.physicalMass ψ * (if ψ.val.image classOf = ν then f ψ else 0) := by
      apply Finset.sum_congr rfl
      intro ψ _
      split <;> simp_all
    _ = _ := by
      rw [P.sum_physicalMass_mul, physicalAC_image, physicalBC_image]
      split_ifs <;> simp

theorem tree_mass0 (ν : Finset Label) : mass0 P.tree ν =
    (if ac = ν then P.p else 0) + (if bc = ν then 1 - P.p else 0) := by
  by_cases ha : ac = ν
  · subst ν
    rw [mass0_of_mem P.tree (show ac ∈ support.menus from menuAC.property)]
    change P.tree.parameters.mass menuAC = _
    rw [P.mass_ac]
    simp [ac_ne_bc.symm]
  · by_cases hb : bc = ν
    · subst ν
      rw [mass0_of_mem P.tree (show bc ∈ support.menus from menuBC.property)]
      change P.tree.parameters.mass menuBC = _
      rw [P.mass_bc]
      simp [ac_ne_bc]
    · have hnot : ν ∉ support.menus := by simpa [support, eq_comm] using And.intro ha hb
      simp [mass0_of_notMem P.tree hnot, ha, hb]

/-- Agreement of the M02 reduced mass with (F.12) on every menu, including unsupported ones. -/
theorem reduced_mass_eq (K : WithinClassKernel classOf) (ω : Finset (P.objective K).ActiveClass) :
    mass0 (P.objective K).reducedTree ω = mass0 P.tree ((P.objective K).originalMenu ω) := by
  rw [ObjectiveModel.reduced_mass0_original, P.tree_mass0]
  change (∑ ψ : PhysicalMenu Alternative with ψ.val.image classOf = _, P.physicalMass ψ) = _
  simpa only [mul_one] using P.sum_original_fiber ((P.objective K).originalMenu ω) (fun _ => 1)

theorem reduced_support_iff (K : WithinClassKernel classOf) (ω : Finset (P.objective K).ActiveClass) :
    ω ∈ (P.objective K).reducedSupport.menus ↔
      (P.objective K).originalMenu ω = ac ∨ (P.objective K).originalMenu ω = bc := by
  change ω ∈ (P.objective K).reducedTree.support.menus ↔ _
  rw [← mass0_pos_iff (P.objective K).reducedTree ω, P.reduced_mass_eq, mass0_pos_iff]
  exact Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)

/-- Agreement of the M02 reduced payoff with (F.12) at every supported available incidence. -/
theorem reduced_payoff_eq (K : WithinClassKernel classOf) {ω : Finset (P.objective K).ActiveClass}
    {s : (P.objective K).ActiveClass} (hω : ω ∈ (P.objective K).reducedSupport.menus) (hs : s ∈ ω) :
    payoff0 (P.objective K).reducedTree ω s = payoff0 P.tree ((P.objective K).originalMenu ω) s.val := by
  let D := P.objective K
  let ν := D.originalMenu ω
  have hm : 0 < mass0 P.tree ν :=
    (P.reduced_mass_eq K ω) ▸ (mass0_pos_iff D.reducedTree ω).2 hω
  have hmenus : ν = ac ∨ ν = bc := by
    simpa [support] using (mass0_pos_iff P.tree ν).1 hm
  have hsmem : s.val ∈ ν := Finset.mem_map.mpr ⟨s, hs, rfl⟩
  rw [ObjectiveModel.reduced_incidence_mean _ hω hs, ← ObjectiveModel.reduced_mass0, P.reduced_mass_eq]
  change (∑ ψ : PhysicalMenu Alternative with ψ.val.image classOf = ν,
    P.physicalMass ψ * physicalMean K P.reward ψ s.val) / mass0 P.tree ν = payoff0 P.tree ν s.val
  rw [P.sum_original_fiber, P.tree_mass0]
  obtain ⟨hA, hCH, hB, hCL⟩ := P.physical_means K
  rcases hmenus with h | h
  · rw [h] at hsmem ⊢
    have hc : s.val = A ∨ s.val = C := by simpa [ac] using hsmem
    rcases hc with he | he <;> simp [he, ac_ne_bc.symm, hA, hCH, P.p_pos.ne']
  · rw [h] at hsmem ⊢
    have hc : s.val = B ∨ s.val = C := by simpa [bc] using hsmem
    rcases hc with he | he <;> simp [he, ac_ne_bc, hB, hCL, (sub_pos.mpr P.p_lt_one).ne']

/-- F.7 unrestricted full-information benchmark, computed on physical alternative maxima. -/
theorem fullWelfare_eq (K : WithinClassKernel classOf) : (P.objective K).fullWelfare = P.efficientValue := by
  change (∑ ψ : PhysicalMenu Alternative, P.physicalMass ψ * ψ.val.sup' ψ.property P.reward) = _
  rw [P.sum_physicalMass_mul]
  simp [physicalAC, physicalBC, Finset.sup'_insert, reward, efficientValue,
    max_eq_right P.a_lt_h.le, max_eq_left P.l_lt_b.le]

theorem full_eq_coarse (K : WithinClassKernel classOf) : (P.objective K).fullWelfare = coarseWelfare P.tree :=
  (P.fullWelfare_eq K).trans P.coarseWelfare_eq.symm

end Family

theorem illustration_full (K : WithinClassKernel classOf) : (illustration.objective K).fullWelfare = 7 / 10 :=
  (illustration.full_eq_coarse K).trans illustration_values.1

end ConflictingMenus
end CQL
