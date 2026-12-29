module

public import CQL.Avoidance.EulerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Maximal control in the same units as the separation estimate
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory

variable {Ω I E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℕ mΩ} [Fintype I] [Nonempty I] {κ : Prior I}
    [NormedAddCommGroup E] {u : Ω → ℕ → E}

def quiet (u : Ω → ℕ → E) (n : ℕ) (ρ : ℝ) :=
  {ω | ∀ k ≥ n, ‖u ω k - u ω n‖ ≤ ρ}

theorem quiet_known [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hu : ∀ k, Measurable (fun ω => u ω k)) (n : ℕ) (ρ : ℝ) :
    MeasurableSet (quiet u n ρ) := by
  simp only [quiet,ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le ((hu k).sub (hu n)).norm measurable_const

def Maximal (P : Measure Ω) (F : Filtration ℕ mΩ) (κ : Prior I) (u : Ω → ℕ → E)
    (C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ U, MeasurableSet[F n] U → ∀ ε > 0,
    P.real (U ∩ {ω | ∃ k ≥ n, ε < ‖u ω k - u ω n‖}) ≤
      P.real U * (C / ε^2 * ∑' j, commonGain κ (n+j) ^ 2)

omit mΩ in
theorem quiet_compl (u : Ω → ℕ → E) (n : ℕ) (ρ : ℝ) :
    (quiet u n ρ)ᶜ = {ω | ∃ k ≥ n, ρ < ‖u ω k - u ω n‖} := by
  ext ω
  simp [quiet]

theorem Maximal.choose {C : ℝ} (h : Maximal P F κ u C) (hc : 0 < C) {η : ℝ} (hη : 0 < η) :
    ∃ M > 0, ∀ {n : ℕ} {U}, 0 < n → MeasurableSet[F n] U →
      P.real (U ∩ (quiet u n (M * scale n))ᶜ) ≤ η * P.real U := by
  let M := C/η + 1
  have hm : 0 < M := by unfold M; positivity
  have he : C / M^2 ≤ η := by
    have hg : C/η ≤ M^2 := by unfold M; nlinarith [div_pos hc hη]
    exact (div_le_iff₀ (sq_pos_of_pos hm)).mpr
      ((div_le_iff₀ hη).mp hg |>.trans_eq (mul_comm _ _))
  refine ⟨M,hm,?_⟩
  intro n U hn hU
  have ht := scale_pos hn
  rw [quiet_compl,mul_comm η]
  refine (h n U hU _ (mul_pos hm ht)).trans
    (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  refine (mul_le_mul_of_nonneg_left (mesh_sq_tail κ hn) (by positivity :
    0 ≤ C / (M*scale n)^2)).trans (le_trans (le_of_eq ?_) he)
  field_simp

end CQL.Avoidance
