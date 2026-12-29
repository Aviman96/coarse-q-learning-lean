module

public import CQL.PolicyLaws.Observations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# An observable separation of the two learning laws

One unit of prior mass and zero brand valuation make twice the new brand
valuation the first indicated brand reward. The reward and learning cylinders
below each single out a particular product. The event is observable
without knowing the latent state or the physical menu.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω ProductArm State} {p : Rule 3}

/-- Uncentered indicated brand reward, recovered from the valuation update.
The centered calendar innovation is defined in `Statistics`. -/
def innovation (X : Draws Ω ProductArm State) (x : Ω) : ℝ :=
  2 * pathValue X weights start 1 x 0

theorem update (h : Samples p X P) :
    ∀ᵐ x ∂P, innovation X x = brandPayoff (X.arm 0 x) := by
  filter_upwards [first_observation h] with x hx
  have hzero : start 0 = 0 := rfl
  change 2 * learningValuation weights start (fun j => X.choice j x)
    (fun j => reward X j x) (0+1) 0 = _
  rw [learningValuation_succ,learningValuation_zero,hzero,visitIndicator,gain,visitsBefore_zero]
  rw [hx.1,hx.2]
  rcases X.arm 0 x with i | i
  · simp [Physical.classOf, Physical.utility, weights,brandPayoff]
    ring
  · fin_cases i <;> norm_num [Physical.classOf,weights,brandPayoff]

theorem identifies (h : Samples p X P) :
    ∀ᵐ x ∂P, (reward X 0 x = 3 ↔ X.arm 0 x = .inl 0) ∧
      (pathValue X weights start 1 x 0 = 3/2 ↔ X.arm 0 x = .inl 0) := by
  filter_upwards [first_observation h,update h] with x hx he
  have he' : pathValue X weights start 1 x 0 = brandPayoff (X.arm 0 x) / 2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
    exact he
  rw [hx.2,he']
  rcases X.arm 0 x with i | i <;> fin_cases i <;>
    norm_num [Physical.utility,brandPayoff,market]

variable [IsProbabilityMeasure P]

theorem innovation_moment (h : Samples p X P) {n : ℕ} (hn : 0 < n) :
    (∫ x, innovation X x ^ n ∂P) = moment p n := by
  rw [← observation_moment h hn]
  exact integral_congr_ae ((update h).mono fun _ he => congrArg (· ^ n) he)

def noiseVariance (X : Draws Ω ProductArm State) (P : Measure Ω) : ℝ :=
  (∫ x, innovation X x ^ 2 ∂P) - (∫ x, innovation X x ∂P)^2

theorem innovation_statistics (h : Samples p X P) :
    (∫ x, innovation X x ∂P) = moment p 1 ∧ noiseVariance X P = variance p := by
  have e : (∫ x, innovation X x ∂P) = moment p 1 := by
    simpa only [pow_one] using innovation_moment h (n := 1) one_pos
  exact ⟨e, by rw [noiseVariance,innovation_moment h (by decide : 0 < 2),e,variance]⟩

end CQL.Prominence.PolicyLaw
