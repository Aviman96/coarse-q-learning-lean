module

public import CQL.MenuRewards.Design
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Measurable implementation on an arbitrary space of alternatives

December 24, §5.2, lines 1825–1832 and Lemma A.1. A state can record
physical availability or a consideration set. Only its class image must
be a measurable finite menu. There is no measurable selection, counting
measure or uniform distribution requirement on the representatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.InfiniteMenus

/-- The state and alternative spaces are arbitrary and may differ.
The kernel rows at unavailable classes are immaterial. -/
structure Data (Z A S : Type*) [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S] where
  state : Measure Z
  probability : IsProbabilityMeasure state
  label : A → S
  considered : Z → Set A
  menu : Z → PhysicalMenu S
  measurable : Measurable menu
  image : ∀ z, label '' considered z = (menu z).val
  implement : S → Kernel Z A
  markov : ∀ s, IsMarkovKernel (implement s)
  supported : ∀ z s, s ∈ (menu z).val →
    ∀ᵐ a ∂implement s z, a ∈ considered z ∧ label a = s
  reward : Kernel A ℝ
  fresh : IsMarkovKernel reward

attribute [instance] Data.probability Data.markov Data.fresh

namespace Data

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  (D : Data Z A S)

def cell (p : PhysicalMenu S) : Set Z := D.menu ⁻¹' {p}

def mass (p : PhysicalMenu S) : ℝ := D.state.real (D.cell p)

theorem measurable_cell [Fintype S] (p : PhysicalMenu S) : MeasurableSet (D.cell p) :=
  D.measurable (measurableSet_singleton p)

theorem mass_nonneg (p : PhysicalMenu S) : 0 ≤ D.mass p := ENNReal.toReal_nonneg

theorem mass_eq (p : PhysicalMenu S) : ENNReal.ofReal (D.mass p) = D.state (D.cell p) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem mass_zero (p : PhysicalMenu S) : D.mass p = 0 ↔ D.state (D.cell p) = 0 :=
  measureReal_eq_zero_iff (measure_ne_top _ _)

theorem total [Fintype S] : ∑ p, D.mass p = 1 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun p _ => D.mass_nonneg p)
    zero_le_one).mp
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ => D.mass_nonneg p, ENNReal.ofReal_one]
  simp only [D.mass_eq,cell]
  rw [sum_measure_preimage_singleton _ (fun p _ => D.measurable_cell p)]
  simp

/-- The normalized restriction is used as a conditional law only on
positive cells. At a null cell the restriction itself is zero. -/
def posterior (p : PhysicalMenu S) : Measure Z :=
  (D.state (D.cell p))⁻¹ • D.state.restrict (D.cell p)

theorem posterior_probability {p : PhysicalMenu S} (hp : 0 < D.mass p) :
    IsProbabilityMeasure (D.posterior p) := by
  constructor
  rw [posterior,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (mt (D.mass_zero p).mpr hp.ne') (measure_ne_top _ _)

theorem restrict_eq (p : PhysicalMenu S) :
    D.state.restrict (D.cell p) = ENNReal.ofReal (D.mass p) • D.posterior p := by
  rcases (D.mass_nonneg p).eq_or_lt with h | hp
  · rw [Measure.restrict_eq_zero.mpr ((D.mass_zero p).mp h.symm),← h,
      ENNReal.ofReal_zero,zero_smul]
  rw [posterior,D.mass_eq,smul_smul,ENNReal.mul_inv_cancel
    (mt (D.mass_zero p).mpr hp.ne') (measure_ne_top _ _),one_smul]

def row (s : S) : Kernel Z ℝ := D.reward ∘ₖ D.implement s

instance (s : S) : IsMarkovKernel (D.row s) := by unfold row; infer_instance

/-- The mixture first implements the chosen class and then observes the
reward of that representative. -/
def mix (p : PhysicalMenu S) (s : S) : Measure ℝ := D.row s ∘ₘ D.posterior p

theorem mix_probability {p : PhysicalMenu S} (hp : 0 < D.mass p) (s : S) :
    IsProbabilityMeasure (D.mix p s) := by
  let := D.posterior_probability hp
  unfold mix
  infer_instance

theorem mix_apply (p : PhysicalMenu S) (s : S) {B : Set ℝ} (hB : MeasurableSet B) :
    D.mix p s B = (D.state (D.cell p))⁻¹ *
      ∫⁻ z in D.cell p, ∫⁻ a, D.reward a B ∂D.implement s z ∂D.state := by
  rw [mix,Measure.bind_apply hB (D.row s).aemeasurable,posterior,lintegral_smul_measure,
    smul_eq_mul]
  simp_rw [row,Kernel.comp_apply' _ _ _ hB]

theorem mass_mix (p : PhysicalMenu S) (s : S) :
    D.row s ∘ₘ D.state.restrict (D.cell p) = ENNReal.ofReal (D.mass p) • D.mix p s := by
  rw [D.restrict_eq,Measure.comp_smul]
  rfl

/-- Zero rewards complete unused rows of the finite auxiliary experiment. -/
def law (p : PhysicalMenu S) (s : S) : Measure ℝ :=
  if 0 < D.mass p ∧ s ∈ p.val then D.mix p s else Measure.dirac 0

def finite [Fintype S] : MenuRewards.Data S S where
  label := id
  mass := D.mass
  nonneg := D.mass_nonneg
  total := D.total
  law := D.law
  probability p s _ := by
    unfold law
    split
    · rename_i h
      exact D.mix_probability h.1 s
    · infer_instance

end Data
end CQL.InfiniteMenus
