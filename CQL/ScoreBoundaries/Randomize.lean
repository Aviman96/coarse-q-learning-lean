module

public import CQL.Examples.CycleAttainmentDraw
public import CQL.Probability.CalendarReward
public import CQL.Welfare.OnlineSetting
import Mathlib.Tactic.NormNum

/-!
# Realizing a finite feedback experiment with fresh uniforms

A finite history may enter the probability vector in any way. The conditional
law is valid at every intermediate information field that reveals the state
and contains no information about the new draw.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function unitInterval
namespace CQL.ScoreBoundaries
open OnlineWelfare Cycling.Robust.Attainment.Sampling

abbrev Streams := Space Unit
abbrev experiment : Measure Streams := law Unit

/-- Measurable using the current uniform and past information, with exact
conditional point probabilities after the current state becomes known. -/
structure Realizes {E Y : Type} [DecidableEq Y] (i : Index Unit) (p : E → Y → ℝ)
    (draw : E → I → Y) : Prop where
  later : ∀ {n : ℕ}, stage i < n → ∀ z : Streams → E,
    @Measurable _ _ (priorInfo Unit n) ⊤ z →
    @Measurable _ _ (priorInfo Unit n) ⊤ (fun x => draw (z x) (x i))
  given : ∀ {F : MeasurableSpace Streams}, F ≤ priorInfo Unit (stage i) →
    ∀ z : Streams → E, @Measurable _ _ F ⊤ z → ∀ y : Y,
    experiment[atom (fun x => draw (z x) (x i)) y | F] =ᵐ[experiment] fun x => p (z x) y

theorem finite_draw {E Y : Type} [Finite E] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (i : Index Unit) (p : E → Y → ℝ) (hp : ∀ e y, 0 ≤ p e y) (ht : ∀ e, ∑ y, p e y = 1) :
    ∃ draw : E → I → Y, Realizes i p draw := by
  let : MeasurableSpace E := ⊤
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  let ν (e : E) : Measure Y := ∑ y, ENNReal.ofReal (p e y) • Measure.dirac y
  have hν (e : E) : IsProbabilityMeasure (ν e) := by
    constructor
    simp only [ν, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp e y), ht e, ENNReal.ofReal_one]
  have hpt (e : E) (y : Y) : ν e {y} = ENNReal.ofReal (p e y) := by
    simp [ν, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite]
  let K : Kernel E Y := ⟨ν,measurable_from_top⟩
  let : IsMarkovKernel K := ⟨hν⟩
  obtain ⟨f,hf,hl⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨f, ?_, ?_⟩
  · intro n hn z hz
    exact hf.comp (hz.prodMk (earlier hn))
  intro F hF z hz y
  have hle := hF.trans (priorInfo_le _)
  let _ : MeasurableSpace Streams := MeasurableSpace.pi
  let d (x : Streams) := f (z x) (x i)
  have hd : Measurable d := hf.comp ((hz.mono hle le_rfl).prodMk (measurable_pi_apply i))
  have hs : Probability.HasStepLaw experiment F d (fun x => ν (z x)) :=
    response (P := experiment) (F := F) (u := fun x : Streams => x i) (z := z)
      (f := f) (L := ν) hle (measurable_pi_apply _)
      (Measure.infinitePi_map_eval (fun _ : Index Unit => (volume : Measure I)) i)
      (indep_of_indep_of_le_left (fresh i) hF) hz hf hl
  let g : Y → ℝ := ({y} : Set Y).indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_from_top
  have hint : Integrable (g ∘ d) experiment := by
    apply Integrable.of_bound (hg.comp hd).aestronglyMeasurable 1
    exact .of_forall fun x => by
      simp only [Function.comp_apply, g, Set.indicator, Set.mem_singleton_iff]
      split <;> simp
  have he : atom d y = g ∘ d := by
    funext x
    simp only [atom, Function.comp_apply, g, Set.indicator, Set.mem_singleton_iff]
  change experiment[atom d y | F] =ᵐ[experiment] _
  rw [he]
  refine (hs.condExp_integral hle hd (fun x => hν (z x)) hg hint).trans ?_
  exact .of_forall fun x => by
    change (∫ a, g a ∂ν (z x)) = p (z x) y
    rw [show (∫ a, g a ∂ν (z x)) = (ν (z x)).real {y} from integral_indicator_one
      (measurableSet_singleton y), Measure.real, hpt, ENNReal.toReal_ofReal (hp _ _)]

end CQL.ScoreBoundaries
