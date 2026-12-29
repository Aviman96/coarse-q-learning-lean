module

public import CQL.Bayesian.LawStream
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.HasLaw

/-!
# Real statistics on a finite iid stream
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def totalAt (f : I → ℝ) (x : ℕ → I) (n : ℕ) := ∑ k ∈ Finset.range n, f (x k)

def Tracks (x : ℕ → I) (f : I → ℝ) (b : ℝ) : Prop :=
  Tendsto (fun n => totalAt f x n / n) atTop (𝓝 b)

namespace Law
variable (p : Law I)

omit [MeasurableSingletonClass I] in
theorem sample_law (k : ℕ) :
    HasLaw (fun x : ℕ → I => x k) p.measure p.stream :=
  ⟨(measurable_pi_apply k).aemeasurable,p.stream_map k⟩

theorem tracks (f : I → ℝ) : ∀ᵐ x ∂p.stream, Tracks x f (∑ i, p.mass i * f i) := by
  let Z (k : ℕ) (x : ℕ → I) := x k
  have hf : Measurable f := Measurable.of_discrete
  have hi : Integrable (f ∘ Z 0) p.stream := Integrable.of_bound
    ((hf.comp (measurable_pi_apply 0)).aestronglyMeasurable)
    (∑ i, ‖f i‖) (.of_forall fun x => Finset.single_le_sum (fun i _ => norm_nonneg (f i))
      (Finset.mem_univ _))
  have law := strong_law_ae_real (fun k => f ∘ Z k) hi
    (fun _ _ hij => (p.iid.indepFun hij).comp hf hf)
    (fun k => ((p.sample_law k).identDistrib (p.sample_law 0)).comp hf)
  have he := (p.sample_law 0).integral_comp hf.aestronglyMeasurable
  have formula : (∫ i, f i ∂p.measure) = ∑ i, p.mass i * f i := by
    unfold measure
    rw [integral_finsetSum_measure (fun i _ =>
      (integrable_dirac (f:=f) (a:=i) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure,p.nonneg]
  change (∫ x, (f ∘ Z 0) x ∂p.stream) = _ at he
  rw [he,formula] at law
  exact law

theorem support : ∀ᵐ x ∂p.stream, ∀ k, 0 < p.mass (x k) := by
  rw [ae_all_iff]
  intro k
  apply ((p.sample_law k).ae_iff (p:=fun i => 0 < p.mass i) Measurable.of_discrete).mpr
  rw [ae_iff]
  unfold measure
  simp only [sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hp : 0 < p.mass i
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete,hp]
  · simp [(le_of_not_gt hp).antisymm (p.nonneg i)]

end Law
end CQL.Bayesian
