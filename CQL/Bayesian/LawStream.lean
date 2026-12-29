module

public import CQL.Bayesian.FiniteLaws
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Sampling a finite recommendation law independently of the environment

The second component of the product may carry the entire menu and
potential reward sequences. The iid signal is drawn on the first component.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Law
open MeasureTheory ProbabilityTheory

variable {I : Type*} [Fintype I] (p : Law I)

abbrev Live := {i : I // 0 < p.mass i}

theorem reduce (f : I → ℝ) :
    ∑ i : p.Live, p.mass i.val * f i.val = ∑ i, p.mass i * f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < p.mass i) (fun i => p.mass i * f i)]
  symm
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  rw [le_antisymm (le_of_not_gt i.property) (p.nonneg i.val), zero_mul]

def liveLaw : Law p.Live where
  mass i := p.mass i.val
  nonneg i := p.nonneg i.val
  total := by simpa [p.total] using p.reduce (fun _ => 1)

def liveWeights : PositiveSimplex p.Live :=
  ⟨p.liveLaw.mass, fun i => i.property, p.liveLaw.total⟩

instance : Nonempty p.Live := by
  obtain ⟨i,hi⟩ := p.exists_pos
  exact ⟨⟨i,hi⟩⟩

variable [MeasurableSpace I]

def measure : Measure I := ∑ i, ENNReal.ofReal (p.mass i) • Measure.dirac i

instance : IsProbabilityMeasure p.measure where
  measure_univ := by
    simp only [measure, sum_apply, smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.total, ENNReal.ofReal_one]

theorem singleton [MeasurableSingletonClass I] (i : I) :
    p.measure {i} = ENNReal.ofReal (p.mass i) := by
  classical
  simp [measure, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite]

def stream : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => p.measure)

instance : IsProbabilityMeasure p.stream := by unfold stream; infer_instance

theorem iid : iIndepFun (fun (k : ℕ) (x : ℕ → I) => x k) p.stream :=
  iIndepFun_infinitePi (X := fun _ x => x) (P := fun _ : ℕ => p.measure) (fun _ => measurable_id)

theorem stream_map (k : ℕ) :
    p.stream.map (fun x => x k) = p.measure :=
  Measure.infinitePi_map_eval (fun _ : ℕ => p.measure) k

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem independent :
    IndepFun Prod.fst Prod.snd (p.stream.prod P) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

theorem marginals :
    (p.stream.prod P).map Prod.fst = p.stream ∧
    (p.stream.prod P).map Prod.snd = P := by
  rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  exact ⟨rfl,rfl⟩

end CQL.Bayesian.Law
