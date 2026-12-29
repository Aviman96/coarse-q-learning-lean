module

public import CQL.Bayesian.LargeNumbers
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Choosing a common finite time before choosing the prior

The event is measurable and independent of the prior and the policy.
The permitted time depends on the desired confidence and accuracy.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem uniform_time {Q : Ω → Prop} (hq : ∀ᵐ ω ∂P, Q ω)
    {A : ℕ → Set Ω} (ha : ∀ n, MeasurableSet (A n))
    (ht : ∀ ω, Q ω → ∀ᶠ n in atTop, ω ∈ A n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ E, MeasurableSet E ∧ 1 - ε < P.real E ∧
      ∀ ω ∈ E, Q ω ∧ ∀ n ≥ N, ω ∈ A n := by
  let G := (toMeasurable P {ω | ¬ Q ω})ᶜ
  have hg : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hi : ∀ ω ∈ G, Q ω := fun ω h =>
    Classical.byContradiction fun hn => h (subset_toMeasurable P {w | ¬ Q w} hn)
  have hc : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    change P Gᶜ = 0
    rw [show Gᶜ = toMeasurable P {ω | ¬ Q ω} from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp hq
  let E (N : ℕ) := G ∩ ⋂ n ≥ N, A n
  have hE (N : ℕ) : MeasurableSet (E N) :=
    hg.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ha n)
  have he (ω : Ω) (N : ℕ) : ω ∈ E N ↔ ω ∈ G ∧ ∀ n ≥ N, ω ∈ A n := by simp [E]
  have hm : Monotone E := by
    intro N M hNM ω hw
    obtain ⟨hw,hl⟩ := (he ω N).mp hw
    exact (he ω M).mpr ⟨hw,fun n hn => hl n (hNM.trans hn)⟩
  have hf : P (⋃ n, E n) = 1 := by
    rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [hc] with ω hw
    obtain ⟨n,hn⟩ := eventually_atTop.1 (ht ω (hi ω hw))
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨n,(he ω n).mpr ⟨hw,hn⟩⟩⟩
  have hu := tendsto_measure_iUnion_atTop (μ := P) hm
  rw [hf] at hu
  have hv : Tendsto (fun n => P.real (E n)) atTop (𝓝 1) := by
    simpa [Measure.real_def,Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hu
  obtain ⟨N,hN⟩ := (hv.eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
  refine ⟨N,E N,hE N,hN,fun ω hw => ?_⟩
  obtain ⟨hw,hn⟩ := (he ω N).mp hw
  exact ⟨hi ω hw,hn⟩

namespace Model
variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

def Accurate (σ : ChoiceProfile T.support) (u : ℝ) (n : ℕ) (x : ℕ → Draw α Y) :=
  ∀ s, |totalAt (D.receipt s) x n - D.value σ s * totalAt (hit s) x n| ≤
    u * totalAt (hit s) x n

variable [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]

theorem assure (h : Marginals α σ) {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    ∃ N : ℕ, ∃ E, MeasurableSet E ∧ 1 - ε < (D.experiment α).stream.real E ∧
      ∀ x ∈ E, D.Typical σ x ∧ ∀ n ≥ N, D.Accurate σ u n x := by
  apply uniform_time (D.typical h) (A := fun n => {x | D.Accurate σ u n x}) _ _ hε
  · intro n
    simp only [Accurate,ofPred_forall]
    refine MeasurableSet.iInter fun s => ?_
    have ht (f : Draw α Y → ℝ) : Measurable (fun x => totalAt f x n) :=
      Finset.measurable_fun_sum _ (fun k _ =>
        (Measurable.of_discrete (f := f)).comp (measurable_pi_apply k))
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using measurableSet_le
      ((ht (D.receipt s)).sub ((ht (hit s)).const_mul (D.value σ s))).norm
      ((ht (hit s)).const_mul u)
  · intro x hx
    apply eventually_all.mpr
    intro s
    filter_upwards [((hx.counts s).positive (D.selected σ s)),
      (hx.ratio s).eventually (Metric.ball_mem_nhds _ hu)] with n hn hs
    rw [Real.dist_eq,div_sub' hn.ne',mul_comm (totalAt (hit s) x n),abs_div,abs_of_pos hn] at hs
    exact ((div_lt_iff₀ hn).mp hs).le

end Model
end CQL.Bayesian
