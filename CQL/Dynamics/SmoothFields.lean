module

public import CQL.Core.Dynamics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness on the ambient state domains

The finite-sensitivity fields of Appendix A, Lemma A.2 and equations (A.1)–(A.4)
(PDF pp. 48–49). The joint and sufficient-statistic coordinates are smooth wherever
each frequency is strictly positive, without a total-mass condition.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem contDiff_logit (β : Sensitivity) (m : Finset S) (s : S) :
    ContDiff ℝ ∞ (fun v : Valuation S => logit β v m s) := by
  by_cases hs : s ∈ m
  · simp only [logit_of_mem _ _ hs, logitDenom]
    apply ContDiff.div
    · fun_prop
    · fun_prop
    · exact fun v => (denom_pos β v ⟨s, hs⟩).ne'
  · simp only [logit_of_notMem _ _ hs]
    exact contDiff_const

variable (T : ReducedTree S) (β : Sensitivity)

theorem contDiff_propensity : ContDiff ℝ ∞ (propensity T β) := by
  apply contDiff_pi.mpr
  intro s
  exact ContDiff.sum fun m _ => contDiff_const.mul (contDiff_logit β m.val s)

theorem contDiff_rewardMass : ContDiff ℝ ∞ (rewardMass T β) := by
  apply contDiff_pi.mpr
  intro s
  exact ContDiff.sum fun m _ => (contDiff_const.mul (contDiff_logit β m.val s)).mul contDiff_const

theorem contDiff_assessment : ContDiff ℝ ∞ (assessment T β) := by
  apply contDiff_pi.mpr
  intro s
  exact (contDiff_pi.mp (contDiff_rewardMass T β) s).div (contDiff_pi.mp (contDiff_propensity T β) s)
    (fun v => (propensity_pos T β v s).ne')

theorem contDiff_normalizedDrift : ContDiff ℝ ∞ (normalizedDrift T β) :=
  (contDiff_assessment T β).sub contDiff_id

theorem contDiffOn_jointDrift :
    ContDiffOn ℝ ∞ (jointDrift T β) (univ ×ˢ positiveFrequencyDomain S) := by
  have hp : ContDiff ℝ ∞ (fun z : Valuation S × Valuation S => propensity T β z.1) :=
    (contDiff_propensity T β).comp contDiff_fst
  have hn : ContDiff ℝ ∞ (fun z : Valuation S × Valuation S => normalizedDrift T β z.1) :=
    (contDiff_normalizedDrift T β).comp contDiff_fst
  apply ContDiffOn.prodMk _ (hp.sub contDiff_snd).contDiffOn
  apply contDiffOn_pi.mpr
  intro s
  apply ContDiffOn.mul _ (contDiff_pi.mp hn s).contDiffOn
  apply (contDiff_pi.mp hp s).contDiffOn.div
  · fun_prop
  · exact fun _ hz => (mem_positiveFrequencyDomain.mp hz.2 s).ne'

theorem contDiffOn_sufficientDrift :
    ContDiffOn ℝ ∞ (sufficientDrift T β) (positiveFrequencyDomain S ×ˢ univ) := by
  have hdiv : ContDiffOn ℝ ∞ (fun z : Valuation S × Valuation S => z.2 / z.1)
      (positiveFrequencyDomain S ×ˢ univ) := by
    apply contDiffOn_pi.mpr
    intro s
    exact ContDiffOn.div (by fun_prop) (by fun_prop)
      (fun _ hz => (mem_positiveFrequencyDomain.mp hz.1 s).ne')
  exact (((contDiff_propensity T β).comp_contDiffOn hdiv).sub contDiff_fst.contDiffOn).prodMk
    (((contDiff_rewardMass T β).comp_contDiffOn hdiv).sub contDiff_snd.contDiffOn)

end CQL
