module

public import CQL.Core.Equilibrium
public import CQL.Welfare.Benchmark
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Strict selectors as limits of finite-sensitivity logits

The limit is along all nonnegative finite sensitivities. This supplies the
closure witness used in F.7 and the fixed-score sharpness witnesses of F.8.
-/

@[expose] public section

noncomputable section

namespace CQL

open Filter Set
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem logitProfile_mem_commonScoreClosure (H : MenuSupport S) (β : Sensitivity)
    (v : Valuation S) : logitProfile H β v ∈ commonScoreClosure H := by
  apply subset_closure
  refine ⟨fun s => (β : ℝ) * v s, Subtype.ext ?_⟩
  funext ω s
  simp [logitProfile, logit, logitDenom]

/-- At fixed scores with a unique maximizer in every menu, each row converges to that selector. -/
theorem IsStrictSelector.tendsto_logitProfile {v : Valuation S} {a : Selector H}
    (ha : IsStrictSelector H v a) :
    Tendsto (fun β : Sensitivity => logitProfile H β v) atTop (𝓝 (pureProfile a)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro ω
  apply tendsto_pi_nhds.mpr
  intro s
  let w := (a ω).val
  have hw : w ∈ ω.val := (a ω).property
  let z (r : S) := v r + -v w
  have hβ : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht (r : S) (hr : r ∈ ω.val) :
      Tendsto (fun β : Sensitivity => Real.exp ((β : ℝ) * z r)) atTop
        (𝓝 (if r = w then 1 else 0)) := by
    by_cases he : r = w
    · subst r
      simp [z]
    · rw [ite_eq_right he]
      have hneg : z r < 0 := sub_neg.mpr (ha ω r hr he)
      exact Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hneg hβ)
  have hd : Tendsto (fun β : Sensitivity => logitDenom β z ω.val) atTop (𝓝 1) := by
    simpa [logitDenom, hw] using tendsto_finsetSum ω.val ht
  change Tendsto (fun β : Sensitivity => logit β v ω.val s) atTop (𝓝 (if s = w then 1 else 0))
  by_cases hs : s ∈ ω.val
  · have hlim := (ht s hs).div hd one_ne_zero
    rw [div_one] at hlim
    apply hlim.congr
    intro β
    exact (logit_of_mem β z hs).symm.trans (logit_add_const β v (-v w) ω.val s)
  · have hne : s ≠ w := fun he => hs (he ▸ hw)
    simp [hs, hne]

theorem IsStrictSelector.pureProfile_mem_commonScoreClosure {v : Valuation S} {a : Selector H}
    (ha : IsStrictSelector H v a) : pureProfile a ∈ commonScoreClosure H := by
  apply isClosed_closure.mem_of_tendsto ha.tendsto_logitProfile
  exact Eventually.of_forall fun β => logitProfile_mem_commonScoreClosure H β v

end CQL
