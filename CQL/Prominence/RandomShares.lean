module

public import CQL.Prominence.RandomLimits
public import CQL.Prominence.CapExampleWelfare

/-! December G.6 and G.8. Aggregate actual conditional fine sales and
the two residual choices, then average the two consumer types. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

namespace Uncapped

def fineBrand (M : Market J) (p : Rule J) := mean (fineSales M p none)
def fineCompetitor (M : Market J) (p : Rule J) :=
  mean fun i => (1 - (p i : ℝ)) * (1 - (fineRates M i none).2)
def fineOutside (M : Market J) (p : Rule J) :=
  mean fun i => (p i : ℝ) * (1 - (fineRates M i none).1)

def brand (M : Market J) (s : Fraction) (p : Rule J) :=
  (s:ℝ)*mean (limitSales M p) + (1-(s:ℝ))*fineBrand M p
def competitor (M : Market J) (s : Fraction) (p : Rule J) :=
  (s:ℝ)*limitCompetitor M p + (1-(s:ℝ))*fineCompetitor M p
def outside (M : Market J) (s : Fraction) (p : Rule J) :=
  (s:ℝ)*limitOutside M p + (1-(s:ℝ))*fineOutside M p

def coarseTarget (M : Market J) (t : ℝ) :=
  M.competitor - (M.competitor-M.outside)/J * ((J:ℝ)-1+t)

theorem coarseTarget_eq (M : Market J) (t : ℝ) (d : Fin J → ℝ)
    (hm : mean d = ((J:ℝ)-1+t)/J) :
    M.competitor - (M.competitor-M.outside)*mean d = coarseTarget M t := by
  rw [coarseTarget,hm]
  ring

theorem competitorTarget_eq (M : Market J) (t : ℝ) (d : Fin J → ℝ)
    (hm : mean d = ((J:ℝ)-1+t)/J) : 1 - mean d = (1-t)/J := by
  rw [hm]
  field_simp [M.card_pos.ne']
  ring

/-- Literal G.6 formula in terms of the number of states and the cutoff. -/
theorem coarse_formulas {M : Market J} {p : ℕ → Rule J} {d : Fin J → ℝ}
    (h : CoarseConvergence M p atTop d) (t : ℝ) (hm : mean d = ((J:ℝ)-1+t)/J) :
    Tendsto (capWelfare M ∘ p) atTop (𝓝 (coarseTarget M t)) ∧
    Tendsto (limitCompetitor M ∘ p) atTop (𝓝 ((1-t)/J)) ∧
    0 < (1-t)/J ∧ coarseTarget M t < capWelfare M 0 ∧
    Tendsto (fun n => (limitRates M (p n)).valuation) atTop (𝓝 M.outside) := by
  rw [← coarseTarget_eq M t d hm,← competitorTarget_eq M t d hm,capWelfare_zero]
  exact ⟨h.payoff,h.competitor,h.positive,h.decline,h.valuation⟩

structure MixedOutcomes (M : Market J) (s : Fraction) (p : ℕ → Rule J)
    (d : Fin J → ℝ) (t wf loss : ℝ) : Prop where
  coarse : CoarseConvergence M p atTop d
  brand_limit : Tendsto (brand M s ∘ p) atTop (𝓝 (((J:ℝ)-1+(s:ℝ)*t)/J))
  competitor_limit : Tendsto (competitor M s ∘ p) atTop (𝓝 ((1-t)/J))
  outside_limit : Tendsto (outside M s ∘ p) atTop (𝓝 ((1-(s:ℝ))*t/J))
  fine_welfare : Tendsto (fineLimitWelfare M ∘ p) atTop (𝓝 wf)
  welfare : Tendsto (fun n => populationLimitWelfare M (p n) s) atTop
    (𝓝 ((s:ℝ)*coarseTarget M t + (1-(s:ℝ))*wf))
  fine_decline : wf < fineLimitWelfare M 0
  gap : populationLimitWelfare M 0 s - ((s:ℝ)*coarseTarget M t + (1-(s:ℝ))*wf) = loss
  strict : 0 < loss

theorem aggregate {M : Market J} (s : Fraction) {p : ℕ → Rule J} {d : Fin J → ℝ}
    (h : CoarseConvergence M p atTop d) (z : Rule J) (hz : ruleVector z = d)
    (t wf loss : ℝ) (hm : mean d = ((J:ℝ)-1+t)/J)
    (hb : fineBrand M z = ((J:ℝ)-1)/J) (hc : fineCompetitor M z = (1-t)/J)
    (ho : fineOutside M z = t/J) (hw : fineLimitWelfare M z = wf)
    (decline : wf < fineLimitWelfare M 0)
    (gap : populationLimitWelfare M 0 s - ((s:ℝ)*coarseTarget M t + (1-(s:ℝ))*wf) = loss) :
    MixedOutcomes M s p d t wf loss := by
  have hp : Tendsto p atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_subtype_rng.mpr
    have lim := h.policy
    rw [← hz] at lim
    exact tendsto_pi_nhds.mp lim i
  have cb : Continuous (fineBrand M) := by unfold fineBrand mean fineSales sales; fun_prop
  have cc : Continuous (fineCompetitor M) := by unfold fineCompetitor mean; fun_prop
  have co : Continuous (fineOutside M) := by unfold fineOutside mean; fun_prop
  have cw : Continuous (fineLimitWelfare M) := by
    unfold fineLimitWelfare welfare mean fineSales sales
    fun_prop
  have lb := (cb.tendsto z).comp hp
  have lc := (cc.tendsto z).comp hp
  have lo := (co.tendsto z).comp hp
  have lw := (cw.tendsto z).comp hp
  rw [hb] at lb
  rw [hc] at lc
  rw [ho] at lo
  rw [hw] at lw
  have cb' := (continuous_stateMean.tendsto d).comp h.purchases
  rw [hm] at cb'
  obtain ⟨cp,cc',_,drop,_⟩ := coarse_formulas h t hm
  refine ⟨h,?_,?_,?_,lw,(cp.const_mul (s:ℝ)).add (lw.const_mul (1-(s:ℝ))),decline,gap,?_⟩
  · rw [show ((J:ℝ)-1+(s:ℝ)*t)/J =
        (s:ℝ)*(((J:ℝ)-1+t)/J) + (1-(s:ℝ))*(((J:ℝ)-1)/J) by ring]
    exact (cb'.const_mul (s:ℝ)).add (lb.const_mul (1-(s:ℝ)))
  · have eq : (s:ℝ)*((1-t)/J)+(1-(s:ℝ))*((1-t)/J) = (1-t)/J := by ring
    exact eq ▸ (cc'.const_mul (s:ℝ)).add (lc.const_mul (1-(s:ℝ)))
  · rw [show (1-(s:ℝ))*t/J = (s:ℝ)*0+(1-(s:ℝ))*(t/J) by ring]
    exact (h.outside.const_mul (s:ℝ)).add (lo.const_mul (1-(s:ℝ)))
  · rw [← gap]
    change 0 < (s:ℝ)*capWelfare M 0 + (1-(s:ℝ))*fineLimitWelfare M 0 - _
    rcases s.2.1.eq_or_lt with he|hs
    · rw [← he]
      simpa using sub_pos.mpr decline
    exact sub_pos.mpr (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left drop hs)
      (mul_le_mul_of_nonneg_left decline.le (sub_nonneg.mpr s.2.2)))

end Uncapped
end CQL.Prominence
