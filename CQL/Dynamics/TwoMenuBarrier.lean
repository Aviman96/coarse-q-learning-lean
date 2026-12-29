module

public import CQL.Dynamics.TwoMenuEstimates
public import CQL.Dynamics.TwoMenuReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single separating level for the joint chain set

December C.6, end of the joint proof, lines 4053–4100. Add a large
multiple of the total shared valuation gap to the scalar history mean.
Its derivative is strictly negative at any sufficiently low level
whose value is not a scalar fixed point. One such level suffices.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoMenuHistory

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (F : TwoMenuHistory T β K) {p q : Valuation S × Valuation S} {i : S}

def energy (B : ℝ) (z : E) := F.mean z + B * F.total z

def energyRate (B : ℝ) (z : E) :=
  (1 + B * F.correction z) * F.meanRate z - B * F.loss z

theorem cont_energy (B : ℝ) : ContinuousOn (F.energy B) K :=
  F.cont_mean.add (continuousOn_const.mul F.cont_total)

theorem rate_energy (B : ℝ) : F.flow.HasRate (F.energy B) (F.energyRate B) := by
  intro z hz t
  convert (F.rate_mean z hz t).add ((F.rate_total z hz t).const_mul B) using 1
  · funext; rfl
  unfold energyRate
  ring

theorem energy_ge {B : ℝ} (hB : 0 < B) (hp : p ∈ K) : F.mean p ≤ F.energy B p :=
  le_add_of_nonneg_right (mul_nonneg hB.le (F.total_nonneg hp))

private theorem estimate {L k B x y m a : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (h : 2*L < B*k)
    (hx : 0 < x) (hy : k*x ≤ y) (hm : m ≤ L*x) (ha : 0 < a) (ha' : a < 2) :
    a*m-B*y < 0 := by
  apply sub_neg.mpr
  calc a*m ≤ a*(L*x) := mul_le_mul_of_nonneg_left hm ha.le
    _ ≤ 2*(L*x) := mul_le_mul_of_nonneg_right ha'.le (mul_nonneg hL hx.le)
    _ = (2*L)*x := (mul_assoc _ _ _).symm
    _ < (B*k)*x := mul_lt_mul_of_pos_right h hx
    _ ≤ B*y := (mul_assoc B k x).trans_le (mul_le_mul_of_nonneg_left hy hB.le)

/-- Control the derivative on contacts with a nonroot scalar level. -/
theorem exists_coefficient :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, |B * F.correction z| < 1 →
      F.scalar (F.energy B z) ≠ F.energy B z → F.energyRate B z < 0 := by
  obtain ⟨k,hk,hmin⟩ := F.loss_bound
  obtain ⟨L,hL,hmax⟩ := F.mean_bound
  let B := (2*L+1)/k
  have hb : 0 < B := div_pos (by linarith) hk
  have big : 2*L < B*k := by rw [show B*k = 2*L+1 from div_mul_cancel₀ _ hk.ne']; linarith
  refine ⟨B,hb,?_⟩
  intro z hz hc hn
  obtain ⟨hl,hu⟩ := abs_lt.mp hc
  rcases (F.total_nonneg hz).eq_or_lt with he | hp
  · have hs := F.scalar_eq_mix ((F.total_zero hz).mp he.symm)
    have hcor := F.correction_zero hz he.symm
    have hneg : F.meanRate z < 0 := by
      apply mul_neg_of_pos_of_neg (F.speed_pos hz)
      apply sub_neg.mpr
      simp only [energy, ← he, mul_zero, add_zero] at hn
      exact hs.symm.trans_lt (lt_of_le_of_ne (F.scalar_le_mean hz) hn)
    have hloss := hmin z hz
    rw [← he, mul_zero] at hloss
    rw [energyRate, hcor, mul_zero, add_zero, one_mul]
    exact sub_neg.mpr (hneg.trans_le (mul_nonneg hb.le hloss))
  · exact estimate hL hb big hp (hmin z hz) (hmax z hz) (by linarith) (by linarith)

/-- The compact minimum of the larger of the two margins is positive. -/
theorem low_energy {B : ℝ} (hb : 0 < B) (hmin : IsMinOn F.mean K p) :
    ∃ d : ℝ, F.mean p < d ∧ ∀ z ∈ K, F.energy B z < d → |B * F.correction z| < 1 := by
  let g (z : E) := max (F.energy B z - F.mean p) (1 - |B * F.correction z|)
  have hc : ContinuousOn g K := ((F.cont_energy B).sub continuousOn_const).sup
    (continuousOn_const.sub (continuousOn_const.mul F.cont_correction).abs)
  obtain ⟨z,hz,hg⟩ := F.flow.compact.exists_isMinOn F.flow.nonempty hc
  have hpos : 0 < g z := by
    rcases (F.total_nonneg hz).eq_or_lt with he | hp
    · refine lt_max_of_lt_right ?_
      rw [F.correction_zero hz he.symm, mul_zero, abs_zero, sub_zero]
      exact zero_lt_one
    · refine lt_max_of_lt_left (sub_pos.mpr ?_)
      exact lt_add_of_le_of_pos (hmin hz) (mul_pos hb hp)
  refine ⟨F.mean p + g z,lt_add_of_pos_right _ hpos,fun w hw hlt => ?_⟩
  have hlo : F.energy B w - F.mean p < g z := by linarith
  have hh : 0 < 1 - |B * F.correction w| := by
    rcases le_max_iff.mp (show g z ≤ g w from hg hw) with h | h
    · exact (hlo.not_ge h).elim
    · exact hpos.trans_le h
  exact sub_pos.mp hh

theorem mean_constant (hp : p ∈ K) (hmin : IsMinOn F.mean K p) (hq : q ∈ K) :
    F.mean q = F.mean p := by
  apply le_antisymm _ (hmin hq)
  by_contra! h
  obtain ⟨B,hb,hneg⟩ := F.exists_coefficient
  obtain ⟨d,hd,hsmall⟩ := F.low_energy hb hmin
  obtain ⟨c,hc,hpc,hc'⟩ := F.dense.exists_between (lt_min hd h)
  have he : F.total p = 0 := (F.total_zero hp).mpr fun _ hi => F.gap_zero_of_min hp hmin hi
  have he' : F.energy B p ≤ c := by simpa only [energy, he, mul_zero, add_zero] using hpc.le
  have hcq := (lt_min_iff.mp hc').2
  apply hcq.not_ge
  refine (F.energy_ge hb hq).trans ((F.rate_energy B).sublevel (F.cont_energy B) ?_ hp he' hq)
  intro z hz hz'
  apply hneg z hz (hsmall z hz (hz'.trans_lt (lt_min_iff.mp hc').1))
  rw [hz']
  exact hc

include F in
theorem constant_assessments :
    ∀ i, ∃ d : ℝ, ∀ z ∈ K, assessment T β z.1 i = d := by
  obtain ⟨p,hp,hmin⟩ := F.flow.compact.exists_isMinOn F.flow.nonempty F.cont_mean
  intro i
  by_cases hi : i ∈ F.form.I
  · refine ⟨F.form.a i + F.form.b i * F.mean p, fun z hz => ?_⟩
    have h := F.mean_constant hp hmin hz
    have hzmin : IsMinOn F.mean K z := fun _ hw => h.trans_le (hmin hw)
    rw [F.target hi hz, F.mix_eq_of_min hz hzmin, h]
  · obtain ⟨d,hd⟩ := F.form.outside i hi
    exact ⟨d,fun _ hz => hd _ (mem_image_of_mem _ hz)⟩

end CQL.TwoMenuHistory

namespace CQL.IsJointChainSet
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}

/-- C.6 on every compact invariant internally chain transitive set of
admissible joint states. No restriction on the shared menu size. -/
theorem eq_singleton_of_twoMenus (hK : IsJointChainSet T β K) (h : T.support.menus.card ≤ 2) :
    ∃ v, IsSVE T β v ∧ K = {(v, propensity T β v)} := by
  have fixes (i : S) (d : ℝ) (hd : ∀ v, assessment T β v i = d) :
      ∀ v ∈ Prod.fst '' K, v i = d := by
    rintro _ ⟨z,hz,rfl⟩
    exact hK.valuation_eq_of_constant_assessment (fun _ _ => hd _) hz
  have hc : ∀ i, ∃ d : ℝ, ∀ z ∈ K, assessment T β z.1 i = d := by
    rcases twoMenuForm_or_constant T β (Prod.fst '' K) h fixes with hconst | hD
    · intro i
      obtain ⟨d,hd⟩ := hconst i
      exact ⟨d,fun _ hz => hd _ (mem_image_of_mem _ hz)⟩
    · obtain ⟨D⟩ := hD
      exact (TwoMenuHistory.mk hK D).constant_assessments
  apply hK.eq_singleton_of_constant_valuation
  intro y hy z hz
  funext i
  obtain ⟨d,hd⟩ := hc i
  exact (hK.valuation_eq_of_constant_assessment hd hy).trans
    (hK.valuation_eq_of_constant_assessment hd hz).symm

end CQL.IsJointChainSet
