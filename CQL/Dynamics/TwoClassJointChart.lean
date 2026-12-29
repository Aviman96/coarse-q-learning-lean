module

public import CQL.Dynamics.TwoClassConvergence
public import CQL.Math.ScalarInvariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Historical frequency and reward discrepancies near the unique two-class
equilibrium. The coordinate denominators are positive on the open simplex.
December 24, Corollary C.4, physical p. 75, lines 3849–3891. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoClasses

variable {S : Type*} [Fintype S] [DecidableEq S] (h : TwoClasses S)
variable (T : ReducedTree S) (β : Sensitivity)

def readHistory (z : Valuation S × Valuation S) : Valuation S × ℝ :=
  (binaryResidual T z,z.2 h.first)

def historyAt (u : Valuation S × ℝ) : Valuation S × Valuation S :=
  (h.valuationAt T u.1 u.2,h.frequenciesAt u.2)

def historyField (e : Valuation S) (r : ℝ) : ℝ := propensity T β (h.valuationAt T e r) h.first-r

omit [Fintype S] in
theorem frequenciesAt_pos {r : ℝ} (hr : r ∈ Ioo 0 1) (i : S) : 0 < h.frequenciesAt r i := by
  by_cases hi : i=h.first <;> simp [frequenciesAt,hi,hr.1,sub_pos.mpr hr.2]

theorem historyAt_mem {r : ℝ} (hr : r ∈ Ioo 0 1) (e : Valuation S) :
    h.historyAt T (e,r) ∈ jointStateDomain S := by
  refine ⟨trivial,h.frequenciesAt_pos hr,?_⟩
  change ∑ s, h.frequenciesAt r s = 1
  rw [h.univ_eq_pair]
  simp [frequenciesAt,h.distinct,h.distinct.symm]

theorem read_historyAt {r : ℝ} (hr : r ∈ Ioo 0 1) (e : Valuation S) :
    h.readHistory T (h.historyAt T (e,r)) = (e,r) := by
  apply Prod.ext
  · funext i
    change h.frequenciesAt r i*(binaryBase T i+(binaryOffset T i+e i)/h.frequenciesAt r i-binaryBase T i)
      -binaryOffset T i = e i
    field_simp [(h.frequenciesAt_pos hr i).ne']
    ring
  · simp [readHistory,historyAt,frequenciesAt]

theorem historyAt_read {z : Valuation S × Valuation S} (hz : z ∈ jointStateDomain S) :
    h.historyAt T (h.readHistory T z) = z :=
  Prod.ext (h.valuation_eq T hz.2).symm (h.frequencies_eq hz.2).symm

theorem continuous_readHistory : Continuous (h.readHistory T) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    change Continuous (fun z : Valuation S × Valuation S => z.2 i*(z.1 i-binaryBase T i)-binaryOffset T i)
    fun_prop
  · exact (continuous_apply h.first).comp continuous_snd

theorem continuousAt_historyAt {r : ℝ} (hr : r ∈ Ioo 0 1) (e : Valuation S) :
    ContinuousAt (h.historyAt T) (e,r) := by
  have freq (i : S) : Continuous (fun u : Valuation S × ℝ => h.frequenciesAt u.2 i) := by
    by_cases hi : i=h.first
    · simpa only [frequenciesAt,ite_eq_left hi] using (continuous_snd : Continuous (Prod.snd (α:=Valuation S) (β:=ℝ)))
    · simp only [frequenciesAt, ite_eq_right hi]
      exact continuous_const.sub continuous_snd
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro i
    change ContinuousAt (fun u : Valuation S × ℝ => binaryBase T i+(binaryOffset T i+u.1 i)/h.frequenciesAt u.2 i) (e,r)
    exact continuousAt_const.add ((continuousAt_const.add ((continuous_apply i).comp continuous_fst).continuousAt).div
      (freq i).continuousAt (h.frequenciesAt_pos hr i).ne')
  · exact continuousAt_pi.mpr fun i => (freq i).continuousAt

theorem continuousAt_historyField {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ContinuousAt (fun e => h.historyField T β e r) 0 := by
  have hc : ContinuousAt (fun e : Valuation S => h.valuationAt T e r) 0 :=
    (h.continuousAt_historyAt T hr 0).fst.comp
      (f := fun e : Valuation S => (e, r)) (continuousAt_id.prodMk continuousAt_const)
  exact ((((continuous_apply h.first).comp (contDiff_propensity T β).continuous).continuousAt.comp hc).sub continuousAt_const)

theorem read_equilibrium {p : Valuation S} (hp : IsSVE T β p) :
    h.readHistory T (p,propensity T β p) = (0,propensity T β p h.first) := by
  refine Prod.ext ?_ rfl
  funext i
  have he := (assessment_mul_propensity T β p i).trans (h.affine_rewardMass T β p i)
  rw [← congrFun hp i] at he
  change propensity T β p i*(p i-binaryBase T i)-binaryOffset T i = 0
  linarith only [he,show propensity T β p i*(p i-binaryBase T i) =
    p i*propensity T β p i - propensity T β p i*binaryBase T i by ring]

theorem history_sign {r : ℝ} (hr : r ∈ Ioo 0 1) {p : Valuation S} (unique : ∀ w, IsSVE T β w → w=p)
    (hne : r ≠ propensity T β p h.first) :
    (r < propensity T β p h.first → 0 < h.historyField T β 0 r) ∧
    (propensity T β p h.first < r → h.historyField T β 0 r < 0) := by
  have hn : h.historyField T β 0 r ≠ 0 := by
    intro he
    have e : propensity T β (h.valuationAt T 0 r) h.first = r := sub_eq_zero.mp he
    rw [unique _ (h.equilibrium_of_frequency_fixed T β hr e)] at e
    exact hne e.symm
  let q := h.historyAt T (0,r)
  have hq := h.historyAt_mem T hr 0
  obtain ⟨z,h0,hz,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  obtain ⟨w,hw,hl⟩ := h.joint_tendsto T β hz
  rw [unique w hw] at hl
  have hinit : h.readHistory T (z 0) = (0,r) := h0 ▸ h.read_historyAt T hr 0
  have hi := congrArg Prod.snd hinit
  have hres : binaryResidual T (z 0) = 0 := congrArg Prod.fst hinit
  have hzero (t : ℝ) (ht : 0≤t) : binaryResidual T (z t) = 0 := by
    funext i; rw [h.residual_formula T β hz i ht,hres,Pi.zero_apply,mul_zero]
  let u := fun t => (z t).2 h.first
  let du := fun t => propensity T β (z t).1 h.first-u t
  have hd (t : ℝ) (ht : 0≤t) : HasDerivWithinAt u (du t) (Ici 0) t :=
    (jointTrajectory_deriv_coords hz.2 ht h.first).2
  have contact (t : ℝ) (ht : 0≤t) (e : u t=r) : du t = h.historyField T β 0 r := by
    have ve := h.valuation_eq T (hz.1 ht).2
    rw [hzero t ht] at ve
    change (z t).1 = h.valuationAt T 0 (u t) at ve
    rw [e] at ve
    change propensity T β (z t).1 h.first-u t = _
    rw [ve,e]; rfl
  have lim : Tendsto u atTop (𝓝 (propensity T β p h.first)) :=
    ((continuous_apply h.first).comp continuous_snd).continuousAt.tendsto.comp hl
  exact ⟨fun lt => scalar_positive_of_attraction hd hi contact lim lt hn,
    fun lt => scalar_negative_of_attraction hd hi contact lim lt hn⟩

end CQL.TwoClasses
