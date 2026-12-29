module

public import CQL.Dynamics.JointHistoryFlow
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all CQL.Dynamics.JointChainSets

/-!
# Continuous linear filters on invariant joint sets

December C.6, lines 4020–4056. A bounded continuous forcing on the
compact set defines a continuous observable of the current pair via
the entire negative-time orbit. There are no separate initial values
for the filters in the chain argument.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL.IsJointChainSet
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (hK : IsJointChainSet T β K) {p q : Valuation S × Valuation S}
  {f g : Valuation S × Valuation S → ℝ}

/-- The exact derivative along every complete history in the compact set. -/
def HasRate (hK : IsJointChainSet T β K) (f g : E → ℝ) : Prop :=
  ∀ z ∈ K, ∀ t, HasDerivAt (fun s => f (hK.orbit z s)) (g (hK.orbit z t)) t

theorem HasRate.eq_zero {hK : IsJointChainSet T β K} (hd : hK.HasRate f g) (hp : p ∈ K) (hmin : IsMinOn f K p) :
    g p = 0 := by
  have he : IsLocalMin (fun s => f (hK.orbit p s)) 0 := by
    refine Eventually.of_forall fun s => ?_
    change f (hK.orbit p 0) ≤ f (hK.orbit p s)
    rw [(hK.orbit_spec hp).1]
    exact hmin ((hK.orbit_spec hp).2.1 s)
  simpa only [(hK.orbit_spec hp).1] using he.hasDerivAt_eq_zero (hd p hp 0)

theorem HasRate.sublevel {hK : IsJointChainSet T β K} (hd : hK.HasRate f g) (hf : ContinuousOn f K) {c : ℝ}
    (hs : ∀ z ∈ K, f z = c → g z < 0) (hp : p ∈ K) (hp' : f p ≤ c) (hq : q ∈ K) :
    f q ≤ c := by
  refine hK.chain_sublevel hf (fun z hz t ht => ?_) hs hp hp' hq
  rw [← hK.orbit_agrees hz ht]
  exact (hd z hz t).hasDerivWithinAt.congr
    (fun s hs => congrArg f (hK.orbit_agrees hz hs).symm)
    (congrArg f (hK.orbit_agrees hz ht).symm)

/-- Unit exponential smoothing of the full past. -/
def past (hK : IsJointChainSet T β K) (f : E → ℝ) (p : E) : ℝ :=
  ∫ u in Iic (0 : ℝ), Real.exp u * f (hK.orbit p u)

theorem continuousOn_past (hf : ContinuousOn f K) : ContinuousOn (hK.past f) K := by
  obtain ⟨B,hB⟩ := hK.compact.exists_bound_of_continuousOn hf
  have hI : Integrable Real.exp (volume.restrict (Iic 0)) := integrableOn_exp_Iic 0
  refine continuousOn_of_dominated (F := fun z t => Real.exp t * f (hK.orbit z t))
    (fun z hz => ?_) (fun z hz => ae_of_all _ fun t => ?_) (hI.mul_const B)
    (ae_of_all _ fun t => ?_)
  · exact (Real.continuous_exp.mul
      (hf.comp_continuous (hK.orbit_cont hz) (hK.orbit_spec hz).2.1)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hB _ ((hK.orbit_spec hz).2.1 t)) (Real.exp_pos _).le
  · exact continuousOn_const.mul ((hf.comp (hK.orbit_continuousOn t)
      fun z hz => (hK.orbit_spec hz).2.1 t))

theorem past_shift (hp : p ∈ K) (f : E → ℝ) (t : ℝ) :
    hK.past f (hK.orbit p t) =
      Real.exp (-t) * ∫ s in Iic t, Real.exp s * f (hK.orbit p s) := by
  let G (s : ℝ) := Real.exp s * f (hK.orbit p s)
  have he : (∫ s in Iic t, G s) = ∫ s in Iic (0 : ℝ), G (s+t) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self (μ := volume) ((Iic t).indicator G) t]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    simp only [indicator, mem_Iic, add_le_iff_nonpos_left]
  rw [show (∫ s in Iic t, Real.exp s * f (hK.orbit p s)) = ∫ s in Iic t, G s from rfl,
    he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Iic
  intro u _
  simp only [G, hK.orbit_shift hp, ← mul_assoc, ← Real.exp_add,
    show -t + (u+t) = u by ring]

theorem rate_past (hf : ContinuousOn f K) :
    hK.HasRate (hK.past f) (fun z => f z - hK.past f z) := by
  intro z hz t
  let G (s : ℝ) := Real.exp s * f (hK.orbit z s)
  have hc : Continuous G := Real.continuous_exp.mul
    (hf.comp_continuous (hK.orbit_cont hz) (hK.orbit_spec hz).2.1)
  have hi (s : ℝ) : IntegrableOn G (Iic s) := by
    obtain ⟨B,hB⟩ := hK.compact.exists_bound_of_continuousOn hf
    have hI : Integrable Real.exp (volume.restrict (Iic s)) := integrableOn_exp_Iic s
    refine (hI.mul_const B).mono' hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    unfold G
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hB _ ((hK.orbit_spec hz).2.1 u)) (Real.exp_pos _).le
  let I (s : ℝ) := ∫ u in Iic s, G u
  have hI : HasDerivAt I (G t) t := by
    have he : I = fun s => I 0 + ∫ u in (0 : ℝ)..s, G u := by
      funext s
      rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi s)]
      unfold I
      ring
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  simp only [hK.past_shift hz]
  have h := (hasDerivAt_id' t).neg.exp.mul hI
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  convert h using 1
  change f (hK.orbit z t) - Real.exp (-t) * I t =
    Real.exp (-t) * -1 * I t + Real.exp (-t) * (Real.exp t * f (hK.orbit z t))
  rw [← mul_assoc (Real.exp (-t)) (Real.exp t), he]
  ring

theorem past_pos (hf : ContinuousOn f K) (hpos : ∀ z ∈ K, 0 < f z)
    (hp : p ∈ K) : 0 < hK.past f p := by
  obtain ⟨z,hz,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty (hK.continuousOn_past hf)
  have he := (hK.rate_past hf).eq_zero hz hmin
  exact ((hpos z hz).trans_eq (sub_eq_zero.mp he)).trans_le (hmin hp)

end CQL.IsJointChainSet
