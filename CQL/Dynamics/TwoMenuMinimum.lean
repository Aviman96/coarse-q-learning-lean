module

public import CQL.Dynamics.TwoMenuComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Scalar minima on joint two-menu chain sets

December C.6, lines 4053–4099. A strictly positive residual would trap
the upper half at a contact and make the point a minimum with nonzero
rate. At an actual minimum any positive gap would strictly decrease
the shared mass, then the scalar, on a right interval.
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

theorem mix_eq_of_min (hp : p ∈ K) (hmin : IsMinOn F.mean K p) :
    F.mix p = F.mean p :=
  sub_eq_zero.mp ((mul_eq_zero.mp (F.rate_mean.eq_zero hp hmin)).resolve_left
    (F.speed_pos hp).ne')

/-- The nonpositive sign is needed at attained means only. -/
theorem scalar_le_mean (hp : p ∈ K) : F.scalar (F.mean p) ≤ F.mean p := by
  by_contra! h
  have hd : F.flow.HasRate (fun z => -F.mean z) (fun z => -F.meanRate z) :=
    fun z hz t => (F.rate_mean z hz t).neg
  have hc (z) (hz : z ∈ K) (he : -F.mean z = -F.mean p) : -F.meanRate z < 0 := by
    have e := neg_inj.mp he
    have hs := F.scalar_le_mix hz
    rw [e] at hs
    exact neg_neg_of_pos (mul_pos (F.speed_pos hz) (sub_pos.mpr (e.trans_lt (h.trans_le hs))))
  have hmin : IsMinOn F.mean K p :=
    fun _ hz => neg_le_neg_iff.mp (hd.sublevel F.cont_mean.neg hc hp le_rfl hz)
  exact h.not_ge ((F.scalar_le_mix hp).trans_eq (F.mix_eq_of_min hp hmin))

private theorem mass_right (hp : p ∈ K) (hmin : IsMinOn F.mean K p)
    (hi : i ∈ F.form.I) (hi' : 0 < F.gap i p) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), F.mass (F.flow.orbit p u).1 < F.mass p.1 := by
  let d (j : S) := Real.exp ((β:ℝ) * p.1 j) *
    ((β:ℝ) * (F.gain j p * (F.form.a j + F.form.b j * F.mix p - p.1 j)))
  have hd (j : S) (hj : j ∈ F.form.I) :
      HasDerivAt (fun s => Real.exp ((β:ℝ) * (F.flow.orbit p s).1 j)) (d j) 0 := by
    simpa only [d, (F.flow.orbit_spec hp).1] using
      ((F.rate_v hj p hp 0).const_mul (β:ℝ)).exp
  have he (j : S) : d j =
      -(Real.exp ((β:ℝ) * p.1 j) * ((β:ℝ) * (F.gain j p * F.gap j p))) := by
    unfold d gap
    rw [F.mix_eq_of_min hp hmin]
    ring
  have hn : (∑ j ∈ F.form.I, d j) < 0 := by
    rw [← Finset.sum_const_zero (s := F.form.I) (M := ℝ)]
    apply Finset.sum_lt_sum
    · intro j hj
      rw [he j]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (mul_nonneg F.form.pos.le
        (mul_nonneg (F.gain_pos j hp).le (F.gap_nonneg hj hp))))
    · refine ⟨i,hi,?_⟩
      rw [he i]
      exact neg_neg_of_pos (mul_pos (Real.exp_pos _) (mul_pos F.form.pos
        (mul_pos (F.gain_pos i hp) hi')))
  have hD : HasDerivAt (fun s => F.mass (F.flow.orbit p s).1)
      (∑ j ∈ F.form.I, d j) 0 := HasDerivAt.fun_sum hd
  filter_upwards [hD.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with u hu hu'
  simp only [zero_add, (F.flow.orbit_spec hp).1, smul_eq_mul] at hu
  by_contra! h
  exact hu.not_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt hu')) (sub_nonneg.mpr h))

theorem gap_zero_of_min (hp : p ∈ K) (hmin : IsMinOn F.mean K p) (hi : i ∈ F.form.I) :
    F.gap i p = 0 := by
  by_contra he
  have hright := F.mass_right hp hmin hi (lt_of_le_of_ne (F.gap_nonneg hi hp) (Ne.symm he))
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  let m := fun t => F.mean (F.flow.orbit p t)
  have hc : Continuous m :=
    continuous_iff_continuousAt.mpr fun t => (F.rate_mean p hp t).continuousAt
  obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope m hu hc.continuousOn
    (fun s _ => (F.rate_mean p hp s).differentiableAt.differentiableWithinAt)
  have he' : deriv m t = F.meanRate (F.flow.orbit p t) := (F.rate_mean p hp t).deriv
  have hq := (F.flow.orbit_spec hp).2.1 t
  have hm : F.mix (F.flow.orbit p t) < F.mix p :=
    F.form.Qmono (F.mass_pos _) (F.mass_pos _) (hu' ht)
  have hneg : F.meanRate (F.flow.orbit p t) < 0 :=
    mul_neg_of_pos_of_neg (F.speed_pos hq)
      (sub_neg.mpr ((hm.trans_eq (F.mix_eq_of_min hp hmin)).trans_le (hmin hq)))
  have hm0 : m 0 = F.mean p := by simp only [m, (F.flow.orbit_spec hp).1]
  rw [he', hm0] at ht'
  exact hneg.not_ge (ht' ▸ div_nonneg
    (sub_nonneg.mpr (hmin ((F.flow.orbit_spec hp).2.1 u))) (sub_nonneg.mpr (le_of_lt hu)))

end CQL.TwoMenuHistory
