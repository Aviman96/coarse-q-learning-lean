module

public import CQL.Dynamics.JointFlowLaws
public import CQL.Dynamics.JointRateBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-! ## Continuous dependence of the joint flow

Proposition A.5, Appendix lines 319–330, uses the actual joint forward
flow at arbitrary points of the harmonic interpolation.
-/

@[expose] public section
noncomputable section
open Set
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

/-- The trajectories from a relative neighborhood of one admissible pair stay in a
single ambient compact subset of the positive-frequency domain for all forward times. -/
private theorem joint_trap_near (p : Valuation S × Valuation S) (hp : p ∈ jointStateDomain S) :
    ∃ r > 0, ∃ K : Set (Valuation S × Valuation S), IsCompact K ∧
      K ⊆ univ ×ˢ positiveFrequencyDomain S ∧
      ∀ q ∈ jointStateDomain S, dist q p < r →
        MapsTo (fun t => jointFlow T β t q) (Ici 0) K := by
  let := T.support.nonempty_class
  let d := Finset.univ.inf' Finset.univ_nonempty p.2 / 2
  have hd : 0 < d := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun s _ => hp.2.1 s)
  let l : Valuation S := fun s => min (payoffMin T s) (p.1 s - 1)
  let u : Valuation S := fun s => max (payoffMax T s) (p.1 s + 1)
  have hK : payoffBox T ⊆ Icc l u := fun v hv =>
    ⟨fun s => (min_le_left _ _).trans (hv.1 s), fun s => (hv.2 s).trans (le_max_left _ _)⟩
  choose f hf hprop using fun s => exists_pos_le_propensity_on_isCompact T β s
    (isCompact_Icc : IsCompact (Icc l u))
  let X := Icc (fun s => min d (f s)) (fun _ : S => (1:ℝ))
  refine ⟨min 1 d, lt_min one_pos hd, Icc l u ×ˢ X, isCompact_Icc.prod isCompact_Icc, ?_, ?_⟩
  · exact fun y hy => ⟨mem_univ _, mem_positiveFrequencyDomain.mpr
      fun s => (lt_min hd (hf s)).trans_le (hy.2.1 s)⟩
  intro q hq hnear t ht
  let z := fun a => jointFlow T β a q
  have hz := jointFlow_trajectory T β hq
  have hw : IsJointTrajectoryOn T β z (Icc 0 t) :=
    ⟨fun _ ha => hz.1 ha.1, hz.2.mono Icc_subset_Ici_self⟩
  have hzero : z 0 = q := jointFlow_zero T β hq
  have hcoord (s : S) : |q.1 s - p.1 s| ≤ 1 :=
    (dist_le_pi_dist _ _ s).trans ((le_max_left _ _).trans (hnear.le.trans (min_le_left _ _)))
  have hx (s : S) : d ≤ q.2 s := by
    have herr : |q.2 s - p.2 s| ≤ d :=
      (dist_le_pi_dist _ _ s).trans ((le_max_right _ _).trans (hnear.le.trans (min_le_right _ _)))
    have hmin := Finset.inf'_le p.2 (Finset.mem_univ s)
    dsimp [d] at *
    linarith [(abs_le.mp herr).1]
  have hbox : valuationTrappingBox T (z 0).1 ⊆ Icc l u := by
    apply valuationTrappingBox_subset_Icc T hK
    rw [hzero]
    exact ⟨fun s => (min_le_right _ _).trans (by linarith [(abs_le.mp (hcoord s)).1]),
      fun s => (le_max_right _ _).trans' (by linarith [(abs_le.mp (hcoord s)).2])⟩
  have hsimp := (hz.1 ht).2
  refine ⟨hbox (hw.mapsTo_valuationTrappingBox (x := t) ⟨ht,le_rfl⟩), fun s => ?_, fun s => ?_⟩
  · have hb := (hw.frequency_lower_bounds (t := t) ⟨ht,le_rfl⟩ s
      (fun v hv => hprop s v (hbox hv))).2
    rw [hzero] at hb
    exact (min_le_min_right _ (hx s)).trans hb
  · exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (hsimp.1 i).le)
      (Finset.mem_univ s)).trans_eq hsimp.2

/-- Local continuous dependence with one exponential Grönwall factor for all future
times. The radius permits arbitrary strictly positive frequencies and signed scores. -/
theorem exists_jointFlow_dist_bound (p : Valuation S × Valuation S) (hp : p ∈ jointStateDomain S) :
    ∃ r > 0, ∃ L : NNReal, ∀ q ∈ jointStateDomain S, dist q p < r → ∀ t ≥ 0,
      dist (jointFlow T β t q) (jointFlow T β t p) ≤ dist q p * Real.exp (L*t) := by
  obtain ⟨r,hr,K,hK,hpos,htrap⟩ := joint_trap_near T β p hp
  have hlocal : LocallyLipschitzOn K (jointDrift T β) := by
    intro y hy
    have hd : ContDiffAt ℝ 1 (jointDrift T β) y :=
      ((contDiffOn_jointDrift T β).contDiffAt
        ((isOpen_univ.prod (isOpen_positiveFrequencyDomain S)).mem_nhds (hpos hy))).of_le (by simp)
    obtain ⟨L,U,hU,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  refine ⟨r,hr,L,fun q hq hd t ht => ?_⟩
  have hqO := (jointFlow_trajectory T β hq).2.mono (Icc_subset_Ici_self : Icc (0:ℝ) t ⊆ Ici 0)
  have hpO := (jointFlow_trajectory T β hp).2.mono (Icc_subset_Ici_self : Icc (0:ℝ) t ⊆ Ici 0)
  have hqK := htrap q hq hd
  have hpK := htrap p hp (by simpa using hr)
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => jointDrift T β) (s := fun _ => K)
    (fun _ _ => hL) hqO.continuousOn
    (fun a ha => (hqO a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun a ha => hqK ha.1) hpO.continuousOn
    (fun a ha => (hpO a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun a ha => hpK ha.1)
    (δ := dist q p) (by simp only [jointFlow_zero T β hq, jointFlow_zero T β hp, le_refl])
    t ⟨ht,le_rfl⟩
  simpa only [sub_zero] using h

/-- Relative joint continuity in time and the complete valuation/frequency initial pair. -/
theorem jointFlow_continuousOn :
    ContinuousOn (fun a : ℝ × (Valuation S × Valuation S) => jointFlow T β a.1 a.2)
      (Ici 0 ×ˢ jointStateDomain S) := by
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r,hr,L,hL⟩ := exists_jointFlow_dist_bound T β p hp
  obtain ⟨d,hd,hpath⟩ := Metric.continuousWithinAt_iff.mp
    ((jointFlow_trajectory T β hp).2.continuousOn t ht) (ε/2) (half_pos hε)
  let M := Real.exp (L*(t+1))
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min (min r 1) (min d (ε/2/M)),
    lt_min (lt_min hr one_pos) (lt_min hd (div_pos (half_pos hε) hM)), ?_⟩
  rintro ⟨s,q⟩ ⟨hs,hq⟩ hdist
  change max (dist s t) (dist q p) < _ at hdist
  have htime := (le_max_left _ _).trans_lt hdist
  have hspace := (le_max_right _ _).trans_lt hdist
  have hst : s ≤ t+1 := by
    have hdist' := htime.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Real.dist_eq] at hdist'
    linarith [(abs_lt.mp hdist').2]
  have hqp := hspace.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hLip := hL q hq hqp s hs
  have he : Real.exp (L*s) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst L.coe_nonneg)
  have small : dist q p * M < ε/2 := (lt_div_iff₀ hM).mp
    (hspace.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hstart := hLip.trans_lt ((mul_le_mul_of_nonneg_left he dist_nonneg).trans_lt small)
  have hend := hpath hs (htime.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  exact (dist_triangle (jointFlow T β s q) (jointFlow T β s p) (jointFlow T β t p)).trans_lt (by linarith)

/-- Uniform continuity on any bounded forward window and compact subset of admissible initial pairs. -/
theorem jointFlow_uniformContinuousOn_compact (b : ℝ) {K : Set (Valuation S × Valuation S)}
    (hK : IsCompact K) (hD : K ⊆ jointStateDomain S) :
    UniformContinuousOn (fun p : ℝ × (Valuation S × Valuation S) => jointFlow T β p.1 p.2)
      (Icc 0 b ×ˢ K) :=
  (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    ((jointFlow_continuousOn T β).mono (Set.prod_mono Icc_subset_Ici_self hD))

theorem jointFlow_continuousOn_compact (b : ℝ) {K : Set (Valuation S × Valuation S)}
    (hK : IsCompact K) (hD : K ⊆ jointStateDomain S) :
    ContinuousOn (fun p : ℝ × (Valuation S × Valuation S) => jointFlow T β p.1 p.2)
      (Icc 0 b ×ˢ K) := (jointFlow_uniformContinuousOn_compact T β b hK hD).continuousOn

end CQL
