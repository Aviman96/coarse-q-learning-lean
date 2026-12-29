module

public import CQL.Math.AffineEulerWindows
public import CQL.Math.WindowTracking
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Dynamics.SmoothFields
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Appendix A.5, pp. 50–51. Transfer a convergently perturbed Euler scheme in
sufficient coordinates to the actual affine joint path. The comparison orbit
starts at the affine joint state at the given real time. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff

namespace CQL

/-- A smooth field on an open set admits one Lipschitz constant on every compact subset. -/
theorem lipschitz_on_compact_in_open {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {U H : Set E}
    (ho : IsOpen U) (hr : ContDiffOn ℝ ∞ f U) (hH : IsCompact H) (hs : H ⊆ U) :
    ∃ L, LipschitzOnWith L f H := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hH
  intro x hx
  obtain ⟨L,V,hV,hl⟩ := ((hr.contDiffAt (ho.mem_nhds (hs hx))).of_le (by simp) : ContDiffAt ℝ 1 f x).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hl⟩

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S

/-- The affine interpolation of the original joint states tracks the joint
flow and has exactly the sampled subsequential limits. The compact set is
relative to the strictly positive simplex and may depend on the path. -/
theorem TimeMesh.jointEulerTracking (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    (z p : ℕ → E) {l : E} (hp : Tendsto p atTop (𝓝 l)) (hM : Tendsto M.step atTop (𝓝 0))
    (ha : ∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
      M.step j • sufficientDrift T β (jointToSufficient (z j)) + (p (j+1)-p j))
    {K : Set E} (hk : IsCompact K) (cv : Convex ℝ K) (hd : K ⊆ jointStateDomain S) (hz : ∀ n, z n ∈ K)
    (Φ : ℝ → E → E) (hzero : ∀ q ∈ K, Φ 0 q = q)
    (hflow : ∀ q ∈ K, IsJointTrajectoryOn T β (fun t => Φ t q) (Ici 0))
    (hcont : ∀ b : ℝ, ContinuousOn (fun w : ℝ × E => Φ w.1 w.2) (Icc 0 b ×ˢ K)) :
    MapsTo (M.affine z) (Ici 0) K ∧ TracksAllWindows Φ (M.affine z) ∧
      realTimeLimits (M.affine z) = subsequentialLimits z := by
  let a := fun n => jointToSufficient (z n)
  let Z := M.affine z
  let P := @jointToSufficient S
  let Q := @sufficientToJoint S
  let U : Set E := positiveFrequencyDomain S ×ˢ univ
  let F := sufficientDrift T β
  have ho : IsOpen U := (isOpen_positiveFrequencyDomain S).prod isOpen_univ
  have hP : Continuous P := contDiff_jointToSufficient.continuous
  have pu {v : E} (hv : v ∈ jointStateDomain S) : P v ∈ U := ⟨mem_positiveFrequencyDomain.mpr hv.2.1,Set.mem_univ _⟩
  have qp {v : E} (hv : v ∈ jointStateDomain S) : Q (P v) = v := sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hv.2.1)
  have hZ : MapsTo Z (Ici 0) K := by
    intro t ht
    obtain ⟨hl,hu⟩ := M.index_bounds ht
    exact M.affine_mem cv (hz _) (hz _) ⟨hl,hu.le⟩
  have Hcompact : IsCompact (P '' K) := hk.image hP
  have HU : P '' K ⊆ U := fun _ ⟨q,hq,e⟩ => e ▸ pu (hd hq)
  have hF : ContinuousOn F U := (contDiffOn_sufficientDrift T β).continuousOn
  obtain ⟨B,hB⟩ := Hcompact.exists_bound_of_continuousOn (hF.mono HU)
  have hlA : Tendsto (fun n => dist (a (n+1)) (a n)) atTop (𝓝 0) :=
    M.jumps_of_euler a p F hM hp (.of_forall fun n => hB _ ⟨z n,hz n,rfl⟩) ha
  obtain ⟨LQ,hLQ⟩ := lipschitz_on_compact_in_open ho contDiffOn_sufficientToJoint Hcompact HU
  have hj : Tendsto (fun n => dist (z (n+1)) (z n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun n => (LQ:ℝ)*dist (a (n+1)) (a n)) atTop (𝓝 0) by simpa using hlA.const_mul (LQ:ℝ))
    exact .of_forall fun n => by
      have hh := hLQ.dist_le_mul (a (n+1)) ⟨_,hz _,rfl⟩ (a n) ⟨_,hz _,rfl⟩
      change dist (Q (P (z (n+1)))) (Q (P (z n))) ≤ _ at hh
      rw [qp (hd (hz (n+1))), qp (hd (hz n))] at hh
      exact hh
  have hs := M.affine_left_asymptotic z hj
  refine ⟨hZ,?_,M.affine_limit_set_eq z hj⟩
  intro b hb ε hε
  let J := (fun w : ℝ × E => Φ w.1 w.2) '' (Icc 0 (b+1) ×ˢ K)
  have hJ : IsCompact J := (isCompact_Icc.prod hk).image_of_continuousOn (hcont (b+1))
  have hJd : J ⊆ jointStateDomain S := fun _ ⟨u,hu,e⟩ => e ▸ (hflow _ hu.2).1 hu.1.1
  let H := P '' (K ∪ J)
  have hH : IsCompact H := (hk.union hJ).image hP
  have hHU : H ⊆ U := fun _ ⟨v,hv,e⟩ => e ▸ pu ((union_subset hd hJd) hv)
  have pk {q : E} (hq : q ∈ K) : P q ∈ H := ⟨q,Or.inl hq,rfl⟩
  have pj {q : E} (hq : q ∈ J) : P q ∈ H := ⟨q,Or.inr hq,rfl⟩
  obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open ho (contDiffOn_sufficientDrift T β) hH hHU
  obtain ⟨L',hL'⟩ := lipschitz_on_compact_in_open ho contDiffOn_sufficientToJoint hH hHU
  obtain ⟨B',hB'⟩ := hH.exists_bound_of_continuousOn (hF.mono hHU)
  obtain ⟨LP,hLP⟩ := contDiff_jointToSufficient.contDiffOn.exists_lipschitzOnWith (by simp) cv hk
  let Y := fun t u => P (Φ u (Z t))
  have hinit : Tendsto (fun t => dist (a (M.index t)) (Y t 0)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun t => (LP:ℝ)*dist (Z t) (z (M.index t))) atTop (𝓝 0) by simpa using hs.const_mul (LP:ℝ))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have he := hLP.dist_le_mul (z (M.index t)) (hz _) (Z t) (hZ ht)
    simpa only [Y,a,hzero _ (hZ ht),dist_comm (z _)] using he
  have yLoc : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 (b+1), Y t u ∈ H ∧
      HasDerivWithinAt (Y t) (F (Y t u)) (Icc 0 (b+1)) u := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht u hu
    have y := (hflow _ (hZ ht)).toSufficient
    exact ⟨pj ⟨(u,Z t),⟨hu,hZ ht⟩,rfl⟩,(y.2 u hu.1).mono Icc_subset_Ici_self⟩
  let δ := ε/(2*((L':ℝ)+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδle : (L':ℝ)*δ < ε/2 := by
    have hden : 0 < 2*((L':ℝ)+1) := by positivity
    have he : δ*(2*((L':ℝ)+1)) = ε := div_mul_cancel₀ _ hden.ne'
    nlinarith
  have grid := M.grid_tracks_window a p F Y hb hM hp ha hinit H (.of_forall fun n => pk (hz n)) yLoc
    hL (le_max_left 0 B') (fun v hv => (hB' _ hv).trans (le_max_right 0 B')) δ hδ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hs.eventually_lt_const (half_pos hε))
  filter_upwards [grid,eventually_ge_atTop R,eventually_ge_atTop (0:ℝ)] with t ht hR' h0 u hu
  have endJoint : Φ u (Z t) ∈ J := ⟨(u,Z t),⟨⟨hu.1,hu.2.trans (by linarith)⟩,hZ h0⟩,rfl⟩
  have hf := hL'.dist_le_mul (a (M.index (t+u))) (pk (hz _)) (Y t u) (pj endJoint)
  change dist (Q (P (z _))) (Q (P (Φ u (Z t)))) ≤ _ at hf
  rw [qp (hd (hz _)),qp (hJd endJoint)] at hf
  have close := hf.trans (mul_le_mul_of_nonneg_left (ht u hu).le L'.property)
  exact (dist_triangle _ (z (M.index (t+u))) _).trans_lt (by
    linarith [hR _ (hR'.trans (le_add_of_nonneg_right hu.1))])

end CQL
