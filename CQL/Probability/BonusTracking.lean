module

public import CQL.Dynamics.JointEulerTracking
public import CQL.Dynamics.JointSemiflow

/-!
# Joint tracking with a vanishing drift error

December 24, A.11 (physical page 60, lines 2691–2698). Use the A.5 grid
comparison on an enlarged space. The additional coordinate stores the
realized drift error. Its differences telescope, so the enlarged noise
converges even if the series of step sizes times errors diverges.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff

namespace CQL.Probability.VanishingBonuses

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S

/-- This deterministic extension of A.5 allows an arbitrary drift error
tending to zero along the path. Both ends of the window can be inside
mesh intervals. The comparison orbit starts at the affine joint state. -/
theorem jointTracking (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    (z p e : ℕ → E) {l : E} (hp : Tendsto p atTop (𝓝 l)) (he : Tendsto e atTop (𝓝 0))
    (hM : Tendsto M.step atTop (𝓝 0))
    (ha : ∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
      M.step j • (sufficientDrift T β (jointToSufficient (z j)) + e j) + (p (j+1)-p j))
    {K : Set E} (hk : IsCompact K) (cv : Convex ℝ K) (hd : K ⊆ jointStateDomain S)
    (hz : ∀ n, z n ∈ K) :
    MapsTo (M.affine z) (Ici 0) K ∧ TracksAllWindows (jointFlow T β) (M.affine z) ∧
      realTimeLimits (M.affine z) = subsequentialLimits z := by
  let P := @jointToSufficient S
  let Q : E × E → E := fun w => sufficientToJoint w.1
  let G : E × E → E × E := fun w => (sufficientDrift T β w.1 + w.2, 0)
  let a := fun k => (P (z k), e k)
  let q := fun k => (p k, e k)
  have hq : Tendsto q atTop (𝓝 (l,0)) := hp.prodMk_nhds he
  have step (k : ℕ) : a (k+1)-a k = M.step k • G (a k) + (q (k+1)-q k) := by
    refine Prod.ext (ha k) ?_
    change e (k+1)-e k = M.step k • (0 : E) + (e (k+1)-e k)
    rw [smul_zero, zero_add]
  let U : Set (E × E) := (positiveFrequencyDomain S ×ˢ univ) ×ˢ univ
  have ho : IsOpen U := ((isOpen_positiveFrequencyDomain S).prod isOpen_univ).prod isOpen_univ
  have hP : Continuous P := contDiff_jointToSufficient.continuous
  have hQ : ContDiffOn ℝ ∞ Q U :=
    contDiffOn_sufficientToJoint.comp (contDiffOn_fst (s := U)) (fun _ hw => hw.1)
  have hG : ContDiffOn ℝ ∞ G U :=
    (((contDiffOn_sufficientDrift T β).comp (contDiffOn_fst (s := U)) (fun _ hw => hw.1)).add
      contDiffOn_snd).prodMk contDiffOn_const
  have qp {v : E} (hv : v ∈ jointStateDomain S) (r : E) : Q (P v,r) = v :=
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hv.2.1)
  let R := insert (0 : E) (range e)
  have hR : IsCompact R := he.isCompact_insert_range
  have rmem (n : ℕ) : e n ∈ R := mem_insert_of_mem _ (mem_range_self n)
  have region {J : Set E} (hj : J ⊆ jointStateDomain S) : (P '' J) ×ˢ R ⊆ U := by
    rintro ⟨_,_⟩ ⟨⟨v,hv,rfl⟩,_⟩
    exact ⟨⟨mem_positiveFrequencyDomain.mpr (hj hv).2.1,mem_univ _⟩,mem_univ _⟩
  let Z := M.affine z
  have hZ : MapsTo Z (Ici 0) K := by
    intro t ht
    obtain ⟨hl,hu⟩ := M.index_bounds ht
    exact M.affine_mem cv (hz _) (hz _) ⟨hl,hu.le⟩
  have compact := (hk.image hP).prod hR
  have loc (n : ℕ) : a n ∈ (P '' K) ×ˢ R := ⟨⟨_,hz n,rfl⟩,rmem n⟩
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn (hG.continuousOn.mono (region hd))
  have jumps := M.jumps_of_euler a q G hM hq (.of_forall fun n => hB _ (loc n)) step
  obtain ⟨LQ,hLQ⟩ := lipschitz_on_compact_in_open ho hQ compact (region hd)
  have hj : Tendsto (fun n => dist (z (n+1)) (z n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun n => (LQ:ℝ)*dist (a (n+1)) (a n)) atTop (𝓝 0) by
        simpa using jumps.const_mul (LQ:ℝ))
    exact .of_forall fun n => by
      have hh := hLQ.dist_le_mul _ (loc (n+1)) _ (loc n)
      simpa only [a,qp (hd (hz _))] using hh
  have hs := M.affine_left_asymptotic z hj
  refine ⟨hZ, ?_, M.affine_limit_set_eq z hj⟩
  intro b hb ε hε
  let Φ := jointFlow T β
  let J := (fun w : ℝ × E => Φ w.1 w.2) '' (Icc 0 (b+1) ×ˢ K)
  have hJ : IsCompact J := (isCompact_Icc.prod hk).image_of_continuousOn
    (jointFlow_continuousOn_compact T β _ hk hd)
  have hJd : J ⊆ jointStateDomain S := by
    rintro _ ⟨w,hw,rfl⟩
    exact jointFlow_mem T β (hd hw.2) hw.1.1
  let H := (P '' (K ∪ J)) ×ˢ R
  have hH : IsCompact H := ((hk.union hJ).image hP).prod hR
  have hHU : H ⊆ U := region (union_subset hd hJd)
  have pk (n : ℕ) : a n ∈ H := ⟨⟨_,Or.inl (hz n),rfl⟩,rmem n⟩
  have pj {w : E} (hw : w ∈ J) : (P w, (0 : E)) ∈ H :=
    ⟨⟨_,Or.inr hw,rfl⟩,mem_insert _ _⟩
  obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open ho hG hH hHU
  obtain ⟨L',hL'⟩ := lipschitz_on_compact_in_open ho hQ hH hHU
  obtain ⟨C,hC⟩ := hH.exists_bound_of_continuousOn (hG.continuousOn.mono hHU)
  obtain ⟨LP,hLP⟩ := contDiff_jointToSufficient.contDiffOn.exists_lipschitzOnWith (by simp) cv hk
  let Y := fun t u => (P (Φ u (Z t)), (0 : E))
  have hinit : Tendsto (fun t => dist (a (M.index t)) (Y t 0)) atTop (𝓝 0) := by
    have d : Tendsto (fun t => dist (P (z (M.index t))) (P (Z t))) atTop (𝓝 0) := by
      apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
        (show Tendsto (fun t => (LP:ℝ)*dist (Z t) (z (M.index t))) atTop (𝓝 0) by
          simpa using hs.const_mul (LP:ℝ))
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      rw [dist_comm]
      exact hLP.dist_le_mul _ (hZ ht) _ (hz _)
    have de := (he.comp M.tendsto_index).dist (tendsto_const_nhds (x := (0 : E)))
    have bound := d.max de
    rw [dist_self, max_self] at bound
    apply bound.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [a,Y,Φ,Prod.dist_eq,jointFlow_zero T β (hd (hZ ht)),Function.comp_apply]
  have yLoc : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 (b+1), Y t u ∈ H ∧
      HasDerivWithinAt (Y t) (G (Y t u)) (Icc 0 (b+1)) u := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht u hu
    refine ⟨pj ⟨(u,Z t),⟨hu,hZ ht⟩,rfl⟩,?_⟩
    have y := (jointFlow_trajectory T β (hd (hZ ht))).toSufficient
    change HasDerivWithinAt (Y t) (sufficientDrift T β (P (Φ u (Z t))) + 0, (0 : E)) _ _
    rw [add_zero]
    exact ((y.2 u hu.1).mono Icc_subset_Ici_self).prodMk (hasDerivWithinAt_const u _ (0 : E))
  let δ := ε/(2*((L':ℝ)+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδle : (L':ℝ)*δ < ε/2 := by
    have hh : δ*(2*((L':ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have grid := M.grid_tracks_window a q G Y hb hM hq step hinit H (.of_forall pk) yLoc
    hL (le_max_left 0 C) (fun v hv => (hC _ hv).trans (le_max_right 0 C)) δ hδ
  obtain ⟨r,hr⟩ := eventually_atTop.mp (hs.eventually_lt_const (half_pos hε))
  filter_upwards [grid,eventually_ge_atTop r,eventually_ge_atTop (0:ℝ)] with t ht hrt h0 u hu
  have endJoint : Φ u (Z t) ∈ J :=
    ⟨(u,Z t),⟨⟨hu.1,hu.2.trans (by linarith)⟩,hZ h0⟩,rfl⟩
  have hf := hL'.dist_le_mul _ (pk (M.index (t+u))) _ (pj endJoint)
  simp only [a,qp (hd (hz _)),qp (hJd endJoint)] at hf
  have close := hf.trans (mul_le_mul_of_nonneg_left (ht u hu).le L'.property)
  exact (dist_triangle _ (z (M.index (t+u))) _).trans_lt (by
    linarith [hr _ (hrt.trans (le_add_of_nonneg_right hu.1))])

end CQL.Probability.VanishingBonuses
