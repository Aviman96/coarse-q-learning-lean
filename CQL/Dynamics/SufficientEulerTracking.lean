module

public import CQL.Dynamics.JointEulerTracking
public import CQL.Dynamics.JointSemiflow
public import CQL.Math.TrackingIntegral

/-! Appendix A.5, pp. 50–51. The sufficient-statistic affine path and its
inverse chart have their own uniform tracking statements. The inverse
chart of this path approaches the affine path through the original states. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal Interval
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S

omit [DecidableEq S] in
theorem convex_positiveSimplex : Convex ℝ (positiveSimplex S) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro s
    change 0 < a*x s+b*y s
    rcases ha.eq_or_lt with rfl|hp
    · simpa [show b=1 by simpa using hab] using hy.1 s
    · exact add_pos_of_pos_of_nonneg (mul_pos hp (hx.1 s)) (mul_nonneg hb (hy.1 s).le)
  · change ∑ s, (a*x s+b*y s) = 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hx.2,hy.2,mul_one,mul_one,hab]

/-- The forward sufficient-coordinate solution through an admissible state. -/
def sufficientFlow (T : ReducedTree S) (β : Sensitivity) (t : ℝ) (w : E) : E :=
  jointToSufficient (jointFlow T β t (sufficientToJoint w))

theorem sufficientFlow_trajectory (T : ReducedTree S) (β : Sensitivity) {w : E}
    (hw : w ∈ sufficientStateDomain S) :
    IsSufficientTrajectoryOn T β (fun u => sufficientFlow T β u w) (Ici 0) :=
  (jointFlow_trajectory T β ((sufficientToJoint_mem_iff _).mpr hw)).toSufficient

/-- The exact affine sufficient statistics satisfy the integral equation up to
an error tending uniformly to zero. Both coordinate windows use the actual
forward flows through their interpolated initial states. -/
theorem TimeMesh.sufficientEulerTracking (M : TimeMesh) (T : ReducedTree S) (β : Sensitivity)
    (z p : ℕ → E) {l : E} (hp : Tendsto p atTop (𝓝 l)) (hM : Tendsto M.step atTop (𝓝 0))
    (ha : ∀ j, jointToSufficient (z (j+1)) - jointToSufficient (z j) =
      M.step j • sufficientDrift T β (jointToSufficient (z j)) + (p (j+1)-p j))
    {K : Set E} (hk : IsCompact K) (hd : K ⊆ jointStateDomain S) (hz : ∀ n, z n ∈ K) :
    let W := M.affine (jointToSufficient ∘ z)
    let QW := sufficientToJoint ∘ W
    (∃ G : Set E, IsCompact G ∧ G ⊆ sufficientStateDomain S ∧ MapsTo W (Ici 0) G) ∧
    Tendsto (fun t => dist (M.affine z t) (QW t)) atTop (𝓝 0) ∧
    TracksAllWindows (sufficientFlow T β) W ∧ TracksAllWindows (jointFlow T β) QW ∧
    ∀ b > 0, ∀ ε > 0, ∀ᶠ t in atTop, ∀ u ∈ Icc 0 b,
      ‖W (t+u)-W t-∫ s in (0:ℝ)..u, sufficientDrift T β (W (t+s))‖ < ε := by
  let P := @jointToSufficient S
  let Q := @sufficientToJoint S
  let a := P ∘ z
  let W := M.affine a
  let F := sufficientDrift T β
  let U : Set E := positiveFrequencyDomain S ×ˢ univ
  have ho : IsOpen U := (isOpen_positiveFrequencyDomain S).prod isOpen_univ
  have hP : Continuous P := contDiff_jointToSufficient.continuous
  have hF : ContinuousOn F U := (contDiffOn_sufficientDrift T β).continuousOn
  have sd : sufficientStateDomain S ⊆ U := fun _ h => ⟨mem_positiveFrequencyDomain.mpr h.1.1,mem_univ _⟩
  have qp {v : E} (hv : v ∈ jointStateDomain S) : Q (P v) = v :=
    sufficientToJoint_jointToSufficient (mem_positiveFrequencyDomain.mpr hv.2.1)
  let A := P '' K
  have hA : IsCompact A := hk.image hP
  have ad : A ⊆ sufficientStateDomain S := fun _ ⟨v,hv,e⟩ => e ▸ (jointToSufficient_mem_iff _).mpr (hd hv)
  have inA (n : ℕ) : a n ∈ A := ⟨_,hz n,rfl⟩
  let seg := fun w : ℝ × (E × E) => w.2.1+w.1 • (w.2.2-w.2.1)
  let G := seg '' (Icc 0 1 ×ˢ (A ×ˢ A))
  have hG : IsCompact G := (isCompact_Icc.prod (hA.prod hA)).image (by dsimp [seg]; fun_prop)
  have gd : G ⊆ sufficientStateDomain S := by
    rintro _ ⟨w,hw,rfl⟩
    exact (convex_positiveSimplex.prod (convex_univ : Convex ℝ (univ : Set (Valuation S)))).add_smul_sub_mem
      (ad hw.2.1) (ad hw.2.2) hw.1
  have ag : A ⊆ G := fun v hv => ⟨(0,v,v),⟨⟨le_rfl,zero_le_one⟩,hv,hv⟩,by simp [seg]⟩
  have hW : MapsTo W (Ici 0) G := by
    intro t ht
    have hi := M.index_bounds ht
    exact ⟨((t-M.time (M.index t))/M.step (M.index t),a (M.index t),a (M.index t+1)),
      ⟨M.fraction_mem ⟨hi.1,hi.2.le⟩,inA _,inA _⟩,rfl⟩
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (hF.mono (ad.trans sd))
  have jump := M.jumps_of_euler a p F hM hp (.of_forall fun n => hB _ (inA n)) ha
  have leftW := M.affine_left_asymptotic a jump
  obtain ⟨LQ,hLQ⟩ := lipschitz_on_compact_in_open ho contDiffOn_sufficientToJoint hG (gd.trans sd)
  have jumpZ : Tendsto (fun n => dist (z (n+1)) (z n)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun n => (LQ:ℝ)*dist (a (n+1)) (a n)) atTop (𝓝 0) by simpa using jump.const_mul (LQ:ℝ))
    exact .of_forall fun n => by
      have e := hLQ.dist_le_mul _ (ag (inA (n+1))) _ (ag (inA n))
      change dist (Q (P (z (n+1)))) (Q (P (z n))) ≤ _ at e
      rwa [qp (hd (hz (n+1))),qp (hd (hz n))] at e
  have leftZ := M.affine_left_asymptotic z jumpZ
  have close : Tendsto (fun t => dist (M.affine z t) (Q (W t))) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun t => dist (M.affine z t) (z (M.index t)) + (LQ:ℝ)*dist (W t) (a (M.index t))) atTop (𝓝 0) by
        simpa using leftZ.add (leftW.const_mul (LQ:ℝ)))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have e := hLQ.dist_le_mul _ (hW ht) _ (ag (inA (M.index t)))
    change dist (Q (W t)) (Q (P (z (M.index t)))) ≤ _ at e
    rw [qp (hd (hz _)),dist_comm (Q _)] at e
    exact (dist_triangle _ (z (M.index t)) _).trans (add_le_add le_rfl e)
  let Y := fun t u => sufficientFlow T β u (W t)
  have qd : Q '' G ⊆ jointStateDomain S := fun _ ⟨v,hv,e⟩ => e ▸ (sufficientToJoint_mem_iff _).mpr (gd hv)
  have hQG := hG.image_of_continuousOn (contDiffOn_sufficientToJoint.continuousOn.mono (gd.trans sd))
  have y0 (t : ℝ) (ht : 0 ≤ t) : Y t 0 = W t := by
    change P (jointFlow _ _ 0 (Q (W t))) = W t
    rw [jointFlow_zero _ _ (qd ⟨_,hW ht,rfl⟩)]
    exact jointToSufficient_sufficientToJoint (sd (gd (hW ht))).1
  have windows (b : ℝ) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 b,
      dist (W (t+u)) (Y t u) < ε ∧ dist (Q (W (t+u))) (jointFlow T β u (Q (W t))) < ε ∧
      ‖W (t+u)-W t-∫ s in (0:ℝ)..u, F (W (t+s))‖ < ε := by
    let J := (fun w : ℝ × E => jointFlow T β w.1 w.2) '' (Icc 0 (b+1) ×ˢ (Q '' G))
    have hJ : IsCompact J := (isCompact_Icc.prod hQG).image_of_continuousOn (jointFlow_continuousOn_compact _ _ _ hQG qd)
    have jd : J ⊆ jointStateDomain S := fun _ ⟨w,hw,e⟩ => e ▸ jointFlow_mem _ _ (qd hw.2) hw.1.1
    let H := G ∪ (P '' J)
    have hH : IsCompact H := hG.union (hJ.image hP)
    have hHU : H ⊆ U := union_subset (gd.trans sd) fun _ ⟨w,hw,e⟩ => e ▸ sd ((jointToSufficient_mem_iff _).mpr (jd hw))
    obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open ho (contDiffOn_sufficientDrift T β) hH hHU
    obtain ⟨L',hL'⟩ := lipschitz_on_compact_in_open ho contDiffOn_sufficientToJoint hH hHU
    obtain ⟨B',hB'⟩ := hH.exists_bound_of_continuousOn (hF.mono hHU)
    have inJ {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc 0 (b+1)) : jointFlow T β u (Q (W t)) ∈ J :=
      ⟨(u,Q (W t)),⟨hu,_,hW ht,rfl⟩,rfl⟩
    have yH {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc 0 (b+1)) : Y t u ∈ H := Or.inr ⟨_,inJ ht hu,rfl⟩
    have yder {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) : HasDerivWithinAt (Y t) (F (Y t u)) (Ici 0) u :=
      (sufficientFlow_trajectory T β (gd (hW ht))).2 u hu
    let c := 2+(L':ℝ)+(L:ℝ)*b
    have hc : 0 < c := by dsimp [c]; positivity
    let δ := ε/c
    have hδ : 0 < δ := div_pos hε hc
    have mulδ : c*δ=ε := mul_div_cancel₀ _ hc.ne'
    have htδ := M.affine_tracks_window a p F Y hb hM hp ha y0 H
      (.of_forall fun n => Or.inl (ag (inA n)))
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht u hu => ⟨yH ht hu,(yder ht hu.1).mono Icc_subset_Ici_self⟩)
      hL (le_max_left 0 B') (fun w hw => (hB' _ hw).trans (le_max_right 0 B')) δ hδ
    filter_upwards [htδ,eventually_ge_atTop (0:ℝ)] with t hclose ht u hu
    have ysub : Icc (0:ℝ) b ⊆ Icc 0 (b+1) := Icc_subset_Icc_right (by linarith)
    have wH {s : ℝ} (hs : s ∈ Icc 0 b) : W (t+s) ∈ H := Or.inl (hW (add_nonneg ht hs.1))
    have e := hL'.dist_le_mul _ (wH hu) _ (yH ht (ysub hu))
    change dist (Q (W (t+u))) (Q (P (jointFlow T β u (Q (W t))))) ≤ _ at e
    rw [qp (jd (inJ ht (ysub hu)))] at e
    have cx : ContinuousOn (fun s => W (t+s)) (Icc 0 b) :=
      (M.continuousOn_affine a).comp (by fun_prop) fun s hs => add_nonneg ht hs.1
    have integral := integralResidual_le_of_tracking F (fun s => W (t+s)) (Y t) hu hδ.le cx
      (fun _ hs => wH hs) (fun _ hs => yH ht (ysub hs)) (by simpa using y0 t ht)
      (fun _ hs => yder ht hs.1) hL (fun _ hs => (hclose _ hs).le)
    simp only [add_zero] at integral
    have scale {v : ℝ} (hv : v < c) : v*δ < ε := mulδ ▸ mul_lt_mul_of_pos_right hv hδ
    have hc1 : 1 < c := by
      apply sub_pos.mp
      rw [show c-1=1+(L':ℝ)+(L:ℝ)*b by dsimp only [c]; ring]
      positivity
    have one : δ < ε := by simpa only [one_mul] using scale hc1
    refine ⟨(hclose u hu).trans one, (e.trans (mul_le_mul_of_nonneg_left (hclose u hu).le L'.property)).trans_lt ?_,
      integral.trans_lt ?_⟩
    · apply scale
      apply sub_pos.mp
      rw [show c-(L':ℝ)=2+(L:ℝ)*b by dsimp only [c]; ring]
      positivity
    · apply scale
      apply sub_pos.mp
      rw [show c-(1+(L:ℝ)*b)=1+(L':ℝ) by dsimp only [c]; ring]
      positivity
  exact ⟨⟨G,hG,gd,hW⟩,close,
    fun b hb ε hε => (windows b hb ε hε).mono fun _ ht u hu => (ht u hu).1,
    fun b hb ε hε => (windows b hb ε hε).mono fun _ ht u hu => (ht u hu).2.1,
    fun b hb ε hε => (windows b hb ε hε).mono fun _ ht u hu => (ht u hu).2.2⟩

end CQL
