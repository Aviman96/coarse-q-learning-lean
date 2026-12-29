module

public import CQL.Equilibrium.UniformEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-! The static portion of Theorem B.6, Appendix lines 1166–1207, p. 62.
One fixed ambient neighborhood contains the high-sensitivity equilibrium branch. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology BigOperators NNReal
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {u : Valuation S}
  {a : Selector T.support}

private theorem sensitivity_exp_neg {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun β : Sensitivity => C * Real.exp (-((β:ℝ)*η))) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const hη)
  simpa only [Function.comp_def, id_eq, mul_zero] using h.const_mul C

private theorem sensitivity_mul_exp_neg {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun β : Sensitivity => C*(β:ℝ)*Real.exp (-((β:ℝ)*η))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const hη)
  have h' : Tendsto (fun β : Sensitivity => ((C / η) * (((β:ℝ)*η) * Real.exp (-((β:ℝ)*η)))))
      atTop (𝓝 0) := by simpa only [Function.comp_def, id_eq, pow_one, mul_zero] using h.const_mul (C/η)
  apply h'.congr
  intro β
  field_simp [hη.ne']

/-- A row-sum bound for a linear map in finite-product sup norms bounds its operator norm. -/
theorem opNorm_le_of_rowSums (L : Valuation S →L[ℝ] Valuation S) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ s : S, ∑ k : S, |L (Pi.single k 1) s| ≤ q) : ‖L‖ ≤ q := by
  apply L.opNorm_le_bound hq
  intro z
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg z))).mpr
  intro s
  have hz : (∑ k, z k • (Pi.single k 1 : Valuation S)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have eval : L z s = ∑ k, z k * L (Pi.single k 1) s := by
    rw [← hz] at ⊢
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply, mul_ite]
  change |L z s| ≤ _
  rw [eval]
  calc
    _ ≤ ∑ k : S, |z k * L (Pi.single k 1) s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : S, ‖z‖ * |L (Pi.single k 1) s| := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z k) (abs_nonneg _)
    _ = (∑ k : S, |L (Pi.single k 1) s|) * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h s) (norm_nonneg _)

/-- Necessity uses the actual SVE sequence and its uniform target estimate on one ball. -/
theorem IsStrictSelector.closestConsistent_of_isLSVE (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) (hs : IsLSVE T u) : IsClosestConsistent T u := by
  obtain ⟨r, η, C, hr, hη, _, h⟩ := ha.uniform_estimates hu
  obtain ⟨b,z,hb,hfix,hz⟩ := hs
  have close : Tendsto z atTop (𝓝 (closestAssessment T u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ((sensitivity_exp_neg hη C).comp hb)
    filter_upwards [hb.eventually_ge_atTop 1, hz.eventually (closedBall_mem_nhds u hr)] with j hj hv
    rw [dist_eq_norm]
    exact (hfix j).symm ▸ (h (b j) hj (z j) hv).2.1
  exact fun s => congrFun (tendsto_nhds_unique hz close) s

omit [DecidableEq S] in
/-- The fixed point given by Banach on a closed ball is unique there. The image of the
entire ball lies strictly in its concentric half-radius ball. -/
private theorem fixedPoint_on_ball (f : Valuation S → Valuation S) (u : Valuation S)
    {r : ℝ} (hr : 0 < r)
    (hmap : MapsTo f (closedBall u r) (ball u (r/2)))
    (hlip : LipschitzOnWith (1/2 : ℝ≥0) f (closedBall u r)) :
    ∃ z ∈ ball u (r/2), z = f z ∧ ∀ y ∈ closedBall u r, y = f y → y = z := by
  let D := closedBall u r
  have self : MapsTo f D D := hmap.mono_right (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  let F := self.restrict f D D
  have hL : LipschitzWith (1/2 : ℝ≥0) F := fun x y => hlip x.property y.property
  have hF : ContractingWith (1/2 : ℝ≥0) F := ⟨by norm_num, hL⟩
  let : Nonempty D := ⟨⟨u, mem_closedBall_self hr.le⟩⟩
  let : CompleteSpace D := isClosed_closedBall.isComplete.completeSpace_coe
  let z := hF.fixedPoint F
  have hfixed : f z.val = z.val := congrArg Subtype.val hF.fixedPoint_isFixedPt
  exact ⟨z.val, hfixed ▸ hmap z.property, hfixed.symm, fun y hy hfy =>
    congrArg Subtype.val (hF.fixedPoint_unique (x := ⟨y,hy⟩) (Subtype.ext hfy.symm))⟩

/-- Static branch for B.6, also usable for B.7's weaker ordering hypothesis. All
sensitivities above one threshold share the center, ball and exponential prefactor.
At each such sensitivity the assessment is a contraction on that very ball. -/
theorem IsStrictSelector.exists_contracting_branch (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) (hcons : IsClosestConsistent T u) :
    ∃ r : ℝ, 0 < r ∧ ∃ β₀ : Sensitivity, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∃ z : Sensitivity → Valuation S, Tendsto z atTop (𝓝 u) ∧ ∀ β ≥ β₀,
        z β ∈ ball u (r/2) ∧ IsSVE T β (z β) ∧
        (∀ w ∈ closedBall u r, IsSVE T β w → w = z β) ∧
        ‖z β - u‖ ≤ C * Real.exp (-((β:ℝ)*η)) ∧
        LipschitzOnWith (1/2 : ℝ≥0) (assessment T β) (closedBall u r) := by
  obtain ⟨r, η, C, hr, hη, hC, h⟩ := ha.uniform_estimates hu
  have huEq : closestAssessment T u = u := (funext hcons).symm
  have hs : ∀ᶠ β : Sensitivity in atTop, 1 ≤ β ∧ C * Real.exp (-((β:ℝ)*η)) < r/2 ∧
      C*(β:ℝ)*Real.exp (-((β:ℝ)*η)) < 1/2 :=
    (eventually_ge_atTop 1).and (((sensitivity_exp_neg hη C).eventually_lt_const (half_pos hr)).and
      ((sensitivity_mul_exp_neg hη C).eventually_lt_const (by norm_num)))
  obtain ⟨b₀,hb⟩ := eventually_atTop.mp hs
  have existsPoint (β : Sensitivity) (hβ : b₀ ≤ β) :
      ∃ z ∈ ball u (r/2), IsSVE T β z ∧ (∀ w ∈ closedBall u r, IsSVE T β w → w=z) ∧
        ‖z-u‖ ≤ C*Real.exp (-((β:ℝ)*η)) ∧
        LipschitzOnWith (1/2 : ℝ≥0) (assessment T β) (closedBall u r) := by
    obtain ⟨h₁, hsmall, hhalf⟩ := hb β hβ
    have he (v : Valuation S) (hv : v ∈ closedBall u r) : ‖assessment T β v-u‖ ≤
        C*Real.exp (-((β:ℝ)*η)) := huEq ▸ (h β h₁ v hv).2.1
    have hmap : MapsTo (assessment T β) (closedBall u r) (ball u (r/2)) := fun v hv =>
      mem_ball.mpr (by rw [dist_eq_norm]; exact (he v hv).trans_lt hsmall)
    have hL : LipschitzOnWith (1/2 : ℝ≥0) (assessment T β) (closedBall u r) :=
      (convex_closedBall u r).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun v _ => (hasFDerivAt_assessment T β v).differentiableAt) (fun v hv => by
          change ‖fderiv ℝ (assessment T β) v‖ ≤ (1/2 : ℝ)
          exact opNorm_le_of_rowSums _ (by norm_num) fun s => ((h β h₁ v hv).2.2 s).trans hhalf.le)
    obtain ⟨z,hz,hfix,hunique⟩ := fixedPoint_on_ball (assessment T β) u hr hmap hL
    have hz' : z ∈ closedBall u r := mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith))
    exact ⟨z,hz,hfix,hunique,hfix ▸ he z hz',hL⟩
  let z (β : Sensitivity) := if hβ : b₀ ≤ β then (existsPoint β hβ).choose else u
  have hbranch (β : Sensitivity) (hβ : b₀ ≤ β) := (existsPoint β hβ).choose_spec
  have hfix (β : Sensitivity) (hβ : b₀ ≤ β) :
      z β ∈ ball u (r/2) ∧ IsSVE T β (z β) ∧ (∀ w ∈ closedBall u r, IsSVE T β w → w=z β) ∧
        ‖z β-u‖ ≤ C*Real.exp (-((β:ℝ)*η)) ∧
        LipschitzOnWith (1/2 : ℝ≥0) (assessment T β) (closedBall u r) := by
    simpa only [z, dite_eq_left hβ] using hbranch β hβ
  refine ⟨r,hr,b₀,C,η,hC,hη,z,?_,hfix⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (sensitivity_exp_neg hη C)
  filter_upwards [eventually_ge_atTop b₀] with β hβ
  exact (dist_eq_norm _ _).trans_le (hfix β hβ).2.2.2.1

/-- For any selector satisfying B.5's minimizing-winner hypothesis, closest consistency
is sufficient even for classes which win no menu. The witnessing sensitivities start
at the branch threshold, so every term of the sequence is an actual equilibrium. -/
theorem IsStrictSelector.isLSVE_iff_closestConsistent (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) : IsLSVE T u ↔ IsClosestConsistent T u := by
  refine ⟨ha.closestConsistent_of_isLSVE hu, fun hc => ?_⟩
  obtain ⟨_, _, b, _, _, _, _, z, hz, hfix⟩ := ha.exists_contracting_branch hu hc
  let seq (n : ℕ) : Sensitivity := b+n
  have hinf : Tendsto seq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : Sensitivity) ≤ b+n from le_add_of_nonneg_left (show 0 ≤ b from zero_le))
      tendsto_natCast_atTop_atTop
  refine ⟨seq, z ∘ seq, hinf, fun n => ?_, hz.comp hinf⟩
  exact (hfix (seq n) (show b ≤ b+n from le_add_of_nonneg_right (by positivity))).2.1

/-- B.6.p1–p2 on strict valuation equilibria. -/
theorem IsStrictVE.isLSVE_iff_closestConsistent (h : IsStrictVE T u) :
    IsLSVE T u ↔ IsClosestConsistent T u := by
  obtain ⟨a,ha,hu⟩ := h.exists_uniqueClosestWinner
  exact ha.isLSVE_iff_closestConsistent hu

end CQL
