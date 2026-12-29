module

public import CQL.Folds.Pair

/-!
# The local two-root and zero-root alternatives

The statement holds in a fixed state neighborhood, chosen inside
any prescribed neighborhood. The two roots have opposite nonzero
determinant signs. The signed augmented determinant selects the side
on which the pair is present.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Set Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasPair (H : E × ℝ → E) (p : E × ℝ) : Prop :=
  ∀ W ∈ 𝓝 p.1, ∃ U ∈ 𝓝 p.1, U ⊆ W ∧ ∀ᶠ b in 𝓝 p.2,
    (foldJacobian H p * (b - p.2) < 0 → ∀ u ∈ U, H (u,b) ≠ 0) ∧
    (0 < foldJacobian H p * (b - p.2) →
      ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ stateDet H (u,b) < 0 ∧ 0 < stateDet H (v,b) ∧
        ∀ w ∈ U, H (w,b) = 0 ↔ w = u ∨ w = v)

variable [FiniteDimensional ℝ E] {H : E × ℝ → E} {p : E × ℝ}
    {g : E × ℝ → E × ℝ} {x : ℝ → E × ℝ}

theorem IsCramerChart.hasPair (c : IsCramerChart H p g x) (hH : AnalyticAt ℝ H p)
    (hd : stateDet H p = 0) : HasPair H p := by
  intro W hW
  obtain ⟨r,hb,he⟩ := c.turning hH c.equations
  have hn : foldJacobian H p ≠ 0 := by
    simpa only [c.at_zero] using c.jacobian_ne.self_of_nhds
  have hc : ∀ᶠ y in 𝓝 p, stateDet H y ∈ Icc (-r) r :=
    (analyticAt_stateDet hH).continuousAt.eventually (by
      rw [hd]; exact Icc_mem_nhds (neg_neg_of_pos hb.pos) hb.pos)
  obtain ⟨R,hR,hy⟩ := Metric.eventually_nhds_iff.mp (hc.and c.recover)
  let U := W ∩ ball p.1 R
  have hU : U ∈ 𝓝 p.1 := inter_mem hW (ball_mem_nhds _ hR)
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), (x t).1 ∈ U :=
    c.analytic.continuousAt.fst.eventually (by change U ∈ 𝓝 (x 0).1; rw [c.at_zero]; exact hU)
  obtain ⟨η,hη,hpair⟩ := hb.pair ht
  have fh : ContinuousAt (fun b => foldJacobian H p * (b - p.2)) p.2 :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  refine ⟨U,hU,inter_subset_left,?_⟩
  have hs : ∀ᶠ b in 𝓝 p.2, foldJacobian H p * (b - p.2) < η :=
    fh.eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [hs,ball_mem_nhds p.2 hR] with b hη' hR'
  let z := foldJacobian H p * (b - p.2)
  have recover (w : E) (hw : w ∈ U) (hz : H (w,b) = 0) :
      ∃ t ∈ Icc (-r) r, height H p x t = z ∧ x t = (w,b) := by
    have hh := hy (show dist (w,b) p < R by rw [Prod.dist_eq]; exact max_lt hw.2 hR')
    have hh' := hh.2 hz
    exact ⟨_,hh.1,by rw [height,hh'],hh'⟩
  constructor
  · intro hn' w hw hw'
    obtain ⟨t,htt,htz,_⟩ := recover w hw hw'
    exact hn'.not_ge ((hb.nonneg htt).trans_eq htz)
  · intro hpos
    obtain ⟨s,t,hr,hr',hs',ht',hu,hv,es,et,hw⟩ := hpair z ⟨hpos,hη'⟩
    have eq (a : ℝ) (ha : height H p x a = z) : ((x a).1,b) = x a := by
      have hh := sub_left_inj.mp (mul_left_cancel₀ hn ha)
      exact Prod.ext rfl hh.symm
    have eqs := eq s es
    have eqt := eq t et
    have ds : stateDet H ((x s).1,b) < 0 := by rw [eqs,(he s hr).2]; exact hs'
    have dt : 0 < stateDet H ((x t).1,b) := by rw [eqt,(he t hr').2]; exact ht'
    refine ⟨_,hu,_,hv,?_,ds,dt,?_⟩
    · intro heq
      rw [heq] at ds
      exact ds.not_ge dt.le
    · intro w hw'
      constructor
      · intro hz
        obtain ⟨a,ha,ha',hax⟩ := recover w hw' hz
        rcases hw a ha ha' with rfl | rfl
        · exact Or.inl (congrArg Prod.fst hax.symm)
        · exact Or.inr (congrArg Prod.fst hax.symm)
      · rintro (rfl | rfl)
        · rw [eqs]; exact (he s hr).1
        · rw [eqt]; exact (he t hr').1

end CQL.Folds
