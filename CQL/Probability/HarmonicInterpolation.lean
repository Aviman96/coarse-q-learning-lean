module

public import CQL.Math.TimeMesh
public import CQL.Probability.CalendarProcess

/-! Appendix A.5, pp. 50–51. The actual retained-prior clock, affine joint
interpolation and compact convex localization inside the relative state domain. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace CQL

variable {I : Type*} [Fintype I] [Nonempty I]

def harmonicMesh (κ : Prior I) : TimeMesh where
  time := learningClock κ
  initial := by simp [learningClock]
  strict := strictMono_nat_of_lt_succ fun n => by
    simp [learningClock,Finset.sum_range_succ,commonGain,show 0 < priorMass κ + n + 1 by
      linarith [priorMass_add_time_pos κ n]]
  unbounded := by
    have hχ := priorMass_pos κ
    have h : ¬ Summable (commonGain κ) := by
      intro h
      have h' : Summable (fun n : ℕ => 1 / |(n:ℝ)+(priorMass κ+1)| ^ (1:ℝ)) :=
        h.congr fun n => by rw [Real.rpow_one,abs_of_pos (by positivity)]; unfold commonGain; ring
      exact (lt_irrefl (1:ℝ)) ((Real.summable_one_div_nat_add_rpow _ _).1 h')
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := commonGain κ)
      (fun n => by unfold commonGain; positivity)).mp h

theorem harmonicMesh_step (κ : Prior I) (n : ℕ) : (harmonicMesh κ).step n = commonGain κ n := by
  simp [TimeMesh.step,harmonicMesh,learningClock,Finset.sum_range_succ]

theorem harmonicMesh_step_tendsto (κ : Prior I) : Tendsto (harmonicMesh κ).step atTop (𝓝 0) := by
  simp_rw [funext (harmonicMesh_step κ)]
  exact (tendsto_atTop_add_const_right atTop 1
    (tendsto_atTop_add_const_left atTop (priorMass κ) tendsto_natCast_atTop_atTop)).const_div_atTop 1

namespace Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def jointObservationState (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (x : Ω) (k : ℕ) := (retainedValue D X κ v₀ k x, retainedFrequency D κ X k x)

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem retainedFrequency_mem_simplex {x : Ω} (hx : ∀ j, X.choice j x ∈ D.activeLabels) (n : ℕ) :
    retainedFrequency D κ X n x ∈ positiveSimplex D.ActiveClass := by
  let c (j : ℕ) : D.ActiveClass := ⟨X.choice j x,hx j⟩
  have e (s : D.ActiveClass) : visitsBefore c n s = visitsBefore (fun j => X.choice j x) n s.val := by
    unfold visitsBefore
    congr 1
    ext j
    simp [c,Subtype.ext_iff]
  have equal : learningFrequency (retainedPrior D κ) c n = retainedFrequency D κ X n x :=
    funext fun s => by simp [learningFrequency,retainedFrequency,retainedPrior,e]
  exact equal ▸ learningFrequency_mem_positiveSimplex _ c n

private theorem global_floor {f : ℕ → ℝ} (h : ∀ n, 0 < f n) {b : ℝ}
    (hb : 0 < b) (he : ∀ᶠ n in atTop, b ≤ f n) : ∃ d > 0, ∀ n, d ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let s := insert b ((Finset.range N).image f)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hs, (Finset.lt_min'_iff _ _).mpr ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hb
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
      exact h j
  · intro n
    by_cases hn : n < N
    · exact Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hn,rfl⟩))
    · exact (Finset.min'_le s _ (Finset.mem_insert_self _ _)).trans (hN _ (le_of_not_gt hn))

/-- A single compact convex set contains every joint grid state and lies wholly
inside the physical state domain. All constants may depend on the realized path. -/
theorem ObjectiveSampling.compact_joint_path (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∃ K : Set (Valuation D.ActiveClass × Valuation D.ActiveClass), IsCompact K ∧ Convex ℝ K ∧
      K ⊆ jointStateDomain D.ActiveClass ∧ ∀ n, jointObservationState D X κ v₀ x n ∈ K := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [h.activeBoundednessAndSampling hm] with x hx
  obtain ⟨hc,⟨B,hB⟩,hlim,_⟩ := hx
  let f := fun n => minimumCoordinate D.reducedSupport.nonempty_class (retainedFrequency D κ X n x)
  have simplex (n : ℕ) := retainedFrequency_mem_simplex (κ := κ) hc n
  have fpos (n : ℕ) : 0 < f n := (Finset.lt_inf'_iff (f := retainedFrequency D κ X n x) Finset.univ_nonempty).mpr (fun s _ => (simplex n).1 s)
  have bounded : atTop.IsBoundedUnder (· ≥ ·) f := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ f n
    exact .of_forall fun n => (fpos n).le
  obtain ⟨d,hd,hfloor⟩ := global_floor fpos (half_pos hlim)
    ((eventually_lt_of_lt_liminf (half_lt_self hlim) bounded).mono fun _ hn => hn.le)
  let J : Set (Valuation D.ActiveClass) := Icc (fun _ => d) (fun _ => 1)
  let K := J ∩ {q : Valuation D.ActiveClass | ∑ s, q s = 1}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have cv : Convex ℝ K := by
    apply (convex_Icc _ _).inter
    intro p hp q hq a b _ _ hab
    change (∑ s, (a*p s+b*q s)) = 1
    change (∑ s, p s) = 1 at hp
    change (∑ s, q s) = 1 at hq
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hp,hq,mul_one,hab]
  refine ⟨Metric.closedBall (0 : Valuation D.ActiveClass) B ×ˢ K, (isCompact_closedBall _ _).prod hK,
    (convex_closedBall _ _).prod cv, fun q hq => ⟨Set.mem_univ _,fun s => hd.trans_le (hq.2.1.1 s),hq.2.2⟩, ?_⟩
  intro n
  refine ⟨by simpa [jointObservationState,retainedValue] using hB n,
    ⟨fun s => (hfloor n).trans (Finset.inf'_le _ (Finset.mem_univ s)), fun s => ?_⟩,(simplex n).2⟩
  exact (Finset.single_le_sum (fun i _ => ((simplex n).1 i).le) (Finset.mem_univ s)).trans_eq (simplex n).2

end Probability
end CQL
