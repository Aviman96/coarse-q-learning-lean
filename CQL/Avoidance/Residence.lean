module

public import CQL.Avoidance.History
import Mathlib.Topology.Bases

/-!
# Small state cells at sufficiently late dates of positive residence
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E]

theorem positive_cell {H : MeasurableSpace Ω} {U : Set Ω} (hU : MeasurableSet[H] U)
    (hu : 0 < P.real U) {w : Ω → E} (hw : Measurable[H] w) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V ⊆ U, MeasurableSet[H] V ∧ 0 < P.real V ∧
      ∀ i ∈ V, ∀ j ∈ V, dist (w i) (w j) ≤ ρ := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense E
  let V (x : E) := U ∩ (w ⁻¹' ball x (ρ/2))
  have he : U ⊆ ⋃ x ∈ s, V x := by
    intro i hi
    obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp (hd (w i)) (ρ/2) (half_pos hρ)
    exact mem_iUnion₂.mpr ⟨x,hx,hi,h⟩
  have hp : ∃ x ∈ s, 0 < P.real (V x) := by
    by_contra! h
    have hz : P (⋃ x ∈ s, V x) = 0 := (measure_biUnion_null_iff hs).mpr
      (fun x hx => (measureReal_eq_zero_iff (measure_ne_top P _)).mp
        (le_antisymm (h x hx) measureReal_nonneg))
    exact hu.ne' ((measureReal_eq_zero_iff (measure_ne_top P _)).mpr (measure_mono_null he hz))
  obtain ⟨x,_,hx⟩ := hp
  refine ⟨V x,inter_subset_left,hU.inter (hw isOpen_ball.measurableSet),hx,?_⟩
  intro i hi j hj
  have hi' : dist (w i) x < ρ/2 := hi.2
  have hj' : dist (w j) x < ρ/2 := hj.2
  exact (dist_triangle_right _ _ _).trans ((add_le_add hi'.le hj'.le).trans_eq (add_halves _))

def stayed (W : ℕ → Ω → E) (p : E) (r : ℝ) (m n : ℕ) :=
  {ω | ∀ k ∈ Finset.Icc m n, dist (W k ω) p < r}

def resident (W : ℕ → Ω → E) (p : E) (r : ℝ) (m : ℕ) :=
  ⋂ n, stayed W p r m n

omit [TopologicalSpace.SeparableSpace E] in
theorem stayed_known {W : ℕ → Ω → E} (hw : ∀ k, Measurable[F k] (W k))
    (p : E) (r : ℝ) (m n : ℕ) : MeasurableSet[F n] (stayed W p r m n) := by
  have he : stayed W p r m n = ⋂ k ∈ Finset.Icc m n, W k ⁻¹' ball p r := by
    ext x
    simp [stayed,mem_ball]
  rw [he]
  refine MeasurableSet.biInter (Finset.Icc m n).countable_toSet fun k hk => ?_
  exact F.mono (Finset.mem_Icc.mp hk).2 _ (hw k isOpen_ball.measurableSet)

omit [TopologicalSpace.SeparableSpace E] in
theorem resident_known {W : ℕ → Ω → E} (hw : ∀ k, Measurable[F k] (W k))
    (p : E) (r : ℝ) (m : ℕ) : MeasurableSet (resident W p r m) :=
  MeasurableSet.iInter fun k => F.le k _ (stayed_known hw p r m k)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] mΩ in
theorem resident_iff {W : ℕ → Ω → E} {p : E} {r : ℝ} {m : ℕ} {ω : Ω} :
    ω ∈ resident W p r m ↔ ∀ k ≥ m, dist (W k ω) p < r := by
  constructor
  · intro h k hk
    exact (mem_iInter.mp h k) k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩)
  intro h
  exact mem_iInter.mpr fun _ k hk => h k (Finset.mem_Icc.mp hk).1

theorem residence_cell {W : ℕ → Ω → E} (hw : ∀ k, Measurable[F k] (W k))
    {p : E} {r : ℝ} {m : ℕ} (hp : 0 < P.real (resident W p r m))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ρ > 0, ∃ U, MeasurableSet[F n] U ∧ 0 < P.real U ∧
      (∀ i ∈ U, ∀ j ∈ U, dist (W n i) (W n j) ≤ ρ) ∧
      P.real (U ∩ (resident W p r m)ᶜ) ≤ η * P.real U := by
  have ha : Antitone (stayed W p r m) := by
    intro i j hij ω hω k hk
    exact hω k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hij⟩)
  filter_upwards [positive_history (stayed_known hw p r m) ha hp hη] with n hn
  intro ρ hρ
  obtain ⟨E,hE,he,h⟩ := hn
  obtain ⟨U,hu,hU,hp',hd⟩ := positive_cell hE he (hw n) hρ
  exact ⟨U,hU,hp',hd,h U hu hU⟩

end CQL.Avoidance
