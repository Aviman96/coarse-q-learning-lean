module

public import CQL.Critical.AnalyticZeros
public import CQL.Folds.SingularLocus

/-!
# Discarding an analytic equation after one scale is eliminated

Both the projected map and the scalar constraint ignore the same
coordinate. Every stratum of the regular cover then projects to
critical values of a map on a hypersurface.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Set Filter MeasureTheory Module
open scoped Topology
variable {W ι F : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {D q : Rows W ι → ℝ} {L : Rows W ι → F} {i j : ι}

omit [FiniteDimensional ℝ W] in
theorem Ignores.write_eq (h : Ignores q (axis W i)) (x : Rows W ι) (t : ℝ) :
    q (write x i t) = q x := by
  have he := h x (t - x.2 i)
  rw [slide,show x.2 i + (t - x.2 i) = t by abel] at he
  exact he

theorem remove_null (μ : Measure F) [μ.IsAddHaarMeasure]
    (hd : finrank ℝ (Rows W ι) = finrank ℝ F + 1)
    {U : Set (Rows W ι)} (ho : IsOpen U) (hl : ContDiffOn ℝ 1 L U)
    (hq : ∀ x, AnalyticAt ℝ q x) (ha : ∃ a, q a ≠ 0)
    (hi : Ignores q (axis W i)) (he : ∀ x t, L (write x i t) = L x) :
    μ (L '' {x | x ∈ U ∧ q x = 0}) = 0 := by
  obtain ⟨a,ha⟩ := ha
  have hj (n : ℕ) : ContDiff ℝ 1 (jet a q n) :=
    contDiff_iff_contDiffAt.mpr fun x => (analytic_jet hq a n x).contDiffAt
  have hm (n : ℕ) : μ (criticalImage U L (jet a q n)) = 0 :=
    measure_image_critical_hypersurface μ hd ho hl (hj n).contDiffOn
  refine measure_mono_null ?_ (measure_iUnion_null hm)
  rintro y ⟨x,⟨hx,hx'⟩,rfl⟩
  obtain ⟨n,hn,hn'⟩ := regular_jet hq ha hx'
  refine mem_iUnion.mpr ⟨n,x,⟨hx,hn,hn',?_⟩,rfl⟩
  apply erased_kernel (((hl.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).prodMk
    ((hj n).differentiable one_ne_zero x)) i
  exact fun t => Prod.ext (he x t) ((hi.jet hq a n).write_eq x t)

end CQL.Critical
