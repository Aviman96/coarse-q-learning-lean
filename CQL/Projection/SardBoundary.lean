module

public import CQL.Projection.GraphLift
public import CQL.Projection.IsolatedPerturbations
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Choosing a regular cutting surface

For a square smooth system use equal-dimensional Sard twice. Composing
with the retraction onto the graph makes every point critical. Almost
every target thus avoids the whole graph as well as the critical values
of the original system.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Function MeasureTheory Set
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι]

theorem regular_ae {F : Space ι → Space ι} (h : ContDiff ℝ ∞ F) :
    ∀ᵐ b ∂volume, ∀ z, F z = b → jac F z ≠ 0 := by
  rw [ae_iff]
  have he : {b | ¬ ∀ z, F z = b → jac F z ≠ 0} = F '' {z | jac F z = 0} := by
    ext b
    simp only [mem_ofPred_eq, mem_image, not_forall, not_not, exists_prop, and_comm]
  rw [he]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fderiv ℝ F)
    (fun z _ => ((h.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)) ?_
  exact fun _ hz => hz

theorem regular_dense {F : Space ι → Space ι} (h : ContDiff ℝ ∞ F) :
    Dense {b | ∀ z, F z = b → jac F z ≠ 0} :=
  Measure.dense_of_ae (regular_ae h)

private theorem tail_singular (z : Up ι) : ¬ Injective (fderiv ℝ tail z) := by
  classical
  intro hi
  let v : Up ι := axis none
  have he : fderiv ℝ tail z v = 0 := by
    funext j
    have hh := fderiv_apply (tail_smooth.differentiable (by simp) z) j
    have hd := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Option ι => ℝ) (some j) z
    have hu : fderiv ℝ (fun y => tail y j) z v = 0 := by
      change fderiv ℝ (fun y : Up ι => y (some j)) z v = 0
      rw [hd.fderiv]
      simp [v,axis]
    rw [hh] at hu
    exact hu
  have hz : v = 0 := hi (he.trans (map_zero _).symm)
  have := congrFun hz none
  simp [v,axis] at this

theorem regular_off_graph {F : Up ι → Up ι} (i : ι) (h : ContDiff ℝ ∞ F) :
    Dense {b | (∀ z, F z = b → jac F z ≠ 0) ∧ ∀ z, F z = b → level i z ≠ 0} := by
  let G := F ∘ graph i
  have hg : ContDiff ℝ ∞ G := h.comp (graph_smooth i)
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [regular_ae h, regular_ae (hg.comp tail_smooth)] with b hb hh
  refine ⟨hb, fun z hz he => ?_⟩
  have hz' : (G ∘ tail) z = b := by rw [comp_apply, show G = F ∘ graph i from rfl, comp_apply, eq_graph he, hz]
  have hi := (jac_iff _ _).mp (hh z hz')
  rw [fderiv_comp _ (hg.differentiable (by simp) _) (tail_smooth.differentiable (by simp) _)] at hi
  exact tail_singular z fun u v hv => hi (congrArg (fderiv ℝ G (tail z)) hv)

theorem positive_target {F : Up ι → Up ι} (i : ι) (h : ContDiff ℝ ∞ F)
    {p : Up ι → Prop} (hp : ∀ᶠ y in 𝓝 0, p y) :
    ∃ b, 0 < b none ∧ p b ∧ (∀ z, F z = b → jac F z ≠ 0) ∧
      ∀ z, F z = b → level i z ≠ 0 := by
  obtain ⟨W,hw,ho,h0⟩ := _root_.mem_nhds_iff.mp hp
  have hc : Continuous (fun t : ℝ => stack t (0 : Space ι)) :=
    (stack_smooth contDiff_id contDiff_const).continuous
  have he : stack (0:ℝ) (0 : Space ι) = 0 := stack_zero.mpr ⟨rfl,rfl⟩
  have hi : ∀ᶠ t : ℝ in 𝓝 0, stack t (0 : Space ι) ∈ W :=
    hc.continuousAt.eventually (ho.mem_nhds (by change stack 0 0 ∈ W; rw [he]; exact h0))
  obtain ⟨t,ht,ht'⟩ := ((hi.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have op : IsOpen (W ∩ {y : Up ι | 0 < y none}) :=
    ho.inter (isOpen_lt continuous_const (continuous_apply none))
  obtain ⟨b,hreg,hb,hpos⟩ := (regular_off_graph i h).exists_mem_open op
    ⟨stack t 0,ht,ht'⟩
  exact ⟨b,hpos,hw hb,hreg⟩

end CQL.Projection
