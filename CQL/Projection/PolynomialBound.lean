module

public import CQL.Projection.Interpolation
public import CQL.Projection.IsolatedPerturbations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Uniform bound in the polynomial case

Every finitely sampled set of regular zeros persists after a sufficiently
small diagonal higher-power perturbation. Its new positions are bounded
in number by interpolation, with no restriction on the coefficients.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Function
open scoped ContDiff Topology

variable {ι A : Type*} [Fintype ι]

theorem polynomial_bound {F : Space ι → Space ι} (hF : ContDiff ℝ ∞ F)
    (d : ℕ) (h : ∀ i, Degree d (fun x => F x i)) : Bound F ((d+1) ^ Fintype.card ι) := by
  classical
  intro s hs
  let G := fun x : Space ι => fun i => x i ^ (d+1)
  have hg : ContDiff ℝ ∞ G :=
    contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : ι => ℝ) i).pow _
  have ep := (persist hF hg s hs).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ⟨x,hi,hx⟩, ht⟩ := (ep.and self_mem_nhdsWithin).exists
  have hn : t ≠ 0 := (show 0 < t from ht).ne'
  rw [← Fintype.card_coe]
  apply sample_bound hi
  intro i
  refine ⟨_,Degree.scale t⁻¹ (h i),fun j => ?_⟩
  rw [hx, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hn]

def System (e : List ι) (F : A → Space ι → Space ι) : Prop :=
  ∀ i, Family e (fun a x => F a x i)

theorem System.smooth {e : List ι} {F : A → Space ι → Space ι} (h : System e F) (a : A) :
    ContDiff ℝ ∞ (F a) :=
  contDiff_pi.mpr fun i => (h i).smooth a

theorem System.polynomial {F : A → Space ι → Space ι} (h : System [] F) :
    ∃ N : ℕ, ∀ a : A, Bound (F a) N := by
  classical
  choose d hd using fun i => (h i).degree
  let n := Finset.univ.sup d
  exact ⟨(n+1)^Fintype.card ι, fun a => polynomial_bound (h.smooth a) n
    fun i => (hd i a).enlarge (Finset.le_sup (f := d) (Finset.mem_univ _))⟩

end CQL.Projection
