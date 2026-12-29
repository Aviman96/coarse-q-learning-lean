module

public import CQL.Projection.Encoding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Combining encodings

Binary operations use disjoint auxiliary variables and share the
original inputs. A fresh variable is available for each unary graph.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation CQL.RealExp Function

universe u

variable {I : Type u} {f g : Domain I → ℝ}

theorem Encoded.binary (hf : Encoded f) (hg : Encoded g) (op : ℝ → ℝ → ℝ)
    (hop : ∀ {D : Type u} {u v : Space D → ℝ}, Scalar u → Scalar v →
      Scalar (fun x => op (u x) (v x))) :
    Encoded (fun x => op (f x) (g x)) := by
  obtain ⟨A,hA,c,u,hc,hu,ec,eu⟩ := hf
  obtain ⟨B,hB,d,v,hd,hv,ed,ev⟩ := hg
  let l : A → A ⊕ B := Sum.inl
  let r : B → A ⊕ B := Sum.inr
  have hc' := hc.reindex (rename l)
  have hd' := hd.reindex (rename r)
  have hu' := hu.reindex (rename l)
  have hv' := hv.reindex (rename r)
  refine ⟨A ⊕ B,inferInstance,_,_,hc'.square.add hd'.square,hop hu' hv',?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := ec x
    obtain ⟨z,hz⟩ := ed x
    refine ⟨Sum.elim y z,?_⟩
    rw [sq_add_sq_eq_zero,assign_rename,assign_rename]
    exact ⟨hy,hz⟩
  · intro x y he
    rw [sq_add_sq_eq_zero,assign_rename,assign_rename] at he
    rw [assign_rename,assign_rename,eu _ _ he.1,ev _ _ he.2]

def fresh {A : Type u} : Variables I (Option A) := some (.inr none)

theorem Encoded.unary (hf : Encoded f) (op : ℝ → ℝ)
    (constraint : ℝ → ℝ → ℝ) (value : ℝ → ℝ)
    (total : ∀ t, ∃ r, constraint t r = 0)
    (sound : ∀ t r, constraint t r = 0 → value r = op t)
    (hc' : ∀ {D : Type u} {v : Space D → ℝ} (k : D), Scalar v →
      Scalar (fun z => constraint (v z) (z k)))
    (hv' : ∀ {D : Type u} (k : D), Scalar (fun z : Space D => value (z k))) :
    Encoded (fun x => op (f x)) := by
  obtain ⟨A,hA,c,v,hc,hv,ec,ev⟩ := hf
  let k := fresh (I := I) (A := A)
  have h₁ := hc.reindex (rename (some : A → Option A))
  have h₂ := hv.reindex (rename (some : A → Option A))
  refine ⟨Option A,inferInstance,_,_,h₁.square.add (hc' k h₂).square,hv' k,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := ec x
    obtain ⟨r,hr⟩ := total (f x)
    refine ⟨stack r y,?_⟩
    rw [sq_add_sq_eq_zero,assign_rename]
    exact ⟨hy,show constraint (v (assign x y)) r = 0 by rw [ev x y hy,hr]⟩
  · intro x y he
    rw [sq_add_sq_eq_zero,assign_rename] at he
    change value (assign x y k) = op (f x)
    rw [← ev x _ he.1]
    exact sound _ _ he.2

def inverseEquations (d r : ℝ) := (d * r^2 - r)^2 + (d^2 * r - d)^2

theorem inverse_exact (d r : ℝ) : inverseEquations d r = 0 ↔ r = d⁻¹ := by
  rw [inverseEquations,sq_add_sq_eq_zero,sub_eq_zero,sub_eq_zero]
  by_cases hd : d = 0
  · simp [hd,eq_comm]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    rw [mul_comm,h.2]
    field_simp
  · rintro rfl
    constructor <;> field_simp

theorem Encoded.inverse (hf : Encoded f) : Encoded (fun x => (f x)⁻¹) := by
  apply hf.unary (fun t => t⁻¹) inverseEquations id
    (fun t => ⟨_,(inverse_exact t _).mpr rfl⟩) (fun d r => (inverse_exact d r).mp)
  · intro D v k hv
    have hu := Scalar.coord k
    exact ((hv.mul hu.square).sub hu).square.add ((hv.square.mul hu).sub hv).square
  · exact fun k => Scalar.coord k

theorem Encoded.exp (hf : Encoded f) : Encoded (fun x => Real.exp (f x)) := by
  apply hf.unary Real.exp (fun t r => r-t) Real.exp (fun t => ⟨t,sub_self _⟩)
    (fun _ _ h => congrArg Real.exp (sub_eq_zero.mp h))
  · exact fun k hv => (Scalar.coord k).sub hv
  · exact fun k => Scalar.expo k

end CQL.Projection
