module

public import CQL.Bayesian.LawStream
import Mathlib.Probability.Independence.Process.Basic

/-!
# Independence of two complete observation streams

If two finite-valued functions of one draw are independent, their
sequences on the iid experiment are independent. Compare Appendix H,
lines 9330–9335. The proof first factors every finite-dimensional law.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
namespace CQL.BayesianConnections
open Bayesian

variable {I A B : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (p : Law I) [MeasurableSpace A] [MeasurableSpace B]

private theorem finite_image (f : I → A) (m : Finset ℕ) :
    p.stream.map (fun x (i : m) => f (x i)) = Measure.pi (fun _ : m => p.measure.map f) := by
  let F : (ℕ → I) → ℕ → A := fun x j => f (x j)
  have hF : Measurable F := Measurable.of_eval fun j =>
    (Measurable.of_discrete (f := f)).comp (measurable_pi_apply j)
  have he : p.stream.map F = Measure.infinitePi (fun _ : ℕ => p.measure.map f) :=
    Measure.infinitePi_map_pi (fun _ : ℕ => p.measure) (f := fun _ => f)
      (fun _ => Measurable.of_discrete)
  change p.stream.map (m.restrict ∘ F) = _
  rw [← Measure.map_map (Finset.measurable_restrict m) hF,he,Measure.infinitePi_map_restrict]

variable [Fintype A] [Fintype B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {f : I → A} {g : I → B}

private theorem finite_independent (h : IndepFun f g p.measure) (m : Finset ℕ) :
    IndepFun (fun x : ℕ → I => fun i : m => f (x i))
      (fun x => fun i : m => g (x i)) p.stream := by
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  have h₁ : Measurable (fun (x : ℕ → I) (i : m) => f (x i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i.val)
  have h₂ : Measurable (fun (x : ℕ → I) (i : m) => g (x i)) :=
    Measurable.of_eval fun i => hg.comp (measurable_pi_apply i.val)
  let pair := fun i => (f i,g i)
  have h₃ : Measurable (fun (x : ℕ → I) (i : m) => pair (x i)) :=
    Measurable.of_eval fun i => (hf.prodMk hg).comp (measurable_pi_apply i.val)
  apply (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).mpr
  rw [finite_image p f m,finite_image p g m]
  apply Measure.ext_of_singleton
  rintro ⟨z,w⟩
  have he :
      (fun x : ℕ → I => (fun i : m => f (x i),fun i : m => g (x i))) ⁻¹' {(z,w)} =
      (fun (x : ℕ → I) (i : m) => pair (x i)) ⁻¹' {fun i => (z i,w i)} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq,funext_iff,pair,forall_and]
  have hp : p.measure.map pair = (p.measure.map f).prod (p.measure.map g) :=
    h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  rw [Measure.map_apply (h₁.prodMk h₂) (measurableSet_singleton _),he,
    ← Measure.map_apply h₃ (measurableSet_singleton _),finite_image p pair m,hp,
    Measure.pi_singleton,← singleton_prod_singleton,Measure.prod_prod,
    Measure.pi_singleton,Measure.pi_singleton,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← singleton_prod_singleton,Measure.prod_prod]

theorem independent_streams (h : IndepFun f g p.measure) :
    IndepFun (fun x : ℕ → I => fun k => f (x k)) (fun x => fun k => g (x k)) p.stream := by
  refine IndepFun.process_indepFun_process
    (X := fun k (x : ℕ → I) => f (x k)) (Y := fun k x => g (x k))
    (fun k => Measurable.of_discrete.comp (measurable_pi_apply k))
    (fun k => Measurable.of_discrete.comp (measurable_pi_apply k)) ?_
  intro m n
  let left : ((m ∪ n : Finset ℕ) → A) → m → A :=
    fun z i => z ⟨i.val,Finset.mem_union_left _ i.property⟩
  let right : ((m ∪ n : Finset ℕ) → B) → n → B :=
    fun w i => w ⟨i.val,Finset.mem_union_right _ i.property⟩
  exact (finite_independent p h (m ∪ n)).comp (φ := left) (ψ := right)
    Measurable.of_discrete Measurable.of_discrete

end CQL.BayesianConnections
