module

public import CQL.RegularParameters.Rank
public import CQL.RegularParameters.Projection

/-!
# An exponential equation for simultaneous failure of the rank test

December 24, Appendix B, (B.1), (B.2), (B.8). The equation is evaluated
on real ambient arrays. Positivity of every restored mass is imposed by
an auxiliary equation. At admissible data the terms recover the actual
assessment and the derivatives at fixed primitives.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds RealExp Function

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {I : Type*}

namespace Test

def weight (q : Raw H) (u : Valuation S) (i : S) :=
  ∑ ω ∈ menusFor H i, q.1 ω * logit 1 u ω.val i

def value (q : Raw H) (u : Valuation S) (i : S) :=
  (∑ ω ∈ menusFor H i, q.1 ω * logit 1 u ω.val i * extendIncidences H q.2 ω.val i) /
    weight q u i

def entry (q : Raw H) (u : Valuation S) (i j : S) :=
  1 / weight q u i *
    ∑ ω ∈ menusFor H i, q.1 ω * logit 1 u ω.val i * logit 1 u ω.val j *
      (value q u i - extendIncidences H q.2 ω.val i)

theorem entry_data (T : ReducedTree S) (v : Valuation S) (b : ℝ) :
    entry (data T.parameters) (b • v) = scaledEntry T v b := by
  funext i j
  rw [scaledEntry,assessment_partial_eq_sum]
  rfl

def both (s t : ℝ) := s^2 + t^2

def allEq {J : Type*} [Fintype J] (f : J → ℝ) := ∑ i, (f i)^2

theorem allEq_zero {J : Type*} [Fintype J] (f : J → ℝ) :
    allEq f = 0 ↔ ∀ i, f i = 0 := by
  rw [allEq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

/-- Input order is the restored mass and incidence arrays, sensitivity,
valuation, left annihilator, vector pairing to one, and positivity witnesses. -/
def system (q : Raw H) (b : ℝ) (v a z : Valuation S) (w : Menu H → ℝ) : ℝ :=
  both (allEq fun ω => q.1 ω * w ω ^ 2 - 1)
    (both (allEq fun i => v i - value q (b • v) i)
      (both ((∑ i, a i * z i) - 1)
        (both (allEq fun j => ∑ i, a i * stateEntry b (entry q (b • v)) i j)
          (∑ i, a i * sensitivityEntry v (entry q (b • v)) i))))

theorem positive {q : Raw H} {b : ℝ} {v a z : Valuation S} {w : Menu H → ℝ}
    (h : system q b v a z w = 0) : ∀ ω, 0 < q.1 ω := by
  rw [system,both,sq_add_sq_eq_zero,allEq_zero] at h
  exact fun ω => (positive_iff _).mpr ⟨w ω,sub_eq_zero.mp (h.1 ω)⟩

theorem system_data (T : ReducedTree S) (b : ℝ) (v : Valuation S) :
    (∃ (a z : Valuation S) (w : Menu T.support → ℝ), system (data T.parameters) b v a z w = 0) ↔
      equation T (v,b) = 0 ∧ ¬ Surjective (fderiv ℝ (equation T) (v,b)) := by
  have he : (∀ i, v i - value (data T.parameters) (b • v) i = 0) ↔ equation T (v,b) = 0 :=
    (funext_iff (f := equation T (v,b)) (g := 0)).symm
  simp only [system,both,sq_add_sq_eq_zero,allEq_zero,he,entry_data,
    rank_failure_iff,state_entry,sensitivity_entry]
  constructor
  · rintro ⟨a,z,w,_,hv,hz,hj,hb⟩
    exact ⟨hv,a,z,sub_eq_zero.mp hz,hj,hb⟩
  · rintro ⟨hv,a,z,hz,hj,hb⟩
    choose w hw using fun ω => (positive_iff _).mp (T.parameters.mass_pos ω)
    exact ⟨a,z,w,fun ω => sub_eq_zero.mpr (hw ω),hv,sub_eq_zero.mpr hz,hj,hb⟩

private theorem both_term {s t : Domain I → ℝ} (hs : Term s) (ht : Term t) :
    Term (fun x => both (s x) (t x)) := by
  simp only [both,pow_two]
  exact (hs.mul hs).add (ht.mul ht)

private theorem all_term {J : Type*} [Fintype J] {f : Domain I → J → ℝ}
    (hf : ∀ j, Term (fun x => f x j)) : Term (fun x => allEq (f x)) := by
  simp only [allEq,pow_two]
  exact Term.sum _ fun j _ => (hf j).mul (hf j)

variable {q : Domain I → Raw H} {u : Domain I → Valuation S}

/-- Componentwise description of the restored affine coordinates. -/
structure DataTerms (q : Domain I → Raw H) : Prop where
  mass : ∀ ω, Term (fun x => (q x).1 ω)
  payoff : ∀ i, Term (fun x => (q x).2 i)

omit [Fintype S] in
private theorem prob (hu : ∀ i, Term (fun x => u x i)) (ω : Finset S) (i : S) :
    Term (fun x => logit 1 (u x) ω i) := by
  by_cases h : i ∈ ω
  · simp only [logit_of_mem _ _ h,logitDenom,NNReal.coe_one,one_mul]
    exact (hu i).exp.div (Term.sum _ fun j _ => (hu j).exp)
  · simp only [logit_of_notMem _ _ h]
    exact .parameter _

theorem DataTerms.extend (hq : DataTerms q) (ω : Menu H) (i : S) :
    Term (fun x => extendIncidences H (q x).2 ω.val i) := by
  by_cases h : i ∈ ω.val
  · simp only [extendIncidences,dite_eq_left ω.property,dite_eq_left h]
    exact hq.payoff _
  · simp only [extendIncidences,dite_eq_left ω.property,dite_eq_right h]
    exact .parameter _

theorem DataTerms.weight_term (hq : DataTerms q) (hu : ∀ i, Term (fun x => u x i)) (i : S) :
    Term (fun x => weight (q x) (u x) i) :=
  Term.sum _ fun ω _ => (hq.mass ω).mul (prob hu ω.val i)

theorem DataTerms.value_term (hq : DataTerms q) (hu : ∀ i, Term (fun x => u x i)) (i : S) :
    Term (fun x => value (q x) (u x) i) := by
  refine Term.div ?_ (hq.weight_term hu i)
  exact Term.sum _ fun ω _ => ((hq.mass ω).mul (prob hu ω.val i)).mul (hq.extend ω i)

theorem DataTerms.entry_term (hq : DataTerms q) (hu : ∀ i, Term (fun x => u x i)) (i j : S) :
    Term (fun x => entry (q x) (u x) i j) := by
  refine ((Term.parameter 1).div (hq.weight_term hu i)).mul ?_
  exact Term.sum _ fun ω _ =>
    (((hq.mass ω).mul (prob hu ω.val i)).mul (prob hu ω.val j)).mul
      ((hq.value_term hu i).sub (hq.extend ω i))

theorem system_term {v a z : Domain I → Valuation S} {w : Domain I → Menu H → ℝ}
    (hq : DataTerms q) (hv : ∀ i, Term (fun x => v x i))
    (ha : ∀ i, Term (fun x => a x i)) (hz : ∀ i, Term (fun x => z x i))
    (hw : ∀ i, Term (fun x => w x i)) :
    Term (fun x => system (q x) x.1 (v x) (a x) (z x) (w x)) := by
  let u (x : Domain I) := (x.1 : ℝ) • v x
  have hu (i : S) : Term (fun x => u x i) := Term.base.mul (hv i)
  have he := hq.entry_term hu
  unfold system
  refine both_term (all_term fun ω => ?_) (both_term (all_term fun i => ?_)
    (both_term ?_ (both_term (all_term fun j => ?_) ?_)))
  · simp only [pow_two]
    exact ((hq.mass ω).mul ((hw ω).mul (hw ω))).sub (.parameter 1)
  · exact (hv i).sub (hq.value_term hu i)
  · exact (Term.sum _ fun i _ => (ha i).mul (hz i)).sub (.parameter 1)
  · exact Term.sum _ fun i _ => (ha i).mul ((Term.parameter _).sub (Term.base.mul (he i j)))
  · exact Term.sum _ fun i _ => (ha i).mul
      ((Term.parameter 0).sub (Term.sum _ fun j _ => (hv j).mul (he i j)))

end Test
end CQL.RegularParameters
