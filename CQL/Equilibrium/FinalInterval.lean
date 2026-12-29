module

public import CQL.Equilibrium.RegularOutside
public import CQL.Equilibrium.TailPairs
public import Mathlib.Analysis.Analytic.Basic

/-!
# The regular interval above all exceptional levels

Any finite bound on the nonhyperbolic set gives a last interval.
Choose the largest bad level or zero if none exists. The analytic
sections on this entire interval are continuous selections of SVE
on the nonnegative sensitivity space.
-/

@[expose] public section
noncomputable section
namespace CQL.Tail
open Set Filter ExpTangent Regularity
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem final_interval (hf : (exceptional T).Finite) :
    ∃ B : Sensitivity, IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ) ∧
      ∀ β : Sensitivity, (β : ℝ) ∈ Ioi (B : ℝ) → Regular T β := by
  let e := (hf.insert 0).toFinset
  have he : (0 : ℝ) ∈ e := (hf.insert 0).mem_toFinset.mpr (mem_insert _ _)
  have hn : e.Nonempty := ⟨0,he⟩
  let B : Sensitivity := ⟨e.max' hn,Finset.le_max' e _ he⟩
  have hm : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ) :=
    ⟨(hf.insert 0).mem_toFinset.mp (e.max'_mem hn),
      fun x hx => Finset.le_max' e _ ((hf.insert 0).mem_toFinset.mpr hx)⟩
  refine ⟨B,hm,fun β hb => regular_outside T ?_⟩
  intro h
  exact (show (B : ℝ) < β from hb).not_ge (hm.2 (mem_insert_of_mem _ h))

def Sections (I : Set ℝ) {n : ℕ} (b : Fin n → ℝ → Valuation S) : Prop :=
  (∀ i, AnalyticOnNhd ℝ (b i) I) ∧
  ∀ β : Sensitivity, (β : ℝ) ∈ I →
    Function.Injective (fun i => b i (β : ℝ)) ∧ range (fun i => b i (β : ℝ)) = sveSet T β

theorem Sections.continuous_tail {n : ℕ} {a : Sensitivity} {b : Fin n → ℝ → Valuation S}
    (h : Sections T (Ioi (a : ℝ)) b) (i : Fin n) :
    ContinuousOn (fun β : Sensitivity => b i (β : ℝ)) (Ioi a) :=
  (h.1 i).continuousOn.comp NNReal.continuous_coe.continuousOn (fun _ hx => hx)

theorem Sections.exhaust_tail {n : ℕ} {a : Sensitivity} {b : Fin n → ℝ → Valuation S}
    (h : Sections T (Ioi (a : ℝ)) b) :
    ∀ᶠ β : Sensitivity in atTop, range (fun i => b i (β : ℝ)) = sveSet T β :=
  (eventually_gt_atTop a).mono fun β hb => (h.2 β hb).2

end CQL.Tail
