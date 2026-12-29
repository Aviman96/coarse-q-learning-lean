module

public import CQL.Bayesian.ContingentPlans
public import CQL.Bayesian.LikelihoodSplit

/-!
# Static results for Appendix H

The strictness assumption for a pure plan is menu-wise. The
recommendation construction works even at exact indifference. The
reward alphabet may have one point and no common-support condition
on the objective laws is required.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open MeasureTheory ProbabilityTheory

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
variable {T : ReducedTree S} (D : Model T Y)
variable {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

theorem menu_strict (φ : Selector T.support) :
    IsStrictSelector T.support (D.value (pureProfile φ)) φ ↔
      IsVE T (D.value (pureProfile φ)) (pureProfile φ) ∧
        MenuWiseStrict T.support (D.value (pureProfile φ)) := by
  constructor
  · intro hs
    exact ⟨(D.equilibrium _).mpr ((hs.greedy_iff _).mpr rfl),
      (menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨φ,hs⟩⟩
  · rintro ⟨hv,hm⟩ ω s hs hne
    have hu := hv.1 ω (φ ω).val (by simp)
    exact lt_of_le_of_ne (hu.2 s hs) fun he => hne
      ((hm ω).unique ⟨hs, fun t ht => (hu.2 t ht).trans_eq he.symm⟩ hu)

theorem strict_unique (φ : Selector T.support)
    (hs : IsStrictSelector T.support (D.value (pureProfile φ)) φ) (ψ : Selector T.support) :
    D.Optimal (D.pool (pureProfile φ)) ψ ↔ ψ = φ := by
  rw [optimal_iff]
  constructor
  · intro h
    exact funext fun ω => Subtype.ext ((hs.maximizes_iff ω _).mp (h ω))
  · rintro rfl ω
    exact (hs.maximizes_iff ω _).mpr rfl

theorem signal_marginals (h : Marginals α σ) (ω : Menu T.support) (s : S) :
    ∑ z : α.Live, α.liveLaw.mass z * (if (z.val ω).val = s then 1 else 0) = σ.val ω s := by
  refine (α.reduce (fun φ => if (φ ω).val = s then 1 else 0)).trans ?_
  simpa only [pureProfile_apply, eq_comm] using h ω s

theorem signal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hv : IsVE T (D.value σ) σ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ α : Law (Selector T.support), Marginals α σ ∧
      (∀ ω s, ∑ z : α.Live, α.liveLaw.mass z * (if (z.val ω).val = s then 1 else 0) =
        σ.val ω s) ∧
      (∀ (z : α.Live) (ω : Menu T.support) (s : S), bonus τ z.val ω s ∈ ({0,τ} : Set ℝ)) ∧
      (∀ z : α.Live, ∀ (ω : Menu T.support) s, s ∈ ω.val → s ≠ (z.val ω).val →
        τ ≤ D.payoff (D.pool σ) τ z.val ω (z.val ω).val - D.payoff (D.pool σ) τ z.val ω s) ∧
      (∀ F : Contingent α, F ≠ follow α →
        D.augmentedUtility α (D.pool σ) τ F < D.augmentedUtility α (D.pool σ) τ (follow α)) ∧
      (letI : MeasurableSpace α.Live := ⊤
       ∃ Q : Measure (ℕ → α.Live), IsProbabilityMeasure Q ∧
         iIndepFun (fun k (x : ℕ → α.Live) => x k) Q ∧
         (∀ (k : ℕ) (z : α.Live), Q.map (fun x => x k) {z} = ENNReal.ofReal (α.mass z.val)) ∧
         IndepFun Prod.fst Prod.snd (Q.prod P) ∧
         (Q.prod P).map Prod.fst = Q ∧ (Q.prod P).map Prod.snd = P) := by
  let a := independent σ
  have ha : Marginals a σ := independent_marginals _
  refine ⟨a, ha, signal_marginals ha, fun z => bonus_values τ z.val,
    D.bonus_gap ha hv τ, ?_, ?_⟩
  · intro F hF
    obtain ⟨_,_,_,hp,hb⟩ := D.contingent_gap ha hv τ hτ F hF
    exact sub_pos.mp (hp.trans_le hb)
  · let : MeasurableSpace a.Live := ⊤
    refine ⟨a.liveLaw.stream, inferInstance, a.liveLaw.iid, ?_,
      a.liveLaw.independent P, a.liveLaw.marginals P⟩
    intro k z
    rw [Law.stream_map, Law.singleton]
    rfl

end CQL.Bayesian.Model
