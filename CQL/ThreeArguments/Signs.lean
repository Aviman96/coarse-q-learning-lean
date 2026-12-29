module

public import CQL.ThreeArguments.Quadratic

/-! # The real, mixed and complex cases in the two-dimensional quotient -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

theorem alternatives (hs : Fintype.card S = 3) (a : S) (hv : IsSVE T β v)
    (hh : Hyperbolic T β) :
    ∃ z w : ℂ, relativeSpectrum T β v a = {z,w} ∧
    ((0 < d T β v ∧ statistic T β v < 0 ∧ z.re < 0 ∧ w.re < 0) ∨
     (d T β v < 0 ∧ z.im = 0 ∧ w.im = 0 ∧
      ((z.re < 0 ∧ 0 < w.re) ∨ (0 < z.re ∧ w.re < 0))) ∨
     (0 < d T β v ∧ 0 < statistic T β v ∧ 0 < z.re ∧ 0 < w.re)) := by
  obtain ⟨z,w,h,hp⟩ := pair_exists T β v hs a (hh v hv)
  exact ⟨z,w,h,hp.signs⟩

theorem excluded (hs : Fintype.card S = 3) (hv : IsSVE T β v) (hh : Hyperbolic T β) :
    d T β v ≠ 0 ∧ (0 < d T β v → statistic T β v ≠ 0) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by rw [hs]; decide)
  obtain ⟨z,w,_,he⟩ := alternatives hs a hv hh
  rcases he with ⟨hd,ht,_⟩ | ⟨hd,_⟩ | ⟨hd,ht,_⟩
  · exact ⟨hd.ne',fun _ => ht.ne⟩
  · exact ⟨hd.ne,fun hp => (hd.not_gt hp).elim⟩
  · exact ⟨hd.ne',fun _ => ht.ne'⟩

end CQL.ThreeArguments
