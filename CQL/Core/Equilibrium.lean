module

public import CQL.Core.Assessment
public import CQL.Core.ClosestLoss
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Valuation equilibria

Main text, lines 456–506, 553–581 (Definitions 1–2, PDF pp. 13–16).
Appendix B, lines 717–731 (equation B.3, p. 55), 1057–1075 (p. 60),
and 1239–1255 (Corollary B.7, p. 62).
-/

@[expose] public section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `s` is an available valuation maximizer in `ω`. -/
def Maximizes (H : MenuSupport S) (v : Valuation S) (ω : Menu H) (s : S) : Prop :=
  s ∈ ω.val ∧ ∀ r ∈ ω.val, v r ≤ v s

theorem loss_eq_zero_iff_maximizes (H : MenuSupport S) (v : Valuation S) (i : Incidence H) :
    loss H v i = 0 ↔ Maximizes H v i.1 i.2.val := by
  change menuMax H v i.1 - v i.2.val = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact ⟨i.2.property, (menuMax_le_iff H v i.1 _).1 h.le⟩
  · intro h
    exact le_antisymm ((menuMax_le_iff H v i.1 _).2 h.2) (le_menuMax H v i.1 i.2.property)

/-- Every class chosen with positive probability maximizes in its own row. -/
def Greedy (H : MenuSupport S) (v : Valuation S) (q : ChoiceProfile H) : Prop :=
  ∀ ω s, 0 < q.val ω s → Maximizes H v ω s

/-- Ordinary VE uses the balance equation on every class, including classes of zero mass. -/
def IsVE (T : ReducedTree S) (v : Valuation S) (q : ChoiceProfile T.support) : Prop :=
  Greedy T.support v q ∧ ∀ s, v s * selectionMass T q s = profileRewardMass T q s

/-- Valuations supported by a single feasible equilibrium profile. -/
def veSet (T : ReducedTree S) : Set (Valuation S) :=
  {v | ∃ q, IsVE T v q}

/-- Equation (B.3) requires payoff consistency precisely on the positive-mass classes. -/
theorem isVE_iff_greedy_and_positiveMass_consistency (T : ReducedTree S) (v : Valuation S)
    (q : ChoiceProfile T.support) : IsVE T v q ↔ Greedy T.support v q ∧
      ∀ s, 0 < selectionMass T q s → v s = profileRewardMass T q s / selectionMass T q s :=
  and_congr_right' (balance_iff_positiveMass_consistency T v q)

/-- Main Definition 1 specifies both the logit choice and its conditional payoff in every class. -/
def IsSVEPair (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (q : ChoiceProfile T.support) : Prop :=
  (∀ ω s, q.val ω s = logit β v ω.val s) ∧
    ∀ s, v s = profileRewardMass T q s / selectionMass T q s

/-- The equilibrium valuation is a fixed point of the finite-sensitivity assessment. -/
def IsSVE (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  v = assessment T β v

def sveSet (T : ReducedTree S) (β : Sensitivity) : Set (Valuation S) :=
  {v | IsSVE T β v}

theorem isSVEPair_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (q : ChoiceProfile T.support) :
    IsSVEPair T β v q ↔ q = logitProfile T.support β v ∧ IsSVE T β v := by
  constructor
  · rintro ⟨hl, hv⟩
    have hq : q = logitProfile T.support β v := Subtype.ext (funext fun ω => funext (hl ω))
    subst q
    exact ⟨rfl, funext hv⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨fun _ _ => rfl, fun s => congrFun hv s⟩

theorem isSVE_iff_existsUnique_pair (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    IsSVE T β v ↔ ∃! q : ChoiceProfile T.support, IsSVEPair T β v q := by
  constructor
  · intro hv
    exact ⟨logitProfile T.support β v, (isSVEPair_iff T β v _).2 ⟨rfl, hv⟩,
      fun q hq => ((isSVEPair_iff T β v q).1 hq).1⟩
  · rintro ⟨q, hq, _⟩
    exact ((isSVEPair_iff T β v q).1 hq).2

/-- Every equilibrium valuation belongs to the relative interior, including degenerate boxes. -/
theorem IsSVE.mem_intrinsicInterior {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) : v ∈ intrinsicInterior ℝ (payoffBox T) :=
  (show v = assessment T β v from hv).symm ▸ assessment_mem_intrinsicInterior T β v

/-- The fixed-point valuation set equals the payoff-box correspondence in Appendix B. -/
theorem mem_sveSet_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    v ∈ sveSet T β ↔ v ∈ payoffBox T ∧ v = assessment T β v := by
  change v = assessment T β v ↔ _
  exact ⟨fun h => ⟨h.symm ▸ assessment_mem_payoffBox T β v, h⟩, And.right⟩

open Filter
open scoped Topology

/-- Main text, line 506 (PDF pp. 13–14). The same tree is used at every sensitivity. -/
def IsLSVE (T : ReducedTree S) (v : Valuation S) : Prop :=
  ∃ (b : ℕ → Sensitivity) (u : ℕ → Valuation S),
    Tendsto b atTop atTop ∧ (∀ n, IsSVE T (b n) (u n)) ∧ Tendsto u atTop (𝓝 v)

/-- The limiting equilibrium correspondence at infinite sensitivity. -/
def lsveSet (T : ReducedTree S) : Set (Valuation S) := {v | IsLSVE T v}

/-- A divergent sensitivity witness can also be chosen strictly increasing (main line 512). -/
theorem isLSVE_iff_strictMono (T : ReducedTree S) (v : Valuation S) :
    IsLSVE T v ↔ ∃ (b : ℕ → Sensitivity) (u : ℕ → Valuation S), StrictMono b ∧
      Tendsto b atTop atTop ∧ (∀ n, IsSVE T (b n) (u n)) ∧ Tendsto u atTop (𝓝 v) := by
  constructor
  · rintro ⟨b, u, hb, hSVE, hu⟩
    obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop hb
    exact ⟨b ∘ φ, u ∘ φ, hmono, hb.comp hφ.tendsto_atTop, fun n => hSVE (φ n),
      hu.comp hφ.tendsto_atTop⟩
  · rintro ⟨b, u, _, hb, hSVE, hu⟩
    exact ⟨b, u, hb, hSVE, hu⟩

/-- Every supported menu has exactly one maximizing class. -/
def MenuWiseStrict (H : MenuSupport S) (v : Valuation S) : Prop :=
  ∀ ω, ∃! s, Maximizes H v ω s

/-- The selected class strictly outranks every other class in the same menu. -/
def IsStrictSelector (H : MenuSupport S) (v : Valuation S) (a : Selector H) : Prop :=
  ∀ ω r, r ∈ ω.val → r ≠ (a ω).val → v r < v (a ω).val

theorem IsStrictSelector.maximizes_iff {H : MenuSupport S} {v : Valuation S} {a : Selector H}
    (ha : IsStrictSelector H v a) (ω : Menu H) (s : S) :
    Maximizes H v ω s ↔ s = (a ω).val := by
  constructor
  · intro hs
    by_contra hne
    exact (not_lt_of_ge (hs.2 _ (a ω).property)) (ha ω s hs.1 hne)
  · rintro rfl
    refine ⟨(a ω).property, fun r hr => ?_⟩
    by_cases heq : r = (a ω).val
    · exact (congrArg v heq).le
    · exact (ha ω r hr heq).le

theorem IsStrictSelector.menuMax_eq {H : MenuSupport S} {v : Valuation S} {a : Selector H}
    (ha : IsStrictSelector H v a) (ω : Menu H) : menuMax H v ω = v (a ω).val :=
  le_antisymm ((menuMax_le_iff H v ω _).2 ((ha.maximizes_iff ω _).2 rfl).2)
    (le_menuMax H v ω (a ω).property)

/-- Among menus containing `s`, minimizing loss means minimizing the row winner's valuation. -/
theorem IsStrictSelector.mem_closestMenus_iff {T : ReducedTree S} {v : Valuation S}
    {a : Selector T.support} (ha : IsStrictSelector T.support v a) (s : S) (ω : Menu T.support) :
    ω ∈ closestMenus T v s ↔ s ∈ ω.val ∧
      ∀ ν : Menu T.support, s ∈ ν.val → v (a ω).val ≤ v (a ν).val := by
  simp [mem_closestMenus, loss, ha.menuMax_eq]

theorem menuWiseStrict_iff_exists_strictSelector (H : MenuSupport S) (v : Valuation S) :
    MenuWiseStrict H v ↔ ∃ a : Selector H, IsStrictSelector H v a := by
  constructor
  · intro h
    let a : Selector H := fun ω => ⟨(h ω).exists.choose, (h ω).exists.choose_spec.1⟩
    have hmax (ω : Menu H) : Maximizes H v ω (a ω).val := (h ω).exists.choose_spec
    refine ⟨a, fun ω r hr hne => lt_of_le_of_ne ((hmax ω).2 r hr) ?_⟩
    intro heq
    apply hne
    exact (h ω).unique ⟨hr, fun t ht => ((hmax ω).2 t ht).trans_eq heq.symm⟩ (hmax ω)
  · rintro ⟨a, ha⟩ ω
    exact ⟨(a ω).val, (ha.maximizes_iff ω _).2 rfl, fun s hs => (ha.maximizes_iff ω s).1 hs⟩

/-- Row normalization forces all mass onto the unique maximizing class. -/
theorem IsStrictSelector.greedy_iff {H : MenuSupport S} {v : Valuation S} {a : Selector H}
    (ha : IsStrictSelector H v a) (q : ChoiceProfile H) : Greedy H v q ↔ q = pureProfile a := by
  constructor
  · intro h
    apply Subtype.ext
    funext ω s
    have hzero (r : S) (hne : r ≠ (a ω).val) : q.val ω r = 0 :=
      le_antisymm (le_of_not_gt fun hpos => hne ((ha.maximizes_iff ω r).1 (h ω r hpos)))
        (q.nonneg ω r)
    rw [pureProfile_apply]
    split_ifs with hwin
    · subst s
      calc
        q.val ω (a ω).val = ∑ r ∈ ω.val, q.val ω r :=
          (Finset.sum_eq_single_of_mem _ (a ω).property (fun r _ hr => hzero r hr)).symm
        _ = 1 := q.sum_row ω
    · exact hzero s hwin
  · rintro rfl ω s hpos
    apply (ha.maximizes_iff ω s).2
    by_contra hne
    simp [hne] at hpos

/-- Labels chosen by the selector in at least one supported menu. -/
def WinningClasses {H : MenuSupport S} (a : Selector H) : Set S :=
  Set.range fun ω => (a ω).val

/-- Distinct winning labels are strictly ordered by their real valuations. -/
theorem winningClasses_injOn_iff {H : MenuSupport S} (a : Selector H) (v : Valuation S) :
    Set.InjOn v (WinningClasses a) ↔ ∀ s ∈ WinningClasses a, ∀ t ∈ WinningClasses a,
      s ≠ t → v s < v t ∨ v t < v s := by
  constructor
  · intro h s hs t ht hne
    exact lt_or_gt_of_ne fun heq => hne (h hs ht heq)
  · intro h s hs t ht heq
    by_contra hne
    exact (h s hs t ht hne).elim (fun hlt => hlt.ne heq) (fun hlt => hlt.ne heq.symm)

/-- Main Definition 2 orders the winning labels across menus. -/
def IsStrictVE (T : ReducedTree S) (v : Valuation S) : Prop :=
  ∃ a : Selector T.support, IsStrictSelector T.support v a ∧ IsVE T v (pureProfile a) ∧
    Set.InjOn v (WinningClasses a)

/-- At a menu-wise strict valuation the VE profile is forced by its row winners. -/
theorem isStrictVE_iff (T : ReducedTree S) (v : Valuation S) :
    IsStrictVE T v ↔ v ∈ veSet T ∧ ∃ a : Selector T.support,
      IsStrictSelector T.support v a ∧ Set.InjOn v (WinningClasses a) := by
  constructor
  · rintro ⟨a, ha, hve, hinj⟩
    exact ⟨⟨pureProfile a, hve⟩, a, ha, hinj⟩
  · rintro ⟨⟨q, hve⟩, a, ha, hinj⟩
    exact ⟨a, ha, (ha.greedy_iff q).1 hve.1 ▸ hve, hinj⟩

/-- The set of winner labels among the supported menus containing `s` (Lemma B.5). -/
def winningClassesFor {H : MenuSupport S} (a : Selector H) (s : S) : Finset S :=
  (menusFor H s).image fun ω => (a ω).val

@[simp] theorem mem_winningClassesFor {H : MenuSupport S} {a : Selector H} {s t : S} :
    t ∈ winningClassesFor a s ↔ ∃ ω : Menu H, s ∈ ω.val ∧ (a ω).val = t := by
  simp [winningClassesFor]

/-- In B.5 uniqueness concerns the least-valued winning label among menus containing `s`. -/
def HasUniqueClosestWinner (H : MenuSupport S) (v : Valuation S) (a : Selector H) : Prop :=
  ∀ s, ∃! t, t ∈ winningClassesFor a s ∧ ∀ r ∈ winningClassesFor a s, v t ≤ v r

/-- The coverage hypothesis of B.7 permits ties between winners of different menus. -/
def CoversClasses {H : MenuSupport S} (a : Selector H) : Prop :=
  ∀ s, ∃ ω, (a ω).val = s

end CQL
