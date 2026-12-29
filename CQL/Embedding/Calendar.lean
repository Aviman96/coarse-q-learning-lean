module

public import CQL.Probability.ObservedInformation
public import CQL.Math.WindowTracking
public import CQL.Welfare.Accumulation

/-!
# Successive observations on retained dates

December 24, lines 5555–5561. An event in the history of the first n
retained observations, restricted to paths with n such observations
before date t, belongs to the original history before t. This permits
conditioning before the current draw even at a random retained date.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace CQL.Embedding.Calendar
open Probability

variable {A E Ω : Type*} (f : A → Option E) (x : ℕ → A)

def count (t : ℕ) := ∑ u ∈ Finset.range t, if (f (x u)).isSome then 1 else (0 : ℕ)

@[simp] theorem count_zero : count f x 0 = 0 := by simp [count]

theorem count_succ (t : ℕ) :
    count f x (t+1) = count f x t + if (f (x t)).isSome then 1 else 0 :=
  Finset.sum_range_succ _ _

theorem monotone_count : Monotone (count f x) :=
  monotone_nat_of_le_succ fun t => by rw [count_succ]; exact Nat.le_add_right _ _

def Hit (n t : ℕ) : Prop := count f x t = n ∧ (f (x t)).isSome

variable {f x} {n t u : ℕ}

theorem Hit.after (h : Hit f x n t) (htu : t < u) : n < count f x u := by
  have he := monotone_count f x (show t+1 ≤ u from htu)
  rw [count_succ, h.1, ite_eq_left h.2] at he
  exact he

theorem Hit.unique (h : Hit f x n t) (h' : Hit f x n u) : t = u := by
  rcases lt_trichotomy t u with hlt | he | hgt
  · exact ((h.after hlt).ne h'.1.symm).elim
  · exact he
  · exact ((h'.after hgt).ne h.1.symm).elim

theorem exists_hit (h : n < count f x t) : ∃ u < t, Hit f x n u := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    by_cases hn : n < count f x t
    · obtain ⟨u,hu,hh⟩ := ih hn
      exact ⟨u,by omega,hh⟩
    rw [count_succ] at h
    split at h
    · exact ⟨t,by omega,by omega,by assumption⟩
    · omega

def date (f : A → Option E) (x : ℕ → A) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ t, Hit f x n t then h.choose else 0

theorem Hit.date_eq (h : Hit f x n t) : date f x n = t := by
  have he : ∃ u, Hit f x n u := ⟨t,h⟩
  rw [date, dite_eq_left he]
  exact Hit.unique he.choose_spec h

theorem hit_date (h : Tendsto (count f x) atTop atTop) (n : ℕ) :
    Hit f x n (date f x n) := by
  obtain ⟨t,ht⟩ := (h.eventually (eventually_gt_atTop n)).exists
  obtain ⟨u,_,hu⟩ := exists_hit ht
  rwa [hu.date_eq]

theorem strict_date (h : Tendsto (count f x) atTop atTop) : StrictMono (date f x) := by
  intro i j hij
  by_contra! hji
  exact hij.not_ge ((hit_date h j).1.symm.trans_le
    ((monotone_count f x hji).trans_eq (hit_date h i).1))

theorem limits_count {B : Type*} [MetricSpace B] (h : Tendsto (count f x) atTop atTop)
    (z : ℕ → B) : subsequentialLimits (z ∘ count f x) = subsequentialLimits z := by
  ext q
  constructor
  · rintro ⟨u,hu,hq⟩
    exact mem_subsequentialLimits_iff_mapClusterPt.mpr
      (hq.mapClusterPt.of_comp (h.comp hu.tendsto_atTop))
  · rintro ⟨u,hu,hq⟩
    refine ⟨date f x ∘ u, (strict_date h).comp hu, hq.congr' ?_⟩
    exact .of_forall fun i => congrArg z (hit_date h (u i)).1.symm

variable [Nonempty E]

def read (f : A → Option E) (x : ℕ → A) (n : ℕ) : E :=
  (f (x (date f x n))).getD (Classical.arbitrary E)

theorem read_current {i : E} (h : f (x t) = some i) :
    read f x (count f x t) = i := by
  have hh : Hit f x (count f x t) t := ⟨rfl,by simp [h]⟩
  rw [read, hh.date_eq, h]
  rfl

omit [Nonempty E] in
theorem count_congr {y : ℕ → A} (hxy : ∀ i < t, x i = y i) : count f x t = count f y t :=
  Finset.sum_congr rfl fun i hi => by rw [hxy i (Finset.mem_range.mp hi)]

theorem read_congr {y : ℕ → A} (hxy : ∀ i < t, x i = y i) (hn : n < count f x t) :
    read f x n = read f y n := by
  obtain ⟨u,hu,h⟩ := exists_hit hn
  have h' : Hit f y n u :=
    ⟨(count_congr (f := f) fun i hi => hxy i (hi.trans hu)).symm.trans h.1,
      by rw [← hxy u hu]; exact h.2⟩
  rw [read, read, h.date_eq, h'.date_eq, hxy u hu]

variable (f) (X : ℕ → Ω → A)

def before (t : ℕ) (x : Ω) : ℕ := count f (fun u => X u x) t
def retained (n : ℕ) (x : Ω) : E := read f (fun u => X u x) n

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace E] [mΩ : MeasurableSpace Ω]

omit mΩ in
private theorem saturated {H : Set Ω} (hs : ∀ x y, (∀ i < t, X i x = X i y) → x ∈ H → y ∈ H) :
    MeasurableSet[historyInfo X t] H := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨past X t '' H, MeasurableSet.of_discrete, ?_⟩
  ext y
  exact ⟨fun ⟨x,hx,he⟩ => hs x y (fun i hi => congrFun he ⟨i,hi⟩) hx,
    fun hy => ⟨y,hy,rfl⟩⟩

omit mΩ [Nonempty E] [MeasurableSpace E] in
theorem before_measurable (t : ℕ) : Measurable[historyInfo X t] (before f X t) := by
  let : MeasurableSpace Ω := historyInfo X t
  apply measurable_to_countable'
  intro n
  apply saturated
  exact fun _ _ he hn => (count_congr (f := f) he).symm.trans hn

omit mΩ in
theorem history_trace {H : Set Ω} (hH : MeasurableSet[historyInfo (retained f X) n] H)
    (t : ℕ) : MeasurableSet[historyInfo X t] (H ∩ before f X t ⁻¹' {n}) := by
  obtain ⟨U,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hH
  apply saturated
  intro x y he hx
  have hn : before f X t x = n := hx.2
  have hp : past (retained f X) n x = past (retained f X) n y :=
    funext fun i => read_congr he (i.isLt.trans_eq hn.symm)
  exact ⟨show past (retained f X) n y ∈ U from hp ▸ (show past (retained f X) n x ∈ U from hx.1),
    (count_congr (f := f) he).symm.trans hn⟩

variable {X}
omit [Nonempty E] [MeasurableSpace E] in
theorem hit_measurable (hm : ∀ t, Measurable (X t)) (n t : ℕ) :
    MeasurableSet {x | Hit f (fun u => X u x) n t} := by
  have hc := (before_measurable f X t).mono (measurable_past hm t).comap_le le_rfl
  exact (hc (measurableSet_singleton n)).inter
    (hm t (show MeasurableSet {a | (f a).isSome} from MeasurableSet.of_discrete))

theorem retained_measurable (hm : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable (retained f X n) := by
  let d := fun x => date f (fun t => X t x) n
  have hd : Measurable d := by
    apply measurable_to_countable'
    intro t
    let H := fun u => {x | Hit f (fun j => X j x) n u}
    have he : d ⁻¹' {t} = H t ∪ ((⋃ u, H u)ᶜ ∩ {x | (0 : ℕ) = t}) := by
      ext x
      by_cases h : ∃ u, Hit f (fun j => X j x) n u
      · obtain ⟨u,hu⟩ := h
        have hx : x ∈ ⋃ i, H i := mem_iUnion.mpr ⟨u,hu⟩
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
          hx, not_true_eq_false, false_and, or_false]
        exact ⟨fun hdt => by rw [← hdt, show d x = u from hu.date_eq]; exact hu,
          fun ht => Hit.date_eq ht⟩
      · simp [d, H, date, not_exists.mp h]
    rw [he]
    exact (hit_measurable f hm n t).union
      ((MeasurableSet.iUnion (hit_measurable f hm n)).compl.inter
        (by by_cases h : (0 : ℕ) = t <;> simp [h]))
  have hX : Measurable fun x => X (d x) x :=
    (measurable_from_prod_countable_left (f := fun q : Ω × ℕ => X q.2 q.1) hm).comp
      (measurable_id.prodMk hd)
  exact (Measurable.of_discrete (f := fun a => (f a).getD (Classical.arbitrary E))).comp hX

end CQL.Embedding.Calendar
