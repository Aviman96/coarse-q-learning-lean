module

public import CQL.Embedding.Calendar

/-!
# Disintegration over successive retained dates

Partition both the retained-event probability and its conditional
integral by the unique actual date of the current retained observation.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
namespace CQL.Embedding.Calendar
open Probability

variable {A E Ω : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace E] [Nonempty E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → A} {f : A → Option E}

theorem partition (hm : ∀ t, Measurable (X t))
    (hinf : ∀ᵐ x ∂P, Tendsto (fun t => before f X t x) atTop atTop)
    {n : ℕ} {H : Set Ω} (hH : MeasurableSet[historyInfo (retained f X) n] H)
    (i : E) (g : Ω → ℝ≥0∞)
    (hs : ∀ t, let B := H ∩ before f X t ⁻¹' {n}
      P (B ∩ {x | f (X t x) = some i}) =
        ∫⁻ x in B ∩ {x | (f (X t x)).isSome}, g x ∂P) :
    P (H ∩ retained f X n ⁻¹' {i}) = ∫⁻ x in H, g x ∂P := by
  let L (t : ℕ) := (H ∩ before f X t ⁻¹' {n}) ∩ {x | f (X t x) = some i}
  let R (t : ℕ) := (H ∩ before f X t ⁻¹' {n}) ∩ {x | (f (X t x)).isSome}
  have mb (t : ℕ) : MeasurableSet (H ∩ before f X t ⁻¹' {n}) :=
    (measurable_past hm t).comap_le _ (history_trace f X hH t)
  have ml (t : ℕ) : MeasurableSet (L t) :=
    (mb t).inter (hm t (show MeasurableSet {a | f a = some i} from MeasurableSet.of_discrete))
  have mr (t : ℕ) : MeasurableSet (R t) :=
    (mb t).inter (hm t (show MeasurableSet {a | (f a).isSome} from MeasurableSet.of_discrete))
  have sub (t : ℕ) : L t ⊆ R t := by
    rintro x ⟨hb,hi⟩
    exact ⟨hb, by simp [show f (X t x) = some i from hi]⟩
  have hr {x : Ω} {t : ℕ} (ht : x ∈ R t) : Hit f (fun u => X u x) n t := ⟨ht.1.2, ht.2⟩
  have dr : Pairwise (fun i j => Disjoint (R i) (R j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h ((hr hi).unique (hr hj))
  have dl : Pairwise (fun i j => Disjoint (L i) (L j)) :=
    fun a b h => (dr h).mono (sub a) (sub b)
  have el : H ∩ retained f X n ⁻¹' {i} =ᵐ[P] ⋃ t, L t := by
    filter_upwards [hinf] with x hx
    constructor
    · rintro ⟨h,hi⟩
      have hh := hit_date (f := f) (x := fun u => X u x) hx n
      refine mem_iUnion.mpr ⟨_, ⟨h,hh.1⟩, ?_⟩
      have hsome := hh.2
      change retained f X n x = i at hi
      unfold retained read at hi
      cases he : f (X (date f (fun u => X u x) n) x) with
      | none => simp [he] at hsome
      | some a => simpa [he] using congrArg some hi
    · intro h
      obtain ⟨t,ht⟩ := mem_iUnion.mp h
      have hc : before f X t x = n := ht.1.2
      refine ⟨ht.1.1, ?_⟩
      change retained f X n x = i
      rw [← hc]
      exact read_current ht.2
  have er : H =ᵐ[P] ⋃ t, R t := by
    filter_upwards [hinf] with x hx
    constructor
    · intro h
      have hh := hit_date (f := f) (x := fun u => X u x) hx n
      exact mem_iUnion.mpr ⟨_, ⟨h,hh.1⟩, hh.2⟩
    · intro h
      obtain ⟨_,ht⟩ := mem_iUnion.mp h
      exact ht.1.1
  rw [measure_congr el, measure_iUnion dl ml, Measure.restrict_congr_set er, lintegral_iUnion mr dr]
  exact tsum_congr hs

end CQL.Embedding.Calendar
