import Mathlib

/-!
# Lemma 1, part 1: solutions on a set of times (internal, TuriMath/poincare-bendixson-theorem#4)

`IsSolOn G y I` says `y' = G y` on the time set `I` (derivative within `I`).
Reversal, translation and gluing of solutions.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `y` solves `y' = G y` on the set of times `I` (derivative within `I`). -/
def IsSolOn (G : E → E) (y : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt y (G (y t)) I t

theorem IsSolOn.mono {G : E → E} {y : ℝ → E} {I J : Set ℝ} (h : IsSolOn G y I) (hJ : J ⊆ I) :
    IsSolOn G y J :=
  fun t ht => (h t (hJ ht)).mono hJ

theorem IsSolOn.continuousOn {G : E → E} {y : ℝ → E} {I : Set ℝ} (h : IsSolOn G y I) :
    ContinuousOn y I :=
  fun t ht => (h t ht).continuousWithinAt

/-- Time reversal. -/
theorem IsSolOn.neg {G : E → E} {y : ℝ → E} {I : Set ℝ} (h : IsSolOn G y I) :
    IsSolOn (fun z => -G z) (fun t => y (-t)) ((fun t => -t) ⁻¹' I) := by
  intro t ht
  have h1 := HasDerivWithinAt.scomp (h := fun t : ℝ => -t) (s := (fun t : ℝ => -t) ⁻¹' I) t
    (h (-t) ht) (hasDerivAt_neg t).hasDerivWithinAt (fun s hs => hs)
  simpa [Function.comp_def] using h1

/-- Translation in time. -/
theorem IsSolOn.shift {G : E → E} {y : ℝ → E} {I : Set ℝ} (h : IsSolOn G y I) (c : ℝ) :
    IsSolOn G (fun t => y (t - c)) ((fun t => t - c) ⁻¹' I) := by
  intro t ht
  have h1 := HasDerivWithinAt.scomp (h := fun t : ℝ => t - c) (s := (fun t : ℝ => t - c) ⁻¹' I) t
    (h (t - c) ht) ((hasDerivAt_id t).sub_const c).hasDerivWithinAt (fun s hs => hs)
  simpa [Function.comp_def] using h1

/-- Gluing two solutions on `[a,b]` and `[b,c]` that agree at `b`. -/
theorem IsSolOn.glue {G : E → E} {y u : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hy : IsSolOn G y (Icc a b)) (hu : IsSolOn G u (Icc b c)) (heq : y b = u b) :
    IsSolOn G (fun t => if t ≤ b then y t else u t) (Icc a c) := by
  intro t ht
  set w : ℝ → E := fun t => if t ≤ b then y t else u t with hw
  have hwy : ∀ s ∈ Icc a b, w s = y s := fun s hs => by simp [hw, hs.2]
  have hwu : ∀ s ∈ Icc b c, w s = u s := fun s hs => by
    by_cases h : s ≤ b
    · have : s = b := le_antisymm h hs.1
      subst this; simp [hw, heq]
    · simp [hw, h]
  have hL : ∀ t ∈ Icc a b, HasDerivWithinAt w (G (w t)) (Icc a b) t := fun t ht => by
    rw [hwy t ht]; exact (hy t ht).congr (fun s hs => hwy s hs) (hwy t ht)
  have hR : ∀ t ∈ Icc b c, HasDerivWithinAt w (G (w t)) (Icc b c) t := fun t ht => by
    rw [hwu t ht]; exact (hu t ht).congr (fun s hs => hwu s hs) (hwu t ht)
  rcases lt_trichotomy t b with h | h | h
  · refine (hL t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, h, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
  · subst h
    have := (hL t ⟨hab, le_rfl⟩).union (hR t ⟨le_rfl, hbc⟩)
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · refine (hR t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, h, fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩

/-- A solution on `[a,b]` has a right derivative at every `t ∈ [a,b)`. -/
theorem IsSolOn.hasDerivWithinAt_Ici {G : E → E} {y : ℝ → E} {a b t : ℝ}
    (h : IsSolOn G y (Icc a b)) (ht : t ∈ Ico a b) :
    HasDerivWithinAt y (G (y t)) (Ici t) t :=
  (h t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, ht.2, fun _ hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩)

end TuriMath.PoincareBendixson.Lemmas
