import Mathlib
import Theorems.LienardTheorem.PB.Jordan.Proof

/-!
# Lemma 3, part 1: a Jordan curve made of an orbit arc and a section segment
(TuriMath/poincare-bendixson-theorem#6)

In standard coordinates (section `= {z | z.2 = 0}`), an arc `A : [t₁,t₂] → ℝ²` that is injective,
runs from `(s₁,0)` to `(s₂,0)` with `s₁ < s₂`, and misses the segment `[s₁,s₂] × {0}` in between,
closes up with the segment to a Jordan curve.  We use the Jordan curve theorem (our own
`TuriMath/jordan-curve-theorem`, copied under `Jordan/`) to get two open regions.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Topology

/-- The closed segment `[s₁,s₂] × {0}` of the section. -/
def segSet (s₁ s₂ : ℝ) : Set (ℝ × ℝ) := {z | z.2 = 0 ∧ s₁ ≤ z.1 ∧ z.1 ≤ s₂}

/-- One loop: first the arc, then the segment back. -/
noncomputable def loopMap (A : ℝ → ℝ × ℝ) (t₁ t₂ s₁ s₂ : ℝ) (τ : ℝ) : ℝ × ℝ :=
  if τ ≤ 1 / 2 then A (t₁ + 2 * τ * (t₂ - t₁)) else (s₂ + (2 * τ - 1) * (s₁ - s₂), 0)

theorem loopMap_le {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ τ : ℝ} (h : τ ≤ 1 / 2) :
    loopMap A t₁ t₂ s₁ s₂ τ = A (t₁ + 2 * τ * (t₂ - t₁)) := by
  simp only [loopMap, h, ite_true]

theorem loopMap_gt {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ τ : ℝ} (h : 1 / 2 < τ) :
    loopMap A t₁ t₂ s₁ s₂ τ = (s₂ + (2 * τ - 1) * (s₁ - s₂), 0) := by
  simp only [loopMap, not_le.2 h, ite_false]

theorem loopMap_half {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (h2 : A t₂ = (s₂, 0)) :
    loopMap A t₁ t₂ s₁ s₂ (1 / 2) = (s₂, 0) := by
  rw [loopMap_le le_rfl, show t₁ + 2 * (1 / 2 : ℝ) * (t₂ - t₁) = t₂ by ring, h2]

theorem loopMap_continuousOn {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (hlt : t₁ < t₂)
    (hA : ContinuousOn A (Icc t₁ t₂)) (h2 : A t₂ = (s₂, 0)) :
    ContinuousOn (loopMap A t₁ t₂ s₁ s₂) (Icc 0 1) := by
  have hs : ContinuousOn (loopMap A t₁ t₂ s₁ s₂) (Icc 0 (1 / 2)) := by
    have hc : ContinuousOn (fun τ : ℝ => A (t₁ + 2 * τ * (t₂ - t₁))) (Icc 0 (1 / 2)) := by
      refine hA.comp (by fun_prop) ?_
      intro τ hτ
      constructor <;> nlinarith [hτ.1, hτ.2]
    exact hc.congr fun τ hτ => loopMap_le hτ.2
  have ht : ContinuousOn (loopMap A t₁ t₂ s₁ s₂) (Icc (1 / 2) 1) := by
    have hc : ContinuousOn (fun τ : ℝ => (s₂ + (2 * τ - 1) * (s₁ - s₂), (0 : ℝ))) (Icc (1 / 2) 1) := by
      fun_prop
    refine hc.congr fun τ hτ => ?_
    rcases eq_or_lt_of_le hτ.1 with h | h
    · subst h
      rw [loopMap_half h2]; norm_num
    · exact loopMap_gt h
  have := hs.union_of_isClosed ht isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem loopMap_zero_eq_one {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (h1 : A t₁ = (s₁, 0)) :
    loopMap A t₁ t₂ s₁ s₂ 0 = loopMap A t₁ t₂ s₁ s₂ 1 := by
  rw [loopMap_le (by norm_num), loopMap_gt (by norm_num)]
  simp [h1]; ring

theorem loopMap_injOn {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (hlt : t₁ < t₂) (hs : s₁ < s₂)
    (hinj : InjOn A (Icc t₁ t₂)) (h1 : A t₁ = (s₁, 0)) (h2 : A t₂ = (s₂, 0))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, A t ∉ segSet s₁ s₂) :
    InjOn (loopMap A t₁ t₂ s₁ s₂) (Ico 0 1) := by
  have hΔ : 0 < t₂ - t₁ := sub_pos.2 hlt
  -- an arc point equal to a segment point `(s₂ + λ (s₁ - s₂), 0)` with `0 < λ < 1` is impossible
  have mixed : ∀ τ τ' : ℝ, τ ∈ Icc (0 : ℝ) (1 / 2) → τ' ∈ Ioo (1 / 2 : ℝ) 1 →
      A (t₁ + 2 * τ * (t₂ - t₁)) ≠ (s₂ + (2 * τ' - 1) * (s₁ - s₂), 0) := by
    intro τ τ' hτ hτ' h
    have hmem : t₁ + 2 * τ * (t₂ - t₁) ∈ Icc t₁ t₂ := by
      constructor <;> nlinarith [hτ.1, hτ.2]
    have hp1 : 0 < 2 * τ' - 1 := by linarith [hτ'.1]
    have hp2 : 0 < 2 - 2 * τ' := by linarith [hτ'.2]
    have hc1 : s₂ + (2 * τ' - 1) * (s₁ - s₂) ≤ s₂ := by nlinarith [mul_pos hp1 (sub_pos.2 hs)]
    have hc2 : s₁ ≤ s₂ + (2 * τ' - 1) * (s₁ - s₂) := by nlinarith [mul_pos hp1 (sub_pos.2 hs)]
    rcases eq_or_lt_of_le hmem.1 with he | he
    · rw [← he, h1] at h
      have := (Prod.ext_iff.1 h).1
      simp only at this
      nlinarith [mul_pos hp2 (sub_pos.2 hs)]
    rcases eq_or_lt_of_le hmem.2 with he' | he'
    · rw [he', h2] at h
      have := (Prod.ext_iff.1 h).1
      simp only at this
      nlinarith [mul_pos hp1 (sub_pos.2 hs)]
    refine hmiss _ ⟨he, he'⟩ ?_
    rw [h]
    exact ⟨rfl, hc2, hc1⟩
  intro τ hτ τ' hτ' h
  rcases le_or_gt τ (1 / 2) with a | a <;> rcases le_or_gt τ' (1 / 2) with b | b
  · rw [loopMap_le a, loopMap_le b] at h
    have := hinj ⟨by nlinarith [hτ.1], by nlinarith [hτ.1]⟩ ⟨by nlinarith [hτ'.1], by nlinarith [hτ'.1]⟩ h
    nlinarith
  · rw [loopMap_le a, loopMap_gt b] at h
    exact absurd h (mixed τ τ' ⟨hτ.1, a⟩ ⟨b, hτ'.2⟩)
  · rw [loopMap_gt a, loopMap_le b] at h
    exact absurd h.symm (mixed τ' τ ⟨hτ'.1, b⟩ ⟨a, hτ.2⟩)
  · rw [loopMap_gt a, loopMap_gt b] at h
    have := (Prod.ext_iff.1 h).1
    simp only at this
    have h3 : (2 * τ - 1 - (2 * τ' - 1)) * (s₁ - s₂) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith

theorem range_loop {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (hlt : t₁ < t₂) (hs : s₁ < s₂)
    (h1 : A t₁ = (s₁, 0)) (h2 : A t₂ = (s₂, 0)) :
    range (loopMap A t₁ t₂ s₁ s₂ ∘ Int.fract) = A '' Icc t₁ t₂ ∪ segSet s₁ s₂ := by
  have hΔ : 0 < t₂ - t₁ := sub_pos.2 hlt
  have hr : range (loopMap A t₁ t₂ s₁ s₂ ∘ Int.fract) = loopMap A t₁ t₂ s₁ s₂ '' Ico 0 1 := by
    ext z
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨Int.fract τ, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, by simp [Int.fract_eq_self.2 hτ]⟩
  rw [hr]
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ (1 / 2) with a | a
    · left
      rw [loopMap_le a]
      exact ⟨_, ⟨by nlinarith [hτ.1], by nlinarith [hτ.1]⟩, rfl⟩
    · right
      rw [loopMap_gt a]
      refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> nlinarith [hτ.2]
  · rintro (⟨t, ht, rfl⟩ | ⟨hz2, hz1, hz3⟩)
    · refine ⟨(t - t₁) / (2 * (t₂ - t₁)), ⟨by apply div_nonneg <;> linarith [ht.1], ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith [ht.2]
      · rw [loopMap_le]
        · congr 1; field_simp; ring
        · rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
    · -- point `(z.1, 0)` on the segment, at `τ = 1/2 + (s₂ - z.1) / (2 (s₂ - s₁))`
      have hD : 0 < s₂ - s₁ := sub_pos.2 hs
      by_cases hz : z.1 = s₂
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [loopMap_half h2]; ext <;> simp [hz, hz2]
      by_cases hz' : z.1 = s₁
      · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [loopMap_le (by norm_num)]
        have : t₁ + 2 * 0 * (t₂ - t₁) = t₁ := by ring
        rw [this, h1]; ext <;> simp [hz', hz2]
      have hlt' : z.1 < s₂ := lt_of_le_of_ne hz3 hz
      have hgt' : s₁ < z.1 := lt_of_le_of_ne hz1 (Ne.symm hz')
      have hp : 0 < (s₂ - z.1) / (2 * (s₂ - s₁)) := by apply div_pos <;> linarith
      refine ⟨1 / 2 + (s₂ - z.1) / (2 * (s₂ - s₁)), ⟨by positivity, ?_⟩, ?_⟩
      · have : (s₂ - z.1) / (2 * (s₂ - s₁)) < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · rw [loopMap_gt (by linarith)]
        ext
        · simp only; field_simp; ring
        · simp [hz2]

/-- **Jordan regions of arc + segment.** Two disjoint open sets cover the complement of
`C = A([t₁,t₂]) ∪ [s₁,s₂]×{0}`, and every neighbourhood of every point of `C` meets both. -/
theorem jordan_arc_seg {A : ℝ → ℝ × ℝ} {t₁ t₂ s₁ s₂ : ℝ} (hlt : t₁ < t₂) (hs : s₁ < s₂)
    (hA : ContinuousOn A (Icc t₁ t₂)) (hinj : InjOn A (Icc t₁ t₂))
    (h1 : A t₁ = (s₁, 0)) (h2 : A t₂ = (s₂, 0))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, A t ∉ segSet s₁ s₂) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      U ∪ V = (A '' Icc t₁ t₂ ∪ segSet s₁ s₂)ᶜ ∧
      ∀ q ∈ A '' Icc t₁ t₂ ∪ segSet s₁ s₂, ∀ N ∈ 𝓝 q, (N ∩ U).Nonempty ∧ (N ∩ V).Nonempty := by
  have hc : Continuous (loopMap A t₁ t₂ s₁ s₂ ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (loopMap_continuousOn hlt hA h2) (loopMap_zero_eq_one h1)
  have hp : Function.Periodic (loopMap A t₁ t₂ s₁ s₂ ∘ Int.fract) 1 := fun τ => by
    simp [Int.fract_add_one]
  have hi : InjOn (loopMap A t₁ t₂ s₁ s₂ ∘ Int.fract) (Ico 0 1) := by
    intro a ha b hb hab
    refine loopMap_injOn hlt hs hinj h1 h2 hmiss ha hb ?_
    simpa [Function.comp, Int.fract_eq_self.2 ha, Int.fract_eq_self.2 hb] using hab
  obtain ⟨U, V, hU, hV, -, -, hd, hUV, -, -, -, hfU, hfV, -⟩ :=
    TuriMath.JordanCurveTheorem.statementB _ hc hp hi
  rw [range_loop hlt hs h1 h2] at hUV hfU hfV
  refine ⟨U, V, hU, hV, hd, ?_, ?_⟩
  · exact hUV
  · intro q hq N hN
    exact ⟨mem_closure_iff_nhds.1 (frontier_subset_closure (hfU ▸ hq)) N hN,
      mem_closure_iff_nhds.1 (frontier_subset_closure (hfV ▸ hq)) N hN⟩

end TuriMath.PoincareBendixson.Lemmas
