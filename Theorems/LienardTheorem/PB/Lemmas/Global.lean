import Mathlib
import Theorems.LienardTheorem.PB.Lemmas.Sol

/-!
# Lemma 1, part 4: extension to a global solution (TuriMath/poincare-bendixson-theorem#4)

Abstract extension: if through every point of a set `Ω` there is a local solution of uniform
length staying in `Ω`, and solutions in `Ω` are unique, then through every point of `Ω` there is a
solution on `[0, ∞)` staying in `Ω`. Two-sided version for a full solution.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem preimage_sub_Icc (a b c : ℝ) : (fun t : ℝ => t - c) ⁻¹' Icc a b = Icc (a + c) (b + c) := by
  ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Extension to `[0, ∞)`. -/
theorem exists_forward_global {G : E → E} {Ω : Set E}
    (hloc : ∃ ε > 0, ∀ p ∈ Ω, ∃ y : ℝ → E, y 0 = p ∧ IsSolOn G y (Icc 0 ε) ∧
      ∀ t ∈ Icc 0 ε, y t ∈ Ω)
    (huniq : ∀ (T : ℝ) (y z : ℝ → E), IsSolOn G y (Icc 0 T) → IsSolOn G z (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t ∈ Ω) → y 0 = z 0 → EqOn y z (Icc 0 T))
    {q : E} (hq : q ∈ Ω) :
    ∃ Y : ℝ → E, Y 0 = q ∧ IsSolOn G Y (Ici 0) ∧ ∀ t, 0 ≤ t → Y t ∈ Ω := by
  obtain ⟨ε, hε, hloc⟩ := hloc
  let Good : ℝ → Prop := fun T => ∃ y : ℝ → E, y 0 = q ∧ IsSolOn G y (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, y t ∈ Ω
  have hstep : ∀ n : ℕ, Good ((n + 1) * ε) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy0, hy, hyΩ⟩ := hloc q hq
      exact ⟨y, hy0, by simpa using hy, by simpa using hyΩ⟩
    | succ n ih =>
      obtain ⟨y, hy0, hy, hyΩ⟩ := ih
      set T := ((n : ℝ) + 1) * ε with hT
      have hT0 : 0 ≤ T := by positivity
      obtain ⟨u, hu0, hu, huΩ⟩ := hloc (y T) (hyΩ T ⟨hT0, le_rfl⟩)
      have hu' : IsSolOn G (fun t => u (t - T)) (Icc T (T + ε)) := by
        have := hu.shift T
        rwa [preimage_sub_Icc, zero_add, add_comm ε T] at this
      have hglue := IsSolOn.glue hT0 (by linarith : T ≤ T + ε) hy hu' (by simp [hu0])
      refine ⟨fun t => if t ≤ T then y t else u (t - T), ?_, ?_, ?_⟩
      · simp [hT0, hy0]
      · have e : ((((n + 1 : ℕ) : ℝ) + 1) * ε) = T + ε := by rw [hT]; push_cast; ring
        rw [e]; exact hglue
      · intro t ht
        have e : ((((n + 1 : ℕ) : ℝ) + 1) * ε) = T + ε := by rw [hT]; push_cast; ring
        rw [e] at ht
        by_cases h : t ≤ T
        · simp only [h, ite_true]; exact hyΩ t ⟨ht.1, h⟩
        · simp only [h, ite_false]
          exact huΩ _ ⟨by linarith, by linarith [ht.2]⟩
  have hgood : ∀ T : ℝ, Good (max T 0) := by
    intro T
    obtain ⟨n, hn⟩ := exists_nat_ge (max T 0 / ε)
    obtain ⟨y, hy0, hy, hyΩ⟩ := hstep n
    have : max T 0 ≤ (n + 1) * ε := by
      have := (div_le_iff₀ hε).1 hn
      nlinarith
    exact ⟨y, hy0, hy.mono (Icc_subset_Icc_right this), fun t ht => hyΩ t ⟨ht.1, ht.2.trans this⟩⟩
  choose Ys hYs0 hYs hYsΩ using hgood
  -- consistency
  have hcons : ∀ N M t : ℝ, 0 ≤ t → t ≤ N → t ≤ M → Ys N t = Ys M t := by
    intro N M t ht hN hM
    have hN' : t ≤ max N 0 := hN.trans (le_max_left _ _)
    have hM' : t ≤ max M 0 := hM.trans (le_max_left _ _)
    have := huniq t (Ys N) (Ys M)
      ((hYs N).mono (Icc_subset_Icc_right hN')) ((hYs M).mono (Icc_subset_Icc_right hM'))
      (fun s hs => hYsΩ N s ⟨hs.1, hs.2.trans hN'⟩) (by rw [hYs0, hYs0])
    exact this ⟨ht, le_rfl⟩
  refine ⟨fun t => Ys t t, ?_, ?_, ?_⟩
  · show Ys 0 0 = q
    exact hYs0 0
  · intro t ht
    have ht0 : 0 ≤ t := ht
    have hmax : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
    have hd := (hYs (t + 1)) t ⟨ht0, by rw [hmax]; linarith⟩
    rw [hmax] at hd
    have hd2 : HasDerivWithinAt (Ys (t + 1)) (G (Ys (t + 1) t)) (Ici 0) t :=
      hd.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t,
        fun s hs => ⟨hs.2, hs.1.le⟩⟩)
    have h1 : ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Iio (t + 1) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))
    have heq : Ys (t + 1) =ᶠ[𝓝[Ici 0] t] (fun s => Ys s s) := by
      filter_upwards [h1, self_mem_nhdsWithin] with s h1 h2
      exact (hcons s (t + 1) s h2 le_rfl h1.le).symm
    have hc := hcons t (t + 1) t ht0 le_rfl (by linarith)
    have := hd2.congr_of_eventuallyEq heq.symm hc
    exact this.congr_deriv (by simp only [hc])
  · intro t ht
    have := hYsΩ t t ⟨ht, by rw [max_eq_left ht]⟩
    exact this

/-- Gluing a solution on `[0,∞)` and one of the reversed field on `[0,∞)` to a full solution. -/
theorem exists_full_global {F : E → E} {Ω : Set E}
    (hlocP : ∃ ε > 0, ∀ p ∈ Ω, ∃ y : ℝ → E, y 0 = p ∧ IsSolOn F y (Icc 0 ε) ∧
      ∀ t ∈ Icc 0 ε, y t ∈ Ω)
    (huniqP : ∀ (T : ℝ) (y z : ℝ → E), IsSolOn F y (Icc 0 T) → IsSolOn F z (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t ∈ Ω) → y 0 = z 0 → EqOn y z (Icc 0 T))
    (hlocN : ∃ ε > 0, ∀ p ∈ Ω, ∃ y : ℝ → E, y 0 = p ∧ IsSolOn (fun z => -F z) y (Icc 0 ε) ∧
      ∀ t ∈ Icc 0 ε, y t ∈ Ω)
    (huniqN : ∀ (T : ℝ) (y z : ℝ → E), IsSolOn (fun z => -F z) y (Icc 0 T) →
      IsSolOn (fun z => -F z) z (Icc 0 T) →
      (∀ t ∈ Icc 0 T, y t ∈ Ω) → y 0 = z 0 → EqOn y z (Icc 0 T))
    {q : E} (hq : q ∈ Ω) :
    ∃ γ : ℝ → E, γ 0 = q ∧ (∀ t, γ t ∈ Ω) ∧ ∀ t, HasDerivAt γ (F (γ t)) t := by
  obtain ⟨Yp, hYp0, hYp, hYpΩ⟩ := exists_forward_global hlocP huniqP hq
  obtain ⟨Yn, hYn0, hYn, hYnΩ⟩ := exists_forward_global hlocN huniqN hq
  have hYn' : IsSolOn F (fun t => Yn (-t)) (Iic 0) := by
    have := hYn.neg
    have e : (fun t : ℝ => -t) ⁻¹' Ici (0 : ℝ) = Iic 0 := by
      ext t; simp
    rw [e] at this
    simpa using this
  set γ : ℝ → E := fun t => if 0 ≤ t then Yp t else Yn (-t) with hγ
  have hγP : ∀ t, 0 ≤ t → γ t = Yp t := fun t ht => by simp [hγ, ht]
  have hγN : ∀ t, t ≤ 0 → γ t = Yn (-t) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · subst h; simp [hγ, hYp0, hYn0]
    · simp [hγ, not_le.2 h]
  have hsP : IsSolOn F γ (Ici 0) := fun t ht => by
    have := hYp t ht
    rw [← hγP t ht] at this
    exact this.congr (fun s hs => hγP s hs) (hγP t ht)
  have hsN : IsSolOn F γ (Iic 0) := fun t ht => by
    have := (hYn' t ht).congr (f₁ := γ) (fun s hs => hγN s hs) (hγN t ht)
    exact this.congr_deriv (by rw [hγN t ht])
  refine ⟨γ, by simp [hγ, hYp0], fun t => ?_, fun t => ?_⟩
  · by_cases h : 0 ≤ t
    · rw [hγP t h]; exact hYpΩ t h
    · rw [hγN t (not_le.1 h).le]; exact hYnΩ _ (by linarith [not_le.1 h])
  · rcases lt_trichotomy t 0 with h | h | h
    · exact (hsN t h.le).hasDerivAt (Iic_mem_nhds h)
    · subst h
      have := (hsP 0 (mem_Ici.2 le_rfl)).union (hsN 0 (mem_Iic.2 le_rfl))
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at this
      exact this
    · exact (hsP t h.le).hasDerivAt (Ici_mem_nhds h)

end TuriMath.PoincareBendixson.Lemmas
