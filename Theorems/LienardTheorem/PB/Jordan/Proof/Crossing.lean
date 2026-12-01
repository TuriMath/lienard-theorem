import Theorems.LienardTheorem.PB.Jordan.Proof.Log

/-!
# Crossing paths in a rectangle (proof of the Jordan curve theorem, part 2)

`crossing`: in the rectangle `[-α, α] × [-β, β]`, a path from the left side to the right side
meets every path from the top side to the bottom side. (Equivalently, the 2-dimensional
Poincaré–Miranda theorem.) Proof: otherwise `f s - g t` has a continuous argument `θ` on the
square; on each edge `θ` is trapped in one quarter-turn-wide band, and the four bands at the
corners cannot close up.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Real

/-- If `cos x ≥ 0` then `x` is within `π/2` of a multiple of `2π`. -/
lemma exists_int_of_cos_nonneg {x : ℝ} (hx : 0 ≤ cos x) :
    ∃ k : ℤ, -(π / 2) + 2 * π * k ≤ x ∧ x ≤ π / 2 + 2 * π * k := by
  set k := ⌊(x + π) / (2 * π)⌋
  have hpi := pi_pos
  have h1 : (k : ℝ) ≤ (x + π) / (2 * π) := Int.floor_le _
  have h2 : (x + π) / (2 * π) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨k, ?_, ?_⟩
  · by_contra h
    push Not at h
    have : cos (x - k * (2 * π)) < 0 := by
      rw [← cos_neg]
      apply cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith
    rw [cos_sub_int_mul_two_pi] at this
    linarith
  · by_contra h
    push Not at h
    have : cos (x - k * (2 * π)) < 0 := by
      apply cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith
    rw [cos_sub_int_mul_two_pi] at this
    linarith

/-- A continuous `φ` with `cos (φ t - c) ≥ 0` on `[0,1]` stays in one band
`[c - π/2, c + π/2] + 2πk`. -/
lemma trap {φ : ℝ → ℝ} (hφ : Continuous φ) (c : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ cos (φ t - c)) :
    ∃ k : ℤ, ∀ t ∈ Icc (0 : ℝ) 1,
      c - π / 2 + 2 * π * k ≤ φ t ∧ φ t ≤ c + π / 2 + 2 * π * k := by
  have hpi := pi_pos
  obtain ⟨k, hk1, hk2⟩ := exists_int_of_cos_nonneg (h 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨k, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    set w := max (φ t) (c - π + 2 * π * k)
    obtain ⟨t', ht', hw⟩ : w ∈ φ '' Icc 0 t :=
      intermediate_value_Icc' ht.1 hφ.continuousOn
        ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    have hneg : cos (w - c - k * (2 * π)) < 0 := by
      rw [← cos_neg]
      apply cos_neg_of_pi_div_two_lt_of_lt
      · have := max_lt hlt (show c - π + 2 * π * k < c - π / 2 + 2 * π * k by linarith)
        linarith
      · linarith [le_max_right (φ t) (c - π + 2 * π * k)]
    rw [cos_sub_int_mul_two_pi] at hneg
    have := h t' ⟨ht'.1, ht'.2.trans ht.2⟩
    rw [hw] at this
    linarith
  · by_contra hlt
    push Not at hlt
    set w := min (φ t) (c + π + 2 * π * k)
    obtain ⟨t', ht', hw⟩ : w ∈ φ '' Icc 0 t :=
      intermediate_value_Icc ht.1 hφ.continuousOn
        ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
    have hneg : cos (w - c - k * (2 * π)) < 0 := by
      apply cos_neg_of_pi_div_two_lt_of_lt
      · have := lt_min hlt (show c + π / 2 + 2 * π * k < c + π + 2 * π * k by linarith)
        linarith
      · linarith [min_le_right (φ t) (c + π + 2 * π * k)]
    rw [cos_sub_int_mul_two_pi] at hneg
    have := h t' ⟨ht'.1, ht'.2.trans ht.2⟩
    rw [hw] at this
    linarith

lemma int_lt_of_two_pi {a b m : ℤ} {x y : ℝ} (h : 2 * π * a + x ≤ 2 * π * b + y)
    (hm : y - x < 2 * π * m) : a < b + m := by
  have h' : 2 * π * (a : ℝ) < 2 * π * ((b : ℝ) + m) := by linarith
  have := lt_of_mul_lt_mul_left h' (by positivity)
  exact_mod_cast this

/-- **Crossing lemma.** `f` runs (on `[0,1]`) from the left edge to the right edge of a rectangle,
`g` from the top edge to the bottom edge, and each stays inside the rectangle in the direction that
matters. Then they meet. -/
theorem crossing (f g : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, (f 0).re ≤ (g t).re) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, (g t).re ≤ (f 1).re)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, (f s).im ≤ (g 0).im) (h3 : ∀ s ∈ Icc (0 : ℝ) 1, (g 1).im ≤ (f s).im) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, f s = g t := by
  by_contra hne
  push Not at hne
  have hpi := pi_pos
  let pr : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ x, pr x ∈ Icc (0 : ℝ) 1 := fun x => Subtype.mem _
  have hpr_id : ∀ x ∈ Icc (0 : ℝ) 1, pr x = x := fun x hx => by simp [pr, projIcc_of_mem _ hx]
  let H : ℝ × ℝ → ℂ := fun p => f (pr p.1) - g (pr p.2)
  have hHc : Continuous H :=
    (hf.comp_continuous (hpr.comp continuous_fst) fun p => hprm _).sub
      (hg.comp_continuous (hpr.comp continuous_snd) fun p => hprm _)
  have hH0 : ∀ p, H p ≠ 0 := fun p => sub_ne_zero.2 (hne _ (hprm _) _ (hprm _))
  obtain ⟨L, hLc, hL⟩ := exists_log H hHc hH0
  let θ : ℝ × ℝ → ℝ := fun p => (L p).im
  have hθc : Continuous θ := Complex.continuous_im.comp hLc
  -- signs of the real and imaginary parts of `H` are those of `cos θ` and `sin θ`
  have hre : ∀ p, (H p).re = Real.exp (L p).re * cos (θ p) := fun p => by
    rw [← hL p, Complex.exp_re]
  have him : ∀ p, (H p).im = Real.exp (L p).re * sin (θ p) := fun p => by
    rw [← hL p, Complex.exp_im]
  have nn : ∀ (a b : ℝ), 0 ≤ Real.exp a * b → 0 ≤ b := fun a b h => by
    by_contra hb; push Not at hb; nlinarith [Real.exp_pos a, mul_pos (Real.exp_pos a) (neg_pos.2 hb)]
  have np : ∀ (a b : ℝ), Real.exp a * b ≤ 0 → b ≤ 0 := fun a b h => by
    by_contra hb; push Not at hb; nlinarith [mul_pos (Real.exp_pos a) hb]
  have mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the four edges
  obtain ⟨k0, hk0⟩ := trap (φ := fun t => θ (0, t)) (by fun_prop) π (fun t ht => by
    have : (H (0, t)).re ≤ 0 := by
      simp only [H, Complex.sub_re, hpr_id _ mem0, hpr_id _ ht]; linarith [h0 t ht]
    rw [hre] at this
    rw [Real.cos_sub_pi]; linarith [np _ _ this])
  obtain ⟨k1, hk1⟩ := trap (φ := fun t => θ (1, t)) (by fun_prop) 0 (fun t ht => by
    have : 0 ≤ (H (1, t)).re := by
      simp only [H, Complex.sub_re, hpr_id _ mem1, hpr_id _ ht]; linarith [h1 t ht]
    rw [hre] at this
    rw [sub_zero]; exact nn _ _ this)
  obtain ⟨k2, hk2⟩ := trap (φ := fun s => θ (s, 0)) (by fun_prop) (-(π / 2)) (fun s hs => by
    have : (H (s, 0)).im ≤ 0 := by
      simp only [H, Complex.sub_im, hpr_id _ mem0, hpr_id _ hs]; linarith [h2 s hs]
    rw [him] at this
    rw [sub_neg_eq_add, Real.cos_add_pi_div_two]; linarith [np _ _ this])
  obtain ⟨k3, hk3⟩ := trap (φ := fun s => θ (s, 1)) (by fun_prop) (π / 2) (fun s hs => by
    have : 0 ≤ (H (s, 1)).im := by
      simp only [H, Complex.sub_im, hpr_id _ mem1, hpr_id _ hs]; linarith [h3 s hs]
    rw [him] at this
    rw [Real.cos_sub_pi_div_two]; exact nn _ _ this)
  -- the four corners
  obtain ⟨a00, b00⟩ := hk0 0 mem0
  obtain ⟨c00, d00⟩ := hk2 0 mem0
  obtain ⟨a10, b10⟩ := hk1 0 mem0
  obtain ⟨c10, d10⟩ := hk2 1 mem1
  obtain ⟨a11, b11⟩ := hk1 1 mem1
  obtain ⟨c11, d11⟩ := hk3 1 mem1
  obtain ⟨a01, b01⟩ := hk0 1 mem1
  obtain ⟨c01, d01⟩ := hk3 0 mem0
  have e1 : k0 < k2 + 0 := int_lt_of_two_pi (x := π / 2) (y := 0) (by linarith) (by simp; linarith)
  have e2 : k2 < k0 + 2 := int_lt_of_two_pi (x := -π) (y := 3 * π / 2) (by linarith)
    (by push_cast; linarith)
  have e3 : k1 < k2 + 1 := int_lt_of_two_pi (x := -(π / 2)) (y := 0) (by linarith)
    (by push_cast; linarith)
  have e4 : k2 < k1 + 1 := int_lt_of_two_pi (x := -π) (y := π / 2) (by linarith)
    (by push_cast; linarith)
  have e5 : k3 < k1 + 1 := int_lt_of_two_pi (x := 0) (y := π / 2) (by linarith)
    (by push_cast; linarith)
  have e6 : k1 < k3 + 1 := int_lt_of_two_pi (x := -(π / 2)) (y := π) (by linarith)
    (by push_cast; linarith)
  have e7 : k0 < k3 + 1 := int_lt_of_two_pi (x := π / 2) (y := π) (by linarith)
    (by push_cast; linarith)
  have e8 : k3 < k0 + 1 := int_lt_of_two_pi (x := 0) (y := 3 * π / 2) (by linarith)
    (by push_cast; linarith)
  omega

end TuriMath.JordanCurveTheorem.Aux
