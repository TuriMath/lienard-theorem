import Theorems.LienardTheorem.PB.Jordan.Proof.Assemble

/-!
# Jordan curve theorem: proof

`TuriMath.JordanCurveTheorem.main : A.Statement`.

Route (all in `ℂ`, then moved to statement B's `ℝ × ℝ` and through the locked `equiv`):
1. `Proof/Log.lean`: continuous logarithms on `ℝⁿ` (covering-space lifting through `exp`) and
   `no_retraction` (no map of the plane missing `z₀` is the identity on a circle around `z₀`).
2. `Proof/Crossing.lean`: crossing lemma in a rectangle (2-D Poincaré–Miranda), via a continuous
   argument on the square.
3. `Proof/Arc.lean`: an arc does not separate the plane (Tietze retraction + `no_retraction`).
4. `Proof/Core.lean`: Maehara's argument with the crossing lemma in place of Brouwer: a bounded
   component exists, and there are no others besides the outer one.
5. `Proof/Curve.lean`: every component of the complement has the whole curve as frontier.
6. `Proof/Assemble.lean` and below: normalise (diametral points to `±1`), assemble, transfer.
-/

namespace TuriMath.JordanCurveTheorem

open Set Complex Metric Aux

/-- Maps that scale distances by a fixed positive factor keep bounded sets bounded, both ways. -/
lemma bounded_image_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    {k : ℝ} (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y) (s : Set X) :
    Bornology.IsBounded (f '' s) ↔ Bornology.IsBounded s := by
  simp only [Metric.isBounded_iff]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D / k, fun x hx y hy => ?_⟩
    have := hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)
    rw [hf] at this
    rw [le_div_iff₀ hk]; linarith
  · rintro ⟨D, hD⟩
    refine ⟨k * D, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hf]
    exact mul_le_mul_of_nonneg_left (hD hx hy) hk.le

/-- **Jordan curve theorem in `ℂ`.** -/
theorem jordan_complex (γ : ℝ → ℂ) (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) : BConc (range γ) := by
  set C := range γ
  have hC : IsCompact C := isCompact_range_periodic hc hp
  -- a diametral pair
  obtain ⟨⟨a, b⟩, ⟨haC, hbC⟩, hmax⟩ := (hC.prod hC).exists_isMaxOn
    ⟨(γ 0, γ 0), ⟨0, rfl⟩, ⟨0, rfl⟩⟩ (continuous_dist.continuousOn (s := C ×ˢ C))
  have hdiam : ∀ z ∈ C, ∀ w ∈ C, dist z w ≤ dist a b := fun z hz w hw =>
    hmax (a := (z, w)) ⟨hz, hw⟩
  have hab : a ≠ b := by
    intro h
    have h1 := hdiam (γ 0) ⟨0, rfl⟩ (γ (1 / 2)) ⟨1 / 2, rfl⟩
    rw [h, dist_self] at h1
    have : γ 0 = γ (1 / 2) := dist_le_zero.1 h1
    have := hi ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ this
    norm_num at this
  obtain ⟨ta, rfl⟩ := haC
  obtain ⟨tb₀, rfl⟩ := hbC
  set a := γ ta
  set b := γ tb₀
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  set c : ℂ := 2 / (b - a)
  have hc0 : c ≠ 0 := div_ne_zero two_ne_zero hba
  have hcn : ‖c‖ = 2 / dist a b := by
    simp only [c, norm_div, dist_eq_norm, ← norm_neg (a - b), neg_sub]; norm_num
  have hdab : 0 < dist a b := dist_pos.2 hab
  -- the affine normalisation `T z = c (z - a) - 1`, sending `a ↦ -1`, `b ↦ 1`
  let T : ℂ ≃ₜ ℂ := ((Homeomorph.subRight a).trans (Homeomorph.mulLeft₀ c hc0)).trans
    (Homeomorph.subRight 1)
  have hT : ∀ z, T z = c * (z - a) - 1 := fun z => rfl
  have hTdist : ∀ x y, dist (T x) (T y) = ‖c‖ * dist x y := fun x y => by
    rw [hT, hT, dist_eq_norm, dist_eq_norm, show c * (x - a) - 1 - (c * (y - a) - 1) =
      c * (x - y) by ring, norm_mul]
  have hTa : T a = -1 := by rw [hT]; simp
  have hTb : T b = 1 := by
    rw [hT]; simp only [c]; rw [div_mul_cancel₀ _ hba]; norm_num
  -- the normalised, shifted curve
  set γ₁ : ℝ → ℂ := fun t => T (γ (t + ta))
  have hc₁ : Continuous γ₁ := T.continuous.comp (hc.comp (continuous_id.add continuous_const))
  have hp₁ : Function.Periodic γ₁ 1 := fun t => by
    simp only [γ₁]; rw [show t + 1 + ta = t + ta + 1 by ring, hp]
  have hi₁ : InjOn γ₁ (Ico 0 1) := by
    intro s hs t ht h
    have h' : γ (s + ta) = γ (t + ta) := T.injective h
    obtain ⟨n, hn⟩ := periodic_eq hp hi h'
    have := int_eq_zero_of_abs_lt (n := n) (by rw [← hn]; linarith [hs.1, hs.2, ht.1, ht.2])
      (by rw [← hn]; linarith [hs.1, hs.2, ht.1, ht.2])
    subst this
    simp at hn
    linarith
  have h0 : γ₁ 0 = -1 := by simp only [γ₁, zero_add]; exact hTa
  set tb := Int.fract (tb₀ - ta)
  have h1 : γ₁ tb = 1 := by
    simp only [γ₁, tb]
    have : Int.fract (tb₀ - ta) + ta = tb₀ - ((⌊tb₀ - ta⌋ : ℤ) : ℝ) * 1 := by
      rw [Int.fract]; ring
    rw [this, hp.sub_int_mul_eq]
    exact hTb
  have htb : tb ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_, Int.fract_lt_one _⟩
    intro h
    rw [← h, h0] at h1
    norm_num at h1
  have hdiam₁ : ∀ t, ‖γ₁ t - 1‖ ≤ 2 ∧ ‖γ₁ t + 1‖ ≤ 2 := by
    intro t
    have hz : γ (t + ta) ∈ C := ⟨_, rfl⟩
    constructor
    · rw [← hTb, ← dist_eq_norm, hTdist, hcn]
      have := hdiam _ hz _ ⟨tb₀, rfl⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hdab]; linarith
    · rw [show γ₁ t + 1 = γ₁ t - T a by rw [hTa]; ring, ← dist_eq_norm, hTdist, hcn]
      have := hdiam _ ⟨ta, rfl⟩ _ hz
      rw [dist_comm] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hdab]; linarith
  have hJ := jordan_normalized hc₁ hp₁ hi₁ htb h0 h1 hdiam₁
  have hrange : range γ₁ = T '' C := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t - ta, by simp [γ₁]⟩
  replace hJ : BConc (T '' C) := hrange ▸ hJ
  have hk : 0 < ‖c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hc0)
  have := BConc.image T.symm (bounded_image_iff hk (fun x y => by
    have := hTdist (T.symm x) (T.symm y)
    rw [T.apply_symm_apply, T.apply_symm_apply] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0), one_mul])) hJ
  convert this using 1
  exact (T.symm_image_image C).symm

/-- Statement B, from the theorem in `ℂ`. -/
theorem statementB : B.Statement := by
  rw [B_statement_iff]
  intro γ hc hp hi
  let E : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hJ := jordan_complex (fun t => E (γ t)) (E.continuous.comp hc)
    (fun t => by simp only; rw [hp t]) (fun s hs t ht h => hi hs ht (E.injective h))
  have hb : ∀ s : Set ℂ, Bornology.IsBounded (E.symm.toHomeomorph '' s) ↔
      Bornology.IsBounded s := by
    intro s
    constructor
    · intro h
      have := (E : (ℝ × ℝ) →L[ℝ] ℂ).lipschitzWith.isBounded_image h
      rwa [← image_comp, show ((E : (ℝ × ℝ) →L[ℝ] ℂ) ∘ E.symm.toHomeomorph) = id from
        funext fun x => E.apply_symm_apply x, image_id] at this
    · exact fun h => (E.symm : ℂ →L[ℝ] ℝ × ℝ).lipschitzWith.isBounded_image h
  have := BConc.image E.symm.toHomeomorph hb hJ
  have hr : E.symm.toHomeomorph '' range (fun t => E (γ t)) = range γ := by
    rw [← range_comp]
    congr 1
  rwa [hr] at this

/-- **The Jordan curve theorem** (statement A). -/
theorem main : A.Statement := equiv.2 statementB

end TuriMath.JordanCurveTheorem
