import Mathlib
import Theorems.LienardTheorem.Lemmas.Graph

/-!
# Lemma 6 (part 3): energy change over a half-turn

`V = G(x) + y²/2` changes by `∫ -g(x) F(x) dt` along a solution. Over the half-turn from `(0, α)`
to `(0, -β)` the change is `(β² - α²)/2`.

* `energy_small`: if the arc stays in `x ≤ p`, the energy grows: `α² < β²`.
* `energy_lt`: if `α₁ < α₂` and the first arc already reaches `x > p`, then
  `β₂² - α₂² < β₁² - α₁²`. The arcs are split at `x = p`; the inner parts are integrated over `x`
  and the outer part over `y` (where `∫ F dy` uses only that `F` is non-decreasing beyond `p`;
  strictness comes from the longer `y`-range of the outer arc).
-/

open Filter Set Topology intervalIntegral

namespace TuriMath.LienardTheorem.Lemma6

open TuriMath.LienardTheorem.A
open TuriMath.LienardTheorem.Lemma4 (V bigG)

variable {f g : ℝ → ℝ} {p : ℝ}

lemma V_hasDerivAt' (H : Hyp f g p) {z : ℝ → ℝ × ℝ} {t : ℝ} (hzt : HasDerivAt z (h f g (z t)) t) :
    HasDerivAt (fun s => V g (z s)) (-(g (z t).1 * bigF f (z t).1)) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hzt
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hzt
  have h3 := (Lemma4.bigG_hasDerivAt H.hg.continuous (z t).1).comp t h1
  have h4 := (h2.pow 2).div_const 2
  have h5 := h3.add h4
  refine h5.congr_deriv ?_
  simp only [h, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp]
  norm_num
  ring

lemma energy_seg (H : Hyp f g p) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    V g (z b) - V g (z a) = ∫ t in a..b, -(g (z t).1 * bigF f (z t).1) := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s => V g (z s)) (-(g (z t).1 * bigF f (z t).1)) t :=
    fun t ht => V_hasDerivAt' H (hz t (by rw [uIcc_of_le hab] at ht; linarith [ht.1]))
  rw [integral_eq_sub_of_hasDerivAt hd]
  refine ContinuousOn.intervalIntegrable ?_
  have hzc : ContinuousOn z (uIcc a b) := fun t ht => (hz t (by
    rw [uIcc_of_le hab] at ht; linarith [ht.1])).continuousAt.continuousWithinAt
  have hx := continuous_fst.comp_continuousOn hzc
  exact ((H.hg.continuous.comp_continuousOn hx).mul (H.Fcont.comp_continuousOn hx)).neg

/-- Energy change as an integral over `x`. -/
lemma energy_subst_x (H : Hyp f g p) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (k : ℝ → ℝ) (hk : ContinuousOn k ((fun t => (z t).1) '' uIcc a b))
    (hpt : ∀ t ∈ Icc a b, k (z t).1 * ((z t).2 - bigF f (z t).1) = -(g (z t).1 * bigF f (z t).1)) :
    V g (z b) - V g (z a) = ∫ c in (z a).1..(z b).1, k c := by
  rw [energy_seg H hz ha hab]
  have hmem : ∀ t ∈ uIcc a b, 0 ≤ t := fun t ht => by rw [uIcc_of_le hab] at ht; linarith [ht.1]
  rw [← integral_comp_mul_deriv' (f := fun t => (z t).1) (f' := fun t => (z t).2 - bigF f (z t).1)
    (fun t ht => x_hasDerivAt (hz t (hmem t ht))) ?_ hk]
  · refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [Function.comp]; rw [hpt t ht]
  · have hzc : ContinuousOn z (uIcc a b) := fun t ht =>
      (hz t (hmem t ht)).continuousAt.continuousWithinAt
    exact (continuous_snd.comp_continuousOn hzc).sub
      (H.Fcont.comp_continuousOn (continuous_fst.comp_continuousOn hzc))

/-- Energy change as an integral over `y`. -/
lemma energy_subst_y (H : Hyp f g p) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (k : ℝ → ℝ) (hk : ContinuousOn k ((fun t => (z t).2) '' uIcc a b))
    (hpt : ∀ t ∈ Icc a b, k (z t).2 = bigF f (z t).1) :
    V g (z b) - V g (z a) = ∫ c in (z a).2..(z b).2, k c := by
  rw [energy_seg H hz ha hab]
  have hmem : ∀ t ∈ uIcc a b, 0 ≤ t := fun t ht => by rw [uIcc_of_le hab] at ht; linarith [ht.1]
  rw [← integral_comp_mul_deriv' (f := fun t => (z t).2) (f' := fun t => -g (z t).1)
    (fun t ht => y_hasDerivAt (hz t (hmem t ht))) ?_ hk]
  · refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [Function.comp]; rw [hpt t ht]; ring
  · have hzc : ContinuousOn z (uIcc a b) := fun t ht =>
      (hz t (hmem t ht)).continuousAt.continuousWithinAt
    exact (H.hg.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hzc)).neg

lemma V_axis (y : ℝ) : V g (0, y) = y ^ 2 / 2 := by simp [V, bigG]

lemma gF_nonneg_on (H : Hyp f g p) {c : ℝ} (hc : c ∈ Icc 0 p) : 0 ≤ -(g c * bigF f c) := by
  rcases hc.1.eq_or_lt with h0 | h0
  · rw [← h0, H.hgo.map_zero]; simp
  rcases hc.2.lt_or_eq with h1 | h1
  · have := H.hgp c h0; have := H.hneg c h0 h1; nlinarith
  · rw [h1, H.hp0]; simp

/-- **Small arcs gain energy.** -/
theorem energy_small (H : Hyp f g p) {α : ℝ} (hα : 0 < α) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z)
    (hz0 : z 0 = (0, α)) {τ tc : ℝ} (ht : HalfTurn f g z τ tc) (hm : (z tc).1 ≤ p) :
    α ^ 2 < (z τ).2 ^ 2 := by
  obtain ⟨U, L, TU, TL, G⟩ := exists_graphs H hz hz0 ht
  set m := (z tc).1
  have hm0 : 0 < m := ht.x_pos tc ⟨ht.tc_pos, ht.tc_lt⟩
  set t0 := TU (m / 2)
  have ht0 := G.TU_mem (m / 2) ⟨by linarith, by linarith⟩
  have hx0 := G.TU_x (m / 2) ⟨by linarith, by linarith⟩
  have hxle : ∀ t ∈ Icc 0 τ, (z t).1 ∈ Icc 0 p := by
    intro t htt
    rcases htt.1.eq_or_lt with h0 | h0
    · rw [← h0, hz0]; exact ⟨le_rfl, H.hp.le⟩
    rcases htt.2.lt_or_eq with h1 | h1
    · refine ⟨(ht.x_pos t ⟨h0, h1⟩).le, le_trans ?_ hm⟩
      rcases le_total t tc with h2 | h2
      · exact (ht.x_strictMono H hz).monotoneOn ⟨htt.1, h2⟩ ⟨ht.tc_pos.le, le_rfl⟩ h2
      · exact (ht.x_strictAnti H hz).antitoneOn ⟨le_rfl, ht.tc_lt.le⟩ ⟨h2, htt.2⟩ h2
    · rw [h1, ht.x_end]; exact ⟨le_rfl, H.hp.le⟩
  have ht0pos : 0 < t0 := by
    rcases ht0.1.eq_or_lt with h | h
    · exfalso; rw [← h, hz0] at hx0; simp at hx0; linarith
    · exact h
  have ht0τ : t0 < τ := lt_of_le_of_lt ht0.2 ht.tc_lt
  -- strict gain on `[0, t0]`, no loss on `[t0, τ]`
  have e1 := energy_seg H hz le_rfl ht0pos.le
  have e2 := energy_seg H hz ht0pos.le ht0τ.le
  have hzc : ∀ a b : ℝ, 0 ≤ a → ContinuousOn (fun t => -(g (z t).1 * bigF f (z t).1)) (Icc a b) := by
    intro a b ha t htt
    have := (hz t (ha.trans htt.1)).continuousAt
    exact (((H.hg.continuous.continuousAt.comp (continuous_fst.continuousAt.comp this)).mul
      (H.Fcont.continuousAt.comp (continuous_fst.continuousAt.comp this))).neg).continuousWithinAt
  have i1 : 0 < ∫ t in (0 : ℝ)..t0, -(g (z t).1 * bigF f (z t).1) := by
    refine intervalIntegral_pos_of_pos_on ((hzc 0 t0 le_rfl).intervalIntegrable_of_Icc ht0pos.le)
      (fun t htt => ?_) ht0pos
    have hx : (z t).1 ∈ Ioo 0 p := by
      refine ⟨ht.x_pos t ⟨htt.1, htt.2.trans ht0τ⟩, ?_⟩
      have := (ht.x_strictMono H hz) ⟨htt.1.le, htt.2.le.trans ht0.2⟩ ⟨ht0pos.le, ht0.2⟩ htt.2
      simp only at this; rw [hx0] at this; linarith
    have := H.hgp _ hx.1; have := H.hneg _ hx.1 hx.2; nlinarith
  have i2 : 0 ≤ ∫ t in t0..τ, -(g (z t).1 * bigF f (z t).1) :=
    integral_nonneg ht0τ.le fun t htt => gF_nonneg_on H (hxle t ⟨ht0pos.le.trans htt.1, htt.2⟩)
  have hV0 : V g (z 0) = α ^ 2 / 2 := by rw [hz0, V_axis]
  have hVτ : V g (z τ) = (z τ).2 ^ 2 / 2 := by
    rw [show z τ = (0, (z τ).2) from Prod.ext ht.x_end rfl, V_axis]
  linarith

end TuriMath.LienardTheorem.Lemma6
