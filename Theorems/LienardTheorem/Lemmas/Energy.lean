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

/-- Splitting of a half-turn arc that reaches `x > p` at `x = p`. -/
structure Decomp (f g : ℝ → ℝ) (p : ℝ) (z : ℝ → ℝ × ℝ) (τ tc : ℝ) (U L : ℝ → ℝ) (tB tD : ℝ)
    (R : ℝ → ℝ) : Prop where
  tB_mem : tB ∈ Ioo 0 tc
  tD_mem : tD ∈ Ioo tc τ
  yB : (z tB).2 = U p
  yD : (z tD).2 = L p
  R_cont : Continuous R
  R_mem : ∀ c ∈ Icc (L p) (U p), R c ∈ Icc tB tD ∧ (z (R c)).2 = c
  X_gt : ∀ c ∈ Ioo (L p) (U p), p < (z (R c)).1
  X_ge : ∀ c ∈ Icc (L p) (U p), p ≤ (z (R c)).1
  R_B : (z (R (U p))).1 = p
  U_pos : ∀ c ∈ Icc 0 p, bigF f c < U c
  L_neg : ∀ c ∈ Icc 0 p, L c < bigF f c
  energy : (z τ).2 ^ 2 / 2 - (z 0).2 ^ 2 / 2 =
    (∫ c in (0 : ℝ)..p, -(g c * bigF f c) / (U c - bigF f c)) +
    (∫ c in U p..L p, bigF f (z (R c)).1) +
    ∫ c in p..0, -(g c * bigF f c) / (L c - bigF f c)

lemma exists_decomp (H : Hyp f g p) {α : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsSol f g z)
    (hz0 : z 0 = (0, α)) {τ tc : ℝ} (ht : HalfTurn f g z τ tc) {U L TU TL : ℝ → ℝ}
    (G : Graphs f g z τ tc U L TU TL) (hp : p < (z tc).1) :
    ∃ tB tD R, Decomp f g p z τ tc U L tB tD R := by
  set m := (z tc).1
  have hpm : p ∈ Icc 0 m := ⟨H.hp.le, hp.le⟩
  have hx0 : (z 0).1 = 0 := by rw [hz0]
  have hmono := ht.x_strictMono H hz
  have hanti := ht.x_strictAnti H hz
  set tB := TU p
  set tD := TL p
  have hxB : (z tB).1 = p := G.TU_x p hpm
  have hxD : (z tD).1 = p := G.TL_x p hpm
  have htB : tB ∈ Ioo 0 tc := by
    have := G.TU_mem p hpm
    refine ⟨lt_of_le_of_ne this.1 (fun h => ?_), lt_of_le_of_ne this.2 (fun h => ?_)⟩
    · rw [← h, hx0] at hxB; linarith [H.hp]
    · rw [h] at hxB; linarith
  have htD : tD ∈ Ioo tc τ := by
    have := G.TL_mem p hpm
    refine ⟨lt_of_le_of_ne this.1 (fun h => ?_), lt_of_le_of_ne this.2 (fun h => ?_)⟩
    · rw [← h] at hxD; linarith
    · rw [h, ht.x_end] at hxD; linarith [H.hp]
  -- inverse identities
  have TU_inv : ∀ t ∈ Icc 0 tc, TU (z t).1 = t := by
    intro t htt
    have hc : (z t).1 ∈ Icc 0 m := by
      refine ⟨?_, hmono.monotoneOn htt ⟨ht.tc_pos.le, le_rfl⟩ htt.2⟩
      have := hmono.monotoneOn ⟨le_rfl, ht.tc_pos.le⟩ htt htt.1; rwa [hx0] at this
    exact hmono.injOn (G.TU_mem _ hc) htt (G.TU_x _ hc)
  have TL_inv : ∀ t ∈ Icc tc τ, TL (z t).1 = t := by
    intro t htt
    have hc : (z t).1 ∈ Icc 0 m := by
      refine ⟨?_, hanti.antitoneOn ⟨le_rfl, ht.tc_lt.le⟩ htt htt.1⟩
      have := hanti.antitoneOn htt ⟨ht.tc_lt.le, le_rfl⟩ htt.2; rwa [ht.x_end] at this
    exact hanti.injOn (G.TL_mem _ hc) htt (G.TL_x _ hc)
  have hUpos : ∀ c ∈ Icc 0 p, bigF f c < U c := by
    intro c hc
    have hc' : c ∈ Icc 0 m := ⟨hc.1, hc.2.trans hp.le⟩
    have hmem := G.TU_mem c hc'
    have hxc := G.TU_x c hc'
    have hne : TU c ≠ tc := fun h => by rw [h] at hxc; linarith [hc.2]
    have := ht.s_pos _ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    rw [hxc, ← G.U_def] at this; exact this
  have hLneg : ∀ c ∈ Icc 0 p, L c < bigF f c := by
    intro c hc
    have hc' : c ∈ Icc 0 m := ⟨hc.1, hc.2.trans hp.le⟩
    have hmem := G.TL_mem c hc'
    have hxc := G.TL_x c hc'
    have hne : TL c ≠ tc := fun h => by rw [h] at hxc; linarith [hc.2]
    have := ht.s_neg _ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
    rw [hxc, ← G.L_def] at this; exact this
  have hxgt : ∀ t ∈ Ioo tB tD, p < (z t).1 := by
    intro t htt
    rcases le_total t tc with h | h
    · have := hmono ⟨htB.1.le, htB.2.le⟩ ⟨htB.1.le.trans htt.1.le, h⟩ htt.1
      simpa [hxB] using this
    · have := hanti ⟨h, htt.2.le.trans htD.2.le⟩ ⟨htD.1.le, htD.2.le⟩ htt.2
      simpa [hxD] using this
  have hxge : ∀ t ∈ Icc tB tD, p ≤ (z t).1 := by
    intro t htt
    rcases htt.1.eq_or_lt with h | h
    · rw [← h, hxB]
    rcases htt.2.lt_or_eq with h' | h'
    · exact (hxgt t ⟨h, h'⟩).le
    · rw [h', hxD]
  -- `y` decreases on `[tB, tD]`
  have hBD : tB ≤ tD := (htB.2.trans htD.1).le
  have hyc : ContinuousOn (fun t => (z t).2) (Icc tB tD) := fun t htt =>
    (y_hasDerivAt (hz t (htB.1.le.trans htt.1))).continuousAt.continuousWithinAt
  have hyanti : StrictAntiOn (fun t => (z t).2) (Icc tB tD) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc tB tD) hyc fun t htt => ?_
    rw [interior_Icc] at htt
    rw [(y_hasDerivAt (hz t (htB.1.le.trans htt.1.le))).deriv]
    linarith [H.hgp _ (H.hp.trans (hxgt t htt))]
  obtain ⟨R, hRc, hR1, hR2⟩ := exists_inv_anti hBD hyc hyanti
  have hyB : (z tB).2 = U p := by rw [G.U_def]
  have hyD : (z tD).2 = L p := by rw [G.L_def]
  replace hR1 : ∀ c ∈ Icc (L p) (U p), R c ∈ Icc tB tD ∧ (z (R c)).2 = c := fun c hc =>
    hR1 c (by rw [hyB, hyD]; exact hc)
  have hRB : R (U p) = tB := by rw [← hyB]; exact hR2 tB ⟨le_rfl, hBD⟩
  have hRD : R (L p) = tD := by rw [← hyD]; exact hR2 tD ⟨hBD, le_rfl⟩
  have hXgt : ∀ c ∈ Ioo (L p) (U p), p < (z (R c)).1 := by
    intro c hc
    obtain ⟨hmem, hy⟩ := hR1 c ⟨hc.1.le, hc.2.le⟩
    refine hxgt _ ⟨lt_of_le_of_ne hmem.1 (fun h => ?_), lt_of_le_of_ne hmem.2 (fun h => ?_)⟩
    · rw [← h, hyB] at hy; linarith [hc.2]
    · rw [h, hyD] at hy; linarith [hc.1]
  refine ⟨tB, tD, R, ⟨htB, htD, hyB, hyD, hRc, hR1, hXgt,
    fun c hc => hxge _ (hR1 c hc).1, by rw [hRB, hxB], hUpos, hLneg, ?_⟩⟩
  -- the energy identity
  have hzc : ∀ t, 0 ≤ t → ContinuousAt z t := fun t ht' => (hz t ht').continuousAt
  have hgFc : Continuous fun c => -(g c * bigF f c) := (H.hg.continuous.mul H.Fcont).neg
  have hUc : ContinuousOn U (Icc 0 p) := G.U_cont.mono fun c hc => ⟨hc.1, hc.2.trans hp.le⟩
  have hLc : ContinuousOn L (Icc 0 p) := G.L_cont.mono fun c hc => ⟨hc.1, hc.2.trans hp.le⟩
  have hkU : ContinuousOn (fun c => -(g c * bigF f c) / (U c - bigF f c)) (Icc 0 p) :=
    hgFc.continuousOn.div (hUc.sub H.Fcont.continuousOn)
      (fun c hc => (sub_pos.2 (hUpos c hc)).ne')
  have hkL : ContinuousOn (fun c => -(g c * bigF f c) / (L c - bigF f c)) (Icc 0 p) :=
    hgFc.continuousOn.div (hLc.sub H.Fcont.continuousOn)
      (fun c hc => (sub_neg.2 (hLneg c hc)).ne)
  have eA := energy_subst_x H hz le_rfl htB.1.le (fun c => -(g c * bigF f c) / (U c - bigF f c))
    (hkU.mono (by
      rintro _ ⟨t, htt, rfl⟩
      rw [uIcc_of_le htB.1.le] at htt
      refine ⟨?_, ?_⟩
      · have := hmono.monotoneOn ⟨le_rfl, ht.tc_pos.le⟩ ⟨htt.1, htt.2.trans htB.2.le⟩ htt.1
        rwa [hx0] at this
      · have := hmono.monotoneOn ⟨htt.1, htt.2.trans htB.2.le⟩ ⟨htB.1.le, htB.2.le⟩ htt.2
        rwa [hxB] at this))
    (fun t htt => by
      have hU' : U (z t).1 = (z t).2 := by rw [G.U_def, TU_inv t ⟨htt.1, htt.2.trans htB.2.le⟩]
      have hne : (z t).2 - bigF f (z t).1 ≠ 0 := by
        rcases (htt.2.trans htB.2.le).lt_or_eq with h | h
        · exact (sub_pos.2 (ht.s_pos t ⟨htt.1, h⟩)).ne'
        · exact absurd h (ne_of_lt (htt.2.trans_lt htB.2))
      rw [hU']; field_simp)
  have eC := energy_subst_x H hz (htB.1.le.trans hBD) htD.2.le
    (fun c => -(g c * bigF f c) / (L c - bigF f c))
    (hkL.mono (by
      rintro _ ⟨t, htt, rfl⟩
      rw [uIcc_of_le htD.2.le] at htt
      refine ⟨?_, ?_⟩
      · have := hanti.antitoneOn ⟨htD.1.le.trans htt.1, htt.2⟩ ⟨ht.tc_lt.le, le_rfl⟩ htt.2
        rwa [ht.x_end] at this
      · have := hanti.antitoneOn ⟨htD.1.le, htD.2.le⟩ ⟨htD.1.le.trans htt.1, htt.2⟩ htt.1
        rwa [hxD] at this))
    (fun t htt => by
      have hL' : L (z t).1 = (z t).2 := by rw [G.L_def, TL_inv t ⟨htD.1.le.trans htt.1, htt.2⟩]
      have hne : (z t).2 - bigF f (z t).1 ≠ 0 :=
        (sub_neg.2 (ht.s_neg t ⟨htD.1.trans_le htt.1, htt.2⟩)).ne
      rw [hL']; field_simp)
  have eB := energy_subst_y H hz htB.1.le hBD (fun c => bigF f (z (R c)).1)
    (by
      have : ContinuousOn (fun c => bigF f (z (R c)).1) (Icc (L p) (U p)) := by
        intro c hc
        have hRm := (hR1 c hc).1
        exact (H.Fcont.continuousAt.comp (continuous_fst.continuousAt.comp
          ((hzc _ (htB.1.le.trans hRm.1)).comp hRc.continuousAt))).continuousWithinAt
      refine this.mono ?_
      rintro _ ⟨t, htt, rfl⟩
      rw [uIcc_of_le hBD] at htt
      refine ⟨?_, ?_⟩
      · have := hyanti.antitoneOn htt ⟨hBD, le_rfl⟩ htt.2; rwa [hyD] at this
      · have := hyanti.antitoneOn ⟨le_rfl, hBD⟩ htt htt.1; rwa [hyB] at this)
    (fun t htt => by rw [hR2 t htt])
  rw [hx0, hxB] at eA
  rw [hxD, ht.x_end] at eC
  rw [hyB, hyD] at eB
  have hV0 : V g (z 0) = (z 0).2 ^ 2 / 2 := by
    rw [show z 0 = (0, (z 0).2) from Prod.ext hx0 rfl, V_axis]
  have hVτ : V g (z τ) = (z τ).2 ^ 2 / 2 := by
    rw [show z τ = (0, (z τ).2) from Prod.ext ht.x_end rfl, V_axis]
  rw [← hV0, ← hVτ, ← eA, ← eB, ← eC]; ring

end TuriMath.LienardTheorem.Lemma6
