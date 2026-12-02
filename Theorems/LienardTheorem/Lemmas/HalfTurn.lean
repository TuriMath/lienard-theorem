import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Equiv
import Theorems.LienardTheorem.Lemmas.Basics
import Theorems.LienardTheorem.Lemmas.Existence
import Theorems.LienardTheorem.Lemmas.PeriodicExists

/-!
# Lemma 6 (part 1): the half-turn

Setting for Lemma 6: `Hyp f g p` bundles the hypotheses of `A.Statement`. `IsSol f g z`: `z` solves
the Liénard system (two-sided derivative) for all `t ≥ 0`.

Main result `exists_halfTurn`: the solution from `(0, α)`, `α > 0`, stays in `x > 0` until it
reaches the negative `y`-axis at a time `τ`; along the way `y - F(x)` changes sign exactly once,
at `tc`, so `x` increases on `[0, tc]` and decreases on `[tc, τ]`.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma6

open TuriMath.LienardTheorem.A

/-- The hypotheses of `A.Statement`. -/
structure Hyp (f g : ℝ → ℝ) (p : ℝ) : Prop where
  hf : ContDiff ℝ 1 f
  hg : ContDiff ℝ 1 g
  hfe : Function.Even f
  hgo : Function.Odd g
  hgp : ∀ x : ℝ, 0 < x → 0 < g x
  hFt : Tendsto (bigF f) atTop atTop
  hp : 0 < p
  hp0 : bigF f p = 0
  hneg : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0
  hpos : ∀ x : ℝ, p < x → 0 < bigF f x
  hmono : MonotoneOn (bigF f) (Ioi p)

/-- `z` solves the Liénard system for `t ≥ 0`. -/
def IsSol (f g : ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt z (h f g (z t)) t

variable {f g : ℝ → ℝ} {p : ℝ}

lemma Hyp.hV (H : Hyp f g p) : ContDiff ℝ 1 (h f g) := Lemma2.h_contDiff H.hf H.hg

lemma Hyp.Fcont (H : Hyp f g p) : Continuous (bigF f) := (Lemma2.bigF_contDiff H.hf).continuous

lemma IsSol.forward {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) : IsForwardSolution (h f g) z :=
  fun t ht => (hz t ht).hasDerivWithinAt

lemma IsSol.continuousOn {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) : ContinuousOn z (Ici 0) :=
  fun t ht => (hz t ht).continuousAt.continuousWithinAt

lemma exists_sol (H : Hyp f g p) (z0 : ℝ × ℝ) : ∃ z, IsSol f g z ∧ z 0 = z0 := by
  obtain ⟨x, hx, hx0⟩ := Lemma3.exists_forward_solution H.hf.continuous H.hg H.hfe H.hgo H.hgp
    H.hFt z0
  obtain ⟨y, hyx, hy⟩ := Equiv.exists_two_sided_of_forward H.hV hx
  exact ⟨y, hy, (hyx 0 le_rfl).trans hx0⟩

/-- Uniqueness on a compact interval. -/
lemma eqOn_Icc (H : Hyp f g p) {z w : ℝ → ℝ × ℝ} {a b c : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (h f g (z t)) t)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (h f g (w t)) t) (hc : c ∈ Icc a b) (he : z c = w c) :
    ∀ t ∈ Icc a b, z t = w t := by
  intro t ht
  have := TuriMath.PoincareBendixson.Lemmas.IsSolOn.eqOn_of_eq (U := univ) isOpen_univ
    H.hV.contDiffOn hc (y := w) (z := z) (fun s hs => (hw s hs).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun s hs => (hz s hs).hasDerivWithinAt) he ht
  exact this

/-- Two solutions that meet are time-shifts of each other. -/
lemma shift_of_meet (H : Hyp f g p) {z w : ℝ → ℝ × ℝ} (hz : IsSol f g z) (hw : IsSol f g w)
    {s1 s2 : ℝ} (hs2 : 0 ≤ s2) (h21 : s2 ≤ s1) (he : z s1 = w s2) :
    ∀ t, 0 ≤ t → w t = z (t + (s1 - s2)) := by
  intro t ht
  have hzs : ∀ u ∈ Icc 0 (max t s2), HasDerivAt (fun u => z (u + (s1 - s2)))
      (h f g (z (u + (s1 - s2)))) u := fun u hu =>
    (hz _ (by linarith [hu.1])).comp_add_const u _
  have := eqOn_Icc H (z := w) (w := fun u => z (u + (s1 - s2))) (a := 0) (b := max t s2) (c := s2)
    (fun u hu => hw u hu.1) hzs ⟨hs2, le_max_right _ _⟩ (by simp [he]) t ⟨ht, le_max_left _ _⟩
  exact this

/-- Positive derivative: the function is below before and above after. -/
lemma cross_of_deriv_pos {φ : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt φ d t) (hpos : 0 < d) :
    ∃ δ > 0, (∀ s ∈ Ioo t (t + δ), φ t < φ s) ∧ ∀ s ∈ Ioo (t - δ) t, φ s < φ t := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt hpos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ, hH⟩ := hslope
  refine ⟨δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
  · have hd' : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
    have := hH hd' (ne_of_gt hs.1)
    rw [slope_def_field] at this
    have := (lt_div_iff₀ (by linarith [hs.1] : (0 : ℝ) < s - t)).1 this
    linarith
  · have hd' : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]; linarith [hs.1]
    have := hH hd' (ne_of_lt hs.2)
    rw [slope_def_field] at this
    have := (lt_div_iff_of_neg (by linarith [hs.2] : s - t < 0)).1 this
    linarith

lemma cross_of_deriv_neg {φ : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt φ d t) (hneg : d < 0) :
    ∃ δ > 0, (∀ s ∈ Ioo t (t + δ), φ s < φ t) ∧ ∀ s ∈ Ioo (t - δ) t, φ t < φ s := by
  obtain ⟨δ, hδ, h1, h2⟩ := cross_of_deriv_pos hd.neg (by linarith)
  exact ⟨δ, hδ, fun s hs => by have := h1 s hs; simp only [Pi.neg_apply] at this; linarith,
    fun s hs => by have := h2 s hs; simp only [Pi.neg_apply] at this; linarith⟩

/-- A function that crosses level `c` only downwards inside `[a, b]` cannot go back above it. -/
lemma no_up_on {θ : ℝ → ℝ} {a b c : ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hP : ∀ t ∈ Icc a b, θ t = c → ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), θ s < c)
    (hab : a ≤ b) (ha : θ a ≤ c) : θ b ≤ c := by
  by_contra hb
  rw [not_le] at hb
  set S : Set ℝ := Icc a b ∩ θ ⁻¹' Iic c with hS
  have hSc : IsClosed S := hθ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, ha⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨a, haS⟩ hbdd
  set s := sSup S
  have hsb : s < b := lt_of_le_of_ne hsS.1.2 (fun h => by rw [h] at hsS; exact absurd hsS.2 (not_le.2 hb))
  have hgt : ∀ t ∈ Ioc s b, c < θ t := by
    intro t ht
    by_contra h; rw [not_lt] at h
    exact absurd (le_csSup hbdd ⟨⟨hsS.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  have hθs : θ s = c := by
    refine le_antisymm hsS.2 ?_
    have hcl : θ s ∈ closure (θ '' Ioc s b) :=
      ContinuousWithinAt.mem_closure_image ((hθ s hsS.1).mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hsS.1.1 le_rfl)))
        (by rw [closure_Ioc hsb.ne]; exact ⟨le_rfl, hsb.le⟩)
    exact closure_minimal (s := θ '' Ioc s b) (t := Ici c)
      (by rintro _ ⟨t, ht, rfl⟩; exact (hgt t ht).le) isClosed_Ici hcl
  obtain ⟨δ, hδ, hafter⟩ := hP s hsS.1 hθs
  set t := min (s + δ / 2) b
  have hts : s < t := lt_min (by linarith) hsb
  have := hafter t ⟨hts, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have := hgt t ⟨hts, min_le_right _ _⟩
  linarith

/-- A full solution with `x ≡ 0` is the equilibrium. -/
lemma zero_of_fst_zero {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ)
    (hall : ∀ t, (γ t).1 = 0) : ∀ t, γ t = 0 := by
  intro t
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have hd0 : HasDerivAt (fun s => (γ s).1) 0 t := by
    have : (fun s => (γ s).1) = fun _ => (0 : ℝ) := funext hall
    rw [this]; exact hasDerivAt_const _ _
  have := hd.unique hd0
  simp only [h, ContinuousLinearMap.coe_fst', hall t, Lemma2.bigF_zero, sub_zero] at this
  exact Prod.ext (hall t) this

/-- A non-constant periodic orbit enters `x < 0`. -/
lemma periodic_has_neg (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) :
    ∃ t, (γ t).1 < 0 := by
  by_contra hall
  push Not at hall
  have hdy : ∀ t, HasDerivAt (fun s => (γ s).2) (-g (γ t).1) t := fun t =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have hgx : ∀ t, 0 ≤ g (γ t).1 := fun t => by
    rcases (hall t).eq_or_lt with h0 | h0
    · rw [← h0]; exact (H.hgo.map_zero).ge
    · exact (H.hgp _ h0).le
  have hanti : Antitone (fun s => (γ s).2) :=
    antitone_of_deriv_nonpos (fun t => (hdy t).differentiableAt) (fun t => by
      rw [(hdy t).deriv]; linarith [hgx t])
  have hconst : ∀ t, (γ t).2 = (γ 0).2 := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, |t| ≤ n * T := by
      obtain ⟨n, hn⟩ := Archimedean.arch |t| hT
      exact ⟨n, by simpa [nsmul_eq_mul] using hn⟩
    have e1 : (γ (n * T)).2 = (γ 0).2 := by rw [show γ (n * T) = γ 0 by simpa using hper.nat_mul_eq n]
    have e2 : (γ (-(n * T))).2 = (γ 0).2 := by
      have := (hper.nat_mul n) (-(n * T)); simp only [neg_add_cancel] at this; rw [← this]
    have a1 := hanti (show t ≤ n * T by linarith [le_abs_self t])
    have a2 := hanti (show -(n * T) ≤ t by linarith [neg_abs_le t])
    have hnT : (0 : ℝ) ≤ n * T := by positivity
    have a3 := hanti (show -(n * T) ≤ 0 by linarith)
    have a4 := hanti (show (0 : ℝ) ≤ n * T by positivity)
    simp only at a1 a2 a3 a4
    rcases le_total t 0 with ht | ht
    · have := hanti ht; simp only at this; linarith
    · have := hanti ht; simp only at this; linarith
  have hx0 : ∀ t, (γ t).1 = 0 := by
    intro t
    have hd0 : HasDerivAt (fun s => (γ s).2) 0 t := by
      have : (fun s => (γ s).2) = fun _ => (γ 0).2 := funext hconst
      rw [this]; exact hasDerivAt_const _ _
    have := (hdy t).unique hd0
    exact (Lemma2.g_eq_zero_iff H.hgo H.hgp).1 (neg_eq_zero.1 this)
  obtain ⟨a, b, hab⟩ := hnc
  exact hab (by rw [zero_of_fst_zero hγ hx0 a, zero_of_fst_zero hγ hx0 b])

/-- Data of the first half-turn of the solution from a point of the positive `y`-axis. -/
structure HalfTurn (f g : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (τ tc : ℝ) : Prop where
  tc_pos : 0 < tc
  tc_lt : tc < τ
  x_pos : ∀ t ∈ Ioo 0 τ, 0 < (z t).1
  x_end : (z τ).1 = 0
  y_end : (z τ).2 < 0
  s_pos : ∀ t ∈ Ico 0 tc, bigF f (z t).1 < (z t).2
  s_zero : (z tc).2 = bigF f (z tc).1
  s_neg : ∀ t ∈ Ioc tc τ, (z t).2 < bigF f (z t).1

/-- Left-limit argument: a function continuous at `τ` that is `> 0` on `(a, τ)` is `≥ 0` at `τ`. -/
lemma nonneg_of_left {φ : ℝ → ℝ} {a τ : ℝ} (haτ : a < τ) (hc : ContinuousAt φ τ)
    (hpos : ∀ t ∈ Ioo a τ, 0 < φ t) : 0 ≤ φ τ := by
  by_contra hneg; rw [not_le] at hneg
  obtain ⟨ε, hε, hH⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hneg))
  set t := τ - min ε (τ - a) / 2
  have h1 : 0 < min ε (τ - a) := lt_min hε (by linarith)
  have := hH (y := t) (by
    rw [Real.dist_eq, abs_of_neg (by simp only [t]; linarith)]
    simp only [t]; linarith [min_le_left ε (τ - a)])
  have := hpos t ⟨by simp only [t]; linarith [min_le_right ε (τ - a)], by simp only [t]; linarith⟩
  linarith

lemma s_hasDerivAt (H : Hyp f g p) {z : ℝ → ℝ × ℝ} {t : ℝ} (hz : HasDerivAt z (h f g (z t)) t) :
    HasDerivAt (fun u => (z u).2 - bigF f (z u).1)
      (-g (z t).1 - f (z t).1 * ((z t).2 - bigF f (z t).1)) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz
  have h3 := (Lemma2.bigF_hasDerivAt H.hf.continuous (z t).1).comp t h1
  convert h2.sub h3 using 1
  · rfl
  · simp [h]

lemma x_hasDerivAt {z : ℝ → ℝ × ℝ} {t : ℝ} (hz : HasDerivAt z (h f g (z t)) t) :
    HasDerivAt (fun u => (z u).1) ((z t).2 - bigF f (z t).1) t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz

lemma y_hasDerivAt {z : ℝ → ℝ × ℝ} {t : ℝ} (hz : HasDerivAt z (h f g (z t)) t) :
    HasDerivAt (fun u => (z u).2) (-g (z t).1) t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz

/-- **Half-turn.** -/
theorem exists_halfTurn (H : Hyp f g p) {α : ℝ} (hα : 0 < α) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z)
    (hz0 : z 0 = (0, α)) : ∃ τ tc, HalfTurn f g z τ tc := by
  have hzc : ∀ t, 0 ≤ t → ContinuousAt z t := fun t ht => (hz t ht).continuousAt
  have hxc : ∀ t, 0 ≤ t → ContinuousAt (fun u => (z u).1) t := fun t ht =>
    continuous_fst.continuousAt.comp (hzc t ht)
  -- `x > 0` right after `0`
  obtain ⟨δ0, hδ0, hstart, -⟩ := cross_of_deriv_pos (x_hasDerivAt (hz 0 le_rfl))
    (by rw [hz0]; simp [Lemma2.bigF_zero, hα])
  have hstart' : ∀ t ∈ Ioo 0 δ0, 0 < (z t).1 := fun t ht => by
    have := hstart t (by simpa using ht); simpa [hz0] using this
  -- the orbit does leave `x > 0`
  obtain ⟨t1, ht1, hxt1⟩ : ∃ t1, 0 < t1 ∧ (z t1).1 ≤ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨γ, hγ, ⟨T, hT, hper⟩, hnc, hΩ⟩ := Lemma5.omegaLim_periodic H.hf H.hg H.hfe H.hgo
      H.hgp H.hFt H.hp H.hneg hz.forward (by rw [hz0]; simp [hα.ne'])
    obtain ⟨t, ht⟩ := periodic_has_neg H hγ hT hper hnc
    have hq : γ t ∈ omegaLim z := by rw [hΩ]; exact ⟨t, rfl⟩
    rw [mem_omegaLim_iff, mapClusterPt_iff_frequently] at hq
    have hU : {w : ℝ × ℝ | w.1 < 0} ∈ 𝓝 (γ t) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds ht
    obtain ⟨u, hu1, hu2⟩ := ((hq _ hU).and_eventually (eventually_gt_atTop 0)).exists
    exact absurd (hall u hu2) (not_lt.2 (le_of_lt hu1))
  -- first return to `x = 0`
  set S : Set ℝ := Ici (δ0 / 2) ∩ (fun u => (z u).1) ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := by
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun t ht => (hxc t ?_).continuousWithinAt)
      isClosed_Ici isClosed_Iic
    exact le_trans (by positivity) (mem_Ici.1 ht)
  have ht1δ : δ0 ≤ t1 := by
    by_contra hlt; rw [not_le] at hlt
    exact absurd hxt1 (not_le.2 (hstart' t1 ⟨ht1, hlt⟩))
  have ht1S : t1 ∈ S := ⟨by simp only [mem_Ici]; linarith, hxt1⟩
  have hbdd : BddBelow S := ⟨δ0 / 2, fun t ht => ht.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem ⟨t1, ht1S⟩ hbdd
  have hτδ : δ0 ≤ τ := by
    by_contra hlt; rw [not_le] at hlt
    have h1 : δ0 / 2 ≤ τ := hτS.1
    have h2 : 0 < τ := by linarith
    exact absurd hτS.2 (not_le.2 (hstart' τ ⟨h2, hlt⟩))
  have hτpos : 0 < τ := by linarith
  have hxpos : ∀ t ∈ Ioo 0 τ, 0 < (z t).1 := by
    intro t ht
    by_cases h : t < δ0
    · exact hstart' t ⟨ht.1, h⟩
    · by_contra hle; rw [not_lt] at hle
      have : t ∈ S := ⟨by simp only [mem_Ici]; linarith [not_lt.1 h], hle⟩
      exact absurd (csInf_le hbdd this) (not_le.2 ht.2)
  have hxτ : (z τ).1 = 0 := le_antisymm hτS.2 (nonneg_of_left hτpos (hxc τ hτpos.le) hxpos)
  have hyτ : (z τ).2 < 0 := by
    rcases lt_trichotomy (z τ).2 0 with h1 | h1 | h1
    · exact h1
    · exfalso
      have hz0' : z τ = 0 := Prod.ext hxτ h1
      have := eqOn_Icc H (z := z) (w := fun _ => 0) (a := 0) (b := τ) (c := τ)
        (fun t ht => hz t ht.1) (fun t _ => by
          have e : h f g ((fun _ : ℝ => (0 : ℝ × ℝ)) t) = 0 := by
            ext <;> simp [h, Lemma2.bigF_zero, H.hgo.map_zero]
          rw [e]; exact hasDerivAt_const t (0 : ℝ × ℝ))
        ⟨hτpos.le, le_rfl⟩ hz0' 0 ⟨le_rfl, hτpos.le⟩
      rw [hz0] at this; simp at this; linarith
    · exfalso
      obtain ⟨δ, hδ, -, hbefore⟩ := cross_of_deriv_pos (x_hasDerivAt (hz τ hτpos.le))
        (by rw [hxτ, Lemma2.bigF_zero, sub_zero]; exact h1)
      set t := τ - min δ τ / 2
      have hm : 0 < min δ τ := lt_min hδ hτpos
      have := hbefore t ⟨by simp only [t]; linarith [min_le_left δ τ], by simp only [t]; linarith⟩
      have := hxpos t ⟨by simp only [t]; linarith [min_le_right δ τ], by simp only [t]; linarith⟩
      linarith
  -- the sign change of `s = y - F(x)`
  set s : ℝ → ℝ := fun u => (z u).2 - bigF f (z u).1 with hsdef
  have hsc : ∀ t, 0 ≤ t → ContinuousAt s t := fun t ht =>
    (s_hasDerivAt H (hz t ht)).continuousAt
  have hs0 : 0 < s 0 := by simp [hsdef, hz0, Lemma2.bigF_zero, hα]
  have hsτ : s τ < 0 := by simp [hsdef, hxτ, Lemma2.bigF_zero, hyτ]
  have hsdown : ∀ t ∈ Ioo 0 τ, s t = 0 → ∃ δ > 0, (∀ u ∈ Ioo t (t + δ), s u < 0) ∧
      ∀ u ∈ Ioo (t - δ) t, 0 < s u := by
    intro t ht hst
    have hd := s_hasDerivAt H (hz t ht.1.le)
    have : -g (z t).1 - f (z t).1 * ((z t).2 - bigF f (z t).1) < 0 := by
      have : (z t).2 - bigF f (z t).1 = 0 := hst
      rw [this, mul_zero, sub_zero]; linarith [H.hgp _ (hxpos t ht)]
    obtain ⟨δ, hδ, h1, h2⟩ := cross_of_deriv_neg hd this
    simp only [hsdef] at hst ⊢
    exact ⟨δ, hδ, fun u hu => by have := h1 u hu; linarith,
      fun u hu => by have := h2 u hu; linarith⟩
  set S2 : Set ℝ := Icc 0 τ ∩ s ⁻¹' Iic 0 with hS2
  have hS2c : IsClosed S2 := ContinuousOn.preimage_isClosed_of_isClosed
    (fun t ht => (hsc t ht.1).continuousWithinAt) isClosed_Icc isClosed_Iic
  have hτS2 : τ ∈ S2 := ⟨⟨hτpos.le, le_rfl⟩, hsτ.le⟩
  have hbdd2 : BddBelow S2 := ⟨0, fun t ht => ht.1.1⟩
  set tc := sInf S2 with htc
  have htcS : tc ∈ S2 := hS2c.csInf_mem ⟨τ, hτS2⟩ hbdd2
  have hspos : ∀ t ∈ Ico 0 tc, 0 < s t := by
    intro t ht
    by_contra hle; rw [not_lt] at hle
    have : t ∈ S2 := ⟨⟨ht.1, ht.2.le.trans htcS.1.2⟩, hle⟩
    exact absurd (csInf_le hbdd2 this) (not_le.2 ht.2)
  have htcpos : 0 < tc := by
    rcases htcS.1.1.eq_or_lt with h0 | h0
    · rw [← h0] at htcS; exact absurd htcS.2 (not_le.2 hs0)
    · exact h0
  have hstc : s tc = 0 := le_antisymm htcS.2
    (nonneg_of_left htcpos (hsc tc htcS.1.1) fun t ht => hspos t ⟨ht.1.le, ht.2⟩)
  have htcτ : tc < τ := lt_of_le_of_ne htcS.1.2 (fun h => by rw [h] at hstc; linarith)
  have hsneg : ∀ t ∈ Ioc tc τ, s t < 0 := by
    have hle : ∀ t ∈ Icc tc τ, s t ≤ 0 := by
      intro t ht
      refine no_up_on (a := tc) (fun u hu => (hsc u (htcpos.le.trans hu.1)).continuousWithinAt)
        (fun u hu hu0 => ?_) ht.1 hstc.le
      have hu' : u ∈ Ioo 0 τ := ⟨htcpos.trans_le hu.1, lt_of_le_of_ne (hu.2.trans ht.2)
        (fun h => by rw [h] at hu0; linarith)⟩
      obtain ⟨δ, hδ, h1, -⟩ := hsdown u hu' hu0
      exact ⟨δ, hδ, h1⟩
    intro t ht
    rcases (hle t ⟨ht.1.le, ht.2⟩).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have ht' : t ∈ Ioo 0 τ := ⟨htcpos.trans ht.1, lt_of_le_of_ne ht.2
        (fun h => by rw [h] at h1; linarith)⟩
      obtain ⟨δ, hδ, -, h2⟩ := hsdown t ht' h1
      set u := t - min δ (t - tc) / 2
      have hm : 0 < min δ (t - tc) := lt_min hδ (by linarith [ht.1])
      have := h2 u ⟨by simp only [u]; linarith [min_le_left δ (t - tc)], by simp only [u]; linarith⟩
      have := hle u ⟨by simp only [u]; linarith [min_le_right δ (t - tc)], by
        simp only [u]; linarith [ht.2]⟩
      linarith
  refine ⟨τ, tc, ⟨htcpos, htcτ, hxpos, hxτ, hyτ, fun t ht => ?_, ?_, fun t ht => ?_⟩⟩
  · have := hspos t ht; simp only [hsdef] at this; linarith
  · simp only [hsdef] at hstc; linarith
  · have := hsneg t ht; simp only [hsdef] at this; linarith

end TuriMath.LienardTheorem.Lemma6
