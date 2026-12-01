import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Lemmas.OriginRepeller

/-!
# Lemma 3 (a priori bound): solutions of the Liénard system stay in a ball

Uses only: `f`, `g` continuous, `f` even, `g` odd, `g > 0` on `x > 0`, `F → ∞`.
The key is the modified Lyapunov function `W(x, y) = G(x) + y²/2 - A(x) arctan y`, where `A' = ρ` is
a small bump supported in `|x| ≤ 2q` (`q` chosen so that `F ≥ 1` for `x ≥ q`). `W` is a bounded
perturbation of `V = G + y²/2`, and `Ẇ ≤ 0` outside a compact set.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma3

open TuriMath.LienardTheorem.A TuriMath.LienardTheorem.Lemma4

/-- Barrier lemma: if `φ` is continuous on `[0,T]`, starts `≤ m`, and is non-increasing whenever it
is above `m`, then it stays `≤ m`. -/
lemma barrier {φ d : ℝ → ℝ} {T m : ℝ} (hc : ContinuousOn φ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt φ (d t) t) (hneg : ∀ t ∈ Ioo 0 T, m < φ t → d t ≤ 0)
    (h0 : φ 0 ≤ m) : ∀ t ∈ Icc 0 T, φ t ≤ m := by
  intro t2 ht2
  by_contra hlt
  rw [not_le] at hlt
  set S : Set ℝ := Icc 0 t2 ∩ φ ⁻¹' Iic m with hS
  have hSc : IsClosed S :=
    (hc.mono (Icc_subset_Icc le_rfl ht2.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht2.1⟩, h0⟩
  have hbdd : BddAbove S := ⟨t2, fun t ht => ht.1.2⟩
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  set s := sSup S with hs
  have hs0 : 0 ≤ s := hsS.1.1
  have hst2 : s < t2 := by
    refine lt_of_le_of_ne hsS.1.2 ?_
    intro h; rw [h] at hsS; exact absurd hsS.2 (not_le.2 hlt)
  have hout : ∀ t ∈ Ioc s t2, m < φ t := by
    intro t ht
    by_contra hct
    rw [not_lt] at hct
    have : t ∈ S := ⟨⟨hs0.trans ht.1.le, ht.2⟩, hct⟩
    exact absurd (le_csSup hbdd this) (not_le.2 ht.1)
  have hanti : AntitoneOn φ (Icc s t2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t2)
      (hc.mono fun t ht => ⟨hs0.trans ht.1, ht.2.trans ht2.2⟩) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨hs0.trans_lt ht.1, ht.2.trans_le ht2.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo 0 T := ⟨hs0.trans_lt ht.1, ht.2.trans_le ht2.2⟩
      rw [(hd t ht').deriv]
      exact hneg t ht' (hout t ⟨ht.1, ht.2.le⟩)
  have := hanti ⟨le_rfl, hst2.le⟩ ⟨hst2.le, le_rfl⟩ hst2.le
  have h5 : φ s ≤ m := hsS.2
  linarith

/-- The bump `ρ`: equal to `ε` on `|x| ≤ q`, `0` for `|x| ≥ 2q`, values in `[0, ε]`. -/
noncomputable def rho (q ε : ℝ) (x : ℝ) : ℝ := ε * max 0 (min 1 (2 - |x| / q))

lemma rho_continuous (q ε : ℝ) : Continuous (rho q ε) := by
  unfold rho; fun_prop

lemma rho_nonneg {q ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ rho q ε x :=
  mul_nonneg hε (le_max_left _ _)

lemma rho_le {q ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : rho q ε x ≤ ε := by
  unfold rho
  have : max 0 (min 1 (2 - |x| / q)) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  nlinarith

lemma rho_of_le {q ε : ℝ} (hq : 0 < q) {x : ℝ} (hx : |x| ≤ q) : rho q ε x = ε := by
  unfold rho
  have : |x| / q ≤ 1 := (div_le_one hq).2 hx
  have h1 : (1 : ℝ) ≤ 2 - |x| / q := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]

lemma rho_of_ge {q ε : ℝ} (hq : 0 < q) {x : ℝ} (hx : 2 * q ≤ |x|) : rho q ε x = 0 := by
  unfold rho
  have : 2 ≤ |x| / q := by rw [le_div_iff₀ hq]; linarith
  have h1 : min 1 (2 - |x| / q) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h1, mul_zero]

/-- `A(x) = ∫₀ˣ ρ`. -/
noncomputable def bigA (q ε : ℝ) (x : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..x, rho q ε ξ

lemma bigA_hasDerivAt (q ε x : ℝ) : HasDerivAt (bigA q ε) (rho q ε x) x :=
  ((rho_continuous q ε).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma bigA_abs_le {q ε : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) (x : ℝ) : |bigA q ε x| ≤ ε * (2 * q) := by
  have hb : ∀ ξ, ‖rho q ε ξ‖ ≤ ε := fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rho_nonneg hε ξ)]; exact rho_le hε ξ
  have hsmall : ∀ y : ℝ, |y| ≤ 2 * q → |bigA q ε y| ≤ ε * (2 * q) := by
    intro y hy
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (f := rho q ε) (C := ε) (fun ξ _ => hb ξ)
    unfold bigA
    rw [Real.norm_eq_abs, sub_zero] at this
    calc _ ≤ ε * |y| := this
      _ ≤ ε * (2 * q) := by gcongr
  by_cases hx : |x| ≤ 2 * q
  · exact hsmall x hx
  · rw [not_le] at hx
    have hz : ∀ a b : ℝ, 2 * q ≤ a → 2 * q ≤ b → ∫ ξ in a..b, rho q ε ξ = 0 := by
      intro a b ha hb'
      have : ∫ ξ in a..b, rho q ε ξ = ∫ ξ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro ξ hξ
        have : min a b ≤ ξ := hξ.1
        have hmin : 2 * q ≤ min a b := le_min ha hb'
        exact rho_of_ge hq (by rw [abs_of_nonneg (by linarith [show 0 < q from hq])]; linarith)
      rw [this]; simp
    have hz' : ∀ a b : ℝ, a ≤ -(2 * q) → b ≤ -(2 * q) → ∫ ξ in a..b, rho q ε ξ = 0 := by
      intro a b ha hb'
      have : ∫ ξ in a..b, rho q ε ξ = ∫ ξ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro ξ hξ
        have : ξ ≤ max a b := hξ.2
        have hmax : max a b ≤ -(2 * q) := max_le ha hb'
        exact rho_of_ge hq (by rw [abs_of_nonpos (by linarith [show 0 < q from hq])]; linarith)
      rw [this]; simp
    rcases lt_abs.1 hx with h | h
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := 2 * q) (c := x) ((rho_continuous q ε).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((rho_continuous q ε).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      have : bigA q ε x = bigA q ε (2 * q) := by
        unfold bigA
        rw [← hsplit, hz (2 * q) x le_rfl h.le, add_zero]
      rw [this]
      exact hsmall _ (by rw [abs_of_pos (by linarith)])
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := -(2 * q)) (c := x) ((rho_continuous q ε).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((rho_continuous q ε).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      have : bigA q ε x = bigA q ε (-(2 * q)) := by
        unfold bigA
        rw [← hsplit, hz' (-(2 * q)) x le_rfl (by linarith), add_zero]
      rw [this]
      exact hsmall _ (by rw [abs_neg, abs_of_pos (by linarith)])


/-! ### Real-variable inequalities -/

lemma arctan_mul_nonneg {y F0 : ℝ} (h : |F0| ≤ |y|) : 0 ≤ Real.arctan y * (y - F0) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    exact mul_nonneg (Real.arctan_nonneg.2 hy) (by linarith [le_abs_self F0])
  · rw [abs_of_neg hy] at h
    have h1 : Real.arctan y ≤ 0 := by
      have := Real.arctan_nonneg.2 (neg_nonneg.2 hy.le)
      rw [Real.arctan_neg] at this; linarith
    have h2 : y - F0 ≤ 0 := by linarith [neg_abs_le F0]
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

lemma arctan_mul_ge {y F0 C : ℝ} (h1 : 1 ≤ |y|) (hF : |F0| ≤ C) (hC : C ≤ |y|) :
    (|y| - C) / 2 ≤ Real.arctan y * (y - F0) := by
  have hpi := Real.pi_gt_three
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h1 hC ⊢
    have ha : 1 / 2 ≤ Real.arctan y := by
      have := Real.arctan_le_arctan_iff (x := 1) (y := y) |>.2 h1
      rw [Real.arctan_one] at this; linarith
    have hb : y - C ≤ y - F0 := by linarith [le_abs_self F0]
    nlinarith
  · rw [abs_of_neg hy] at h1 hC ⊢
    have ha : Real.arctan y ≤ -(1 / 2) := by
      have := Real.arctan_le_arctan_iff (x := y) (y := -1) |>.2 (by linarith)
      rw [Real.arctan_neg, Real.arctan_one] at this; linarith
    have hb : -y - C ≤ F0 - y := by linarith [neg_abs_le F0]
    nlinarith

/-- The pointwise derivative of `W` along the flow. -/
noncomputable def Dfun (f g : ℝ → ℝ) (q ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(g z.1 * bigF f z.1) - rho q ε z.1 * (Real.arctan z.2 * (z.2 - bigF f z.1)) +
    bigA q ε z.1 * g z.1 / (1 + z.2 ^ 2)

lemma Dfun_nonpos_far {f g : ℝ → ℝ} {q ε : ℝ} (hε : 0 ≤ ε) (hq : 0 < q)
    (hA : ∀ x, |bigA q ε x| ≤ 1 / 2)
    (hgF : ∀ x : ℝ, q ≤ |x| → |g x| ≤ g x * bigF f x)
    {C : ℝ} (hC : ∀ x : ℝ, |x| ≤ 2 * q → |bigF f x| ≤ C)
    {z : ℝ × ℝ} (hz : 2 * q ≤ |z.1| ∨ C ≤ |z.2|) (hq1 : q ≤ |z.1|) :
    Dfun f g q ε z ≤ 0 := by
  obtain ⟨x, y⟩ := z
  simp only at hz hq1
  unfold Dfun
  simp only
  have hr := rho_nonneg (q := q) hε x
  have hsign : 0 ≤ rho q ε x * (Real.arctan y * (y - bigF f x)) := by
    by_cases hx : 2 * q ≤ |x|
    · rw [rho_of_ge hq hx]; simp
    · rw [not_le] at hx
      have hy : C ≤ |y| := hz.resolve_left (not_le.2 hx)
      exact mul_nonneg hr (arctan_mul_nonneg ((hC x hx.le).trans hy))
  have h1 := hgF x hq1
  have h2 : |bigA q ε x * g x / (1 + y ^ 2)| ≤ |g x| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 + y ^ 2)]
    have := hA x
    have hg0 := abs_nonneg (g x)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg y]
  linarith [le_abs_self (bigA q ε x * g x / (1 + y ^ 2)), abs_nonneg (g x)]


lemma Dfun_nonpos_strip {f g : ℝ → ℝ} {q ε : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hA : ∀ x, |bigA q ε x| ≤ 1 / 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hCF : ∀ x : ℝ, |x| ≤ 2 * q → |bigF f x| ≤ C)
    (hCg : ∀ x : ℝ, |x| ≤ 2 * q → |g x| ≤ C)
    {z : ℝ × ℝ} (hx : |z.1| ≤ q) (hy : 1 ≤ |z.2| ∧ C ≤ |z.2| ∧ 2 * (C * C + C + 1) ≤ ε * (|z.2| - C)) :
    Dfun f g q ε z ≤ 0 := by
  obtain ⟨x, y⟩ := z
  simp only at hx hy
  obtain ⟨hy1, hyC, hyε⟩ := hy
  unfold Dfun
  simp only
  rw [rho_of_le hq hx]
  have hx2 : |x| ≤ 2 * q := by linarith
  have hF := hCF x hx2
  have hg := hCg x hx2
  have h1 : g x * bigF f x ≥ -(C * C) := by
    have : |g x * bigF f x| ≤ C * C := by
      rw [abs_mul]; exact mul_le_mul hg hF (abs_nonneg _) hC0
    linarith [neg_abs_le (g x * bigF f x)]
  have h2 : |bigA q ε x * g x / (1 + y ^ 2)| ≤ C / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 + y ^ 2)]
    have := hA x
    have hg0 := abs_nonneg (g x)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg y, abs_nonneg (bigA q ε x)]
  have h3 := arctan_mul_ge hy1 hF hyC
  have h4 : ε * ((|y| - C) / 2) ≤ ε * (Real.arctan y * (y - bigF f x)) :=
    mul_le_mul_of_nonneg_left h3 hε.le
  nlinarith [le_abs_self (bigA q ε x * g x / (1 + y ^ 2))]


/-! ### The Lyapunov function -/

section Main

variable {f g : ℝ → ℝ}

lemma bigF_hasDerivAt (hf : Continuous f) (x : ℝ) : HasDerivAt (bigF f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma bigF_continuous (hf : Continuous f) : Continuous (bigF f) :=
  continuous_iff_continuousAt.2 fun x => (bigF_hasDerivAt hf x).continuousAt

lemma bigG_nonneg (hg : Continuous g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    (x : ℝ) : 0 ≤ bigG g x := by
  by_cases hx : x = 0
  · simp [hx, bigG]
  · exact (bigG_pos hg hgp hgo hx).le

/-- `W(z) = V(z) - A(x) arctan y`. -/
noncomputable def Wf (g : ℝ → ℝ) (q ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  V g z - bigA q ε z.1 * Real.arctan z.2

lemma Wf_continuous (hg : Continuous g) (q ε : ℝ) : Continuous (Wf g q ε) := by
  have h1 : Continuous (bigA q ε) :=
    continuous_iff_continuousAt.2 fun x => (bigA_hasDerivAt q ε x).continuousAt
  have := V_continuous hg
  unfold Wf
  fun_prop

lemma Wf_hasDerivAt (hg : Continuous g) (q ε : ℝ) {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (h f g (z t)) t) :
    HasDerivAt (fun t => Wf g q ε (z t)) (Dfun f g q ε (z t)) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz
  have h3 := (bigG_hasDerivAt hg (z t).1).comp t h1
  have h4 := (h2.pow 2).div_const 2
  have h5 := (bigA_hasDerivAt q ε (z t).1).comp t h1
  have h6 := h2.arctan
  have h7 := (h3.add h4).sub (h5.mul h6)
  refine h7.congr_deriv ?_
  simp only [h, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp, Dfun]
  field_simp
  ring

lemma exists_q (hFt : Tendsto (bigF f) atTop atTop) :
    ∃ q : ℝ, 0 < q ∧ ∀ x, q ≤ x → 1 ≤ bigF f x := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hFt.eventually_ge_atTop 1)
  exact ⟨max X 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx => hX x (le_trans (le_max_left _ _) hx)⟩

lemma gF_out (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {q : ℝ} (hq0 : 0 < q) (hq : ∀ x, q ≤ x → 1 ≤ bigF f x) {x : ℝ} (hx : q ≤ |x|) :
    |g x| ≤ g x * bigF f x := by
  rcases le_abs'.1 hx with h | h
  · have h1 : 0 < g (-x) := hgp _ (by linarith)
    have h2 := hq (-x) (by linarith)
    have h3 : g x = -g (-x) := by rw [hgo]; simp
    have h4 : bigF f x = -bigF f (-x) := by rw [bigF_odd hfe]; simp
    rw [h3, h4, abs_neg, abs_of_pos h1]
    nlinarith
  · have h1 := hgp x (by linarith)
    have h2 := hq x h
    rw [abs_of_pos h1]
    nlinarith


/-- **A priori bound.** Every solution on `[0,T]` starting at `z0` stays in a ball whose radius
depends only on `z0` (not on `T`). -/
theorem forward_bound (hf : Continuous f) (hg : Continuous g) (hfe : Function.Even f)
    (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    (hFt : Tendsto (bigF f) atTop atTop) (z0 : ℝ × ℝ) :
    ∃ R : ℝ, ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt z (h f g (z t)) t) → z 0 = z0 →
      ∀ t ∈ Icc 0 T, |(z t).1| ≤ R ∧ |(z t).2| ≤ R := by
  obtain ⟨q, hq0, hq⟩ := exists_q hFt
  set ε : ℝ := 1 / (4 * q) with hεdef
  have hε : 0 < ε := by positivity
  have hA : ∀ x, |bigA q ε x| ≤ 1 / 2 := fun x => by
    have := bigA_abs_le hε.le hq0 x
    have h2 : ε * (2 * q) = 1 / 2 := by rw [hεdef]; field_simp; norm_num
    linarith
  have hFc := bigF_continuous hf
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := -(2 * q)) (b := 2 * q)).exists_bound_of_continuousOn
    hFc.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := -(2 * q)) (b := 2 * q)).exists_bound_of_continuousOn
    hg.continuousOn
  set C : ℝ := max (max C1 C2) 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCF : ∀ x : ℝ, |x| ≤ 2 * q → |bigF f x| ≤ C := fun x hx => by
    have := hC1 x (abs_le.1 hx |> fun h => ⟨h.1, h.2⟩)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCg : ∀ x : ℝ, |x| ≤ 2 * q → |g x| ≤ C := fun x hx => by
    have := hC2 x (abs_le.1 hx |> fun h => ⟨h.1, h.2⟩)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  set Y0 : ℝ := C + 1 + 2 * (C * C + C + 1) / ε with hY0
  have hY0aux : 0 ≤ 2 * (C * C + C + 1) / ε := by positivity
  have hY1 : 1 ≤ Y0 := by rw [hY0]; linarith
  have hCY : C ≤ Y0 := by rw [hY0]; linarith
  have hgF := fun x (hx : q ≤ |x|) => gF_out hfe hgo hgp hq0 hq hx
  -- derivative sign outside the compact box
  have hD : ∀ w : ℝ × ℝ, ¬ (|w.1| ≤ 2 * q ∧ |w.2| ≤ Y0) → Dfun f g q ε w ≤ 0 := by
    intro w hw
    rw [not_and_or, not_le, not_le] at hw
    by_cases h1 : q ≤ |w.1|
    · refine Dfun_nonpos_far hε.le hq0 hA hgF hCF ?_ h1
      rcases hw with h | h
      · exact Or.inl h.le
      · exact Or.inr (by linarith)
    · rw [not_le] at h1
      have hy : Y0 < |w.2| := by
        rcases hw with h | h
        · exfalso; linarith
        · exact h
      refine Dfun_nonpos_strip hε hq0 hA hC0 hCF hCg h1.le ⟨?_, ?_, ?_⟩
      · linarith
      · linarith
      · have h3 : 2 * (C * C + C + 1) / ε < |w.2| - C := by rw [hY0] at hy; linarith
        rw [div_lt_iff₀ hε] at h3
        nlinarith
  -- bound `W` on the box
  have hWc := Wf_continuous hg q ε
  obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := -(2 * q)) (b := 2 * q)).prod
    (isCompact_Icc (a := -Y0) (b := Y0))).exists_bound_of_continuousOn hWc.continuousOn
  set m : ℝ := max (Wf g q ε z0) Mb with hm
  -- `|A arctan| ≤ 1`
  have hAat : ∀ w : ℝ × ℝ, |bigA q ε w.1 * Real.arctan w.2| ≤ 1 := by
    intro w
    rw [abs_mul]
    have h1 := hA w.1
    have h2 : |Real.arctan w.2| ≤ 2 := by
      rw [abs_le]
      have := Real.arctan_lt_pi_div_two w.2
      have := Real.neg_pi_div_two_lt_arctan w.2
      have := Real.pi_le_four
      constructor <;> linarith
    nlinarith [abs_nonneg (bigA q ε w.1), abs_nonneg (Real.arctan w.2)]
  refine ?_
  -- the statements for a given solution
  have hWbd : ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt z (h f g (z t)) t) → z 0 = z0 →
      ∀ t ∈ Icc 0 T, Wf g q ε (z t) ≤ m := by
    intro T z hzc hzd hz0
    refine barrier (φ := fun t => Wf g q ε (z t)) (d := fun t => Dfun f g q ε (z t)) (T := T)
      (hWc.comp_continuousOn hzc) (fun t ht => Wf_hasDerivAt hg q ε (hzd t ht)) ?_ ?_
    · intro t ht hlt
      apply hD
      rintro ⟨h1, h2⟩
      have := hMb (z t) ⟨⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩, ⟨(abs_le.1 h2).1, (abs_le.1 h2).2⟩⟩
      rw [Real.norm_eq_abs] at this
      have h4 : Wf g q ε (z t) ≤ m := (le_abs_self _).trans (this.trans (le_max_right _ _))
      linarith
    · simp [hz0, hm]
  have hybd : ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt z (h f g (z t)) t) → z 0 = z0 →
      ∀ t ∈ Icc 0 T, |(z t).2| ≤ 2 * |m + 1| + 1 := by
    intro T z hzc hzd hz0 t ht
    have h1 := hWbd T z hzc hzd hz0 t ht
    have h2 := hAat (z t)
    have h3 := bigG_nonneg hg hgp hgo (z t).1
    have h4 : (z t).2 ^ 2 ≤ 2 * (m + 1) := by
      unfold Wf V at h1
      linarith [le_abs_self (bigA q ε (z t).1 * Real.arctan (z t).2),
        neg_abs_le (bigA q ε (z t).1 * Real.arctan (z t).2)]
    by_contra hcon
    rw [not_le] at hcon
    have : 1 ≤ |(z t).2| := by linarith [abs_nonneg (m + 1)]
    nlinarith [sq_abs (z t).2, le_abs_self (m + 1)]
  set Yb : ℝ := 2 * |m + 1| + 1 with hYb
  obtain ⟨X2, hX2⟩ := eventually_atTop.1 (hFt.eventually_ge_atTop (Yb + 1))
  set m1 : ℝ := max |z0.1| X2 with hm1
  refine ⟨max m1 Yb, fun T z hzc hzd hz0 => ?_⟩
  have hxc : ContinuousOn (fun t => (z t).1) (Icc 0 T) := continuous_fst.comp_continuousOn hzc
  have hxd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => (z t).1) ((z t).2 - bigF f (z t).1) t := by
    intro t ht
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t (hzd t ht)
    exact this.congr_deriv (by simp [h])
  have hup := barrier (φ := fun t => (z t).1) (d := fun t => (z t).2 - bigF f (z t).1) (T := T)
    (m := m1) hxc hxd (by
      intro t ht hlt
      have hy := hybd T z hzc hzd hz0 t ⟨ht.1.le, ht.2.le⟩
      have hF := hX2 (z t).1 ((le_max_right _ _).trans hlt.le)
      have := (abs_le.1 hy).2
      linarith) (by simp [hz0, hm1]; exact Or.inl (le_abs_self _))
  have hlo := barrier (φ := fun t => -(z t).1) (d := fun t => -((z t).2 - bigF f (z t).1)) (T := T)
    (m := m1) hxc.neg (fun t ht => (hxd t ht).neg) (by
      intro t ht hlt
      have hy := hybd T z hzc hzd hz0 t ⟨ht.1.le, ht.2.le⟩
      have hF := hX2 (-(z t).1) ((le_max_right _ _).trans hlt.le)
      rw [bigF_odd hfe] at hF
      have := (abs_le.1 hy).1
      linarith) (by simp [hz0, hm1]; exact Or.inl (neg_le_abs _))
  intro t ht
  have h1 := hup t ht
  have h2 := hlo t ht
  have h3 := hybd T z hzc hzd hz0 t ht
  refine ⟨abs_le.2 ⟨by linarith, h1⟩ |>.trans (le_max_left _ _), h3.trans (le_max_right _ _)⟩

end Main

end TuriMath.LienardTheorem.Lemma3
