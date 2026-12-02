import Mathlib
import Theorems.LienardTheorem.A

/-!
# Lemma 4: orbits off the origin keep the origin out of their ω-limit set

For the Liénard system `ż = h f g z` with `f` even, `g` odd, `g > 0` on `x > 0`, and `F < 0` on
`(0, p)` (no `F'(0) < 0` assumption), a forward solution with `x 0 ≠ 0` never clusters at the
origin.

Proof: `V(x, y) = G(x) + y²/2` satisfies `V' = -g(x) F(x) ≥ 0` in the strip `|x| < p`. A sublevel
set `{V < c}` with `c ≤ G(p)` lies in the strip, so the orbit cannot enter it from outside; as
`V (x 0) > 0`, `V (x t) ≥ min (V (x 0)) (G p) > 0` for all `t ≥ 0`.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma4

open TuriMath.LienardTheorem.A

/-- `G(x) = ∫₀ˣ g`. -/
noncomputable def bigG (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..x, g ξ

/-- Lyapunov function `V(x, y) = G(x) + y²/2`. -/
noncomputable def V (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := bigG g z.1 + z.2 ^ 2 / 2

variable {f g : ℝ → ℝ}

lemma bigG_hasDerivAt (hg : Continuous g) (x : ℝ) : HasDerivAt (bigG g) (g x) x :=
  (hg.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma bigG_continuous (hg : Continuous g) : Continuous (bigG g) :=
  continuous_iff_continuousAt.2 fun x => (bigG_hasDerivAt hg x).continuousAt

lemma bigG_even (hgo : Function.Odd g) (x : ℝ) : bigG g (-x) = bigG g x := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun ξ => g ξ)
  simp only [neg_zero] at h1
  have h2 : ∫ ξ in (0 : ℝ)..x, g (-ξ) = -∫ ξ in (0 : ℝ)..x, g ξ := by
    simp only [hgo _]
    exact intervalIntegral.integral_neg
  unfold bigG
  rw [intervalIntegral.integral_symm, ← h1, h2, neg_neg]

lemma bigG_pos (hg : Continuous g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    {x : ℝ} (hx : x ≠ 0) : 0 < bigG g x := by
  rcases hx.lt_or_gt with h | h
  · rw [← neg_neg x, bigG_even hgo]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun ξ hξ => hgp ξ hξ.1) (by linarith)
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable _ _)
      (fun ξ hξ => hgp ξ hξ.1) h

lemma bigG_ge (hg : Continuous g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    {p x : ℝ} (hp : 0 < p) (hx : p ≤ |x|) : bigG g p ≤ bigG g x := by
  have key : ∀ y : ℝ, p ≤ y → bigG g p ≤ bigG g y := by
    intro y hy
    have : bigG g y - bigG g p = ∫ ξ in p..y, g ξ := by
      unfold bigG
      rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)]
    have h0 : 0 ≤ ∫ ξ in p..y, g ξ :=
      intervalIntegral.integral_nonneg hy fun ξ hξ => (hgp ξ (by linarith [hξ.1])).le
    linarith
  rcases le_abs'.1 hx with h | h
  · rw [← neg_neg x, bigG_even hgo]
    exact key _ (by linarith)
  · exact key _ h

lemma bigF_odd (hfe : Function.Even f) (x : ℝ) : bigF f (-x) = -bigF f x := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun ξ => f ξ)
  simp only [neg_zero] at h1
  have h2 : ∫ ξ in (0 : ℝ)..x, f (-ξ) = ∫ ξ in (0 : ℝ)..x, f ξ := by
    simp only [hfe _]
  unfold bigF
  rw [intervalIntegral.integral_symm, ← h1, h2]

lemma V_continuous (hg : Continuous g) : Continuous (V g) := by
  unfold V
  have := bigG_continuous hg
  fun_prop

lemma V_zero : V g 0 = 0 := by simp [V, bigG]

lemma V_pos (hg : Continuous g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < V g z := by
  unfold V
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    have : bigG g z.1 = 0 := by simp [h1, bigG]
    rw [this]; positivity
  · have := bigG_pos hg hgp hgo h1
    positivity

lemma abs_lt_of_V_lt (hg : Continuous g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    {p : ℝ} (hp : 0 < p) {z : ℝ × ℝ} (hz : V g z < bigG g p) : |z.1| < p := by
  by_contra hcon
  have := bigG_ge hg hgp hgo hp (not_lt.1 hcon)
  unfold V at hz
  nlinarith [sq_nonneg z.2]

lemma gF_nonpos (hfe : Function.Even f) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) (hgo : Function.Odd g)
    {p : ℝ} (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0) {x : ℝ} (hx : |x| < p) :
    g x * bigF f x ≤ 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : 0 < g (-x) := hgp _ (by linarith)
    have h2 : bigF f (-x) < 0 := hF _ (by linarith) (by rw [abs_of_neg h] at hx; exact hx)
    have h3 : g x = -g (-x) := by rw [hgo]; simp
    have h4 : bigF f x = -bigF f (-x) := by rw [bigF_odd hfe]; simp
    rw [h3, h4]; nlinarith
  · subst h; simp [bigF]
  · have := hgp x h
    have := hF x h (by rw [abs_of_pos h] at hx; exact hx)
    nlinarith

/-- Along a forward solution, `V` never drops below `min (V (x 0)) (G p)`. -/
theorem V_ge_min
    (hg1 : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g)
    (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0)
    {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution (h f g) x) :
    ∀ t : ℝ, 0 ≤ t → min (V g (x 0)) (bigG g p) ≤ V g (x t) := by
  have hg : Continuous g := hg1.continuous
  set φ : ℝ → ℝ := fun t => V g (x t) with hφ
  -- derivative of `φ` along the orbit
  have hder : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt φ (-(g (x t).1 * bigF f (x t).1)) (Ici 0) t := by
    intro t ht
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t ht)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t (hx t ht)
    have h3 := (bigG_hasDerivAt hg (x t).1).comp_hasDerivWithinAt t h1
    have h4 := (h2.pow 2).div_const 2
    have h5 := h3.add h4
    refine h5.congr_deriv ?_
    simp only [h, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp]
    norm_num
    ring
  have hcont : ContinuousOn φ (Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  set c : ℝ := min (V g (x 0)) (bigG g p) with hc
  have hcp : c ≤ bigG g p := min_le_right _ _
  have hcx : c ≤ φ 0 := min_le_left _ _
  have hall : ∀ t : ℝ, 0 ≤ t → c ≤ φ t := by
    intro t2 ht2
    by_contra hlt
    rw [not_le] at hlt
    set S : Set ℝ := Icc 0 t2 ∩ φ ⁻¹' Ici c with hS
    have hSc : IsClosed S :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht2⟩, hcx⟩
    have hbdd : BddAbove S := ⟨t2, fun t ht => ht.1.2⟩
    have hsS : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
    set s := sSup S with hs
    have hs0 : 0 ≤ s := hsS.1.1
    have hst2 : s < t2 := by
      refine lt_of_le_of_ne hsS.1.2 ?_
      intro h; rw [h] at hsS; exact absurd hsS.2 (not_le.2 hlt)
    have hout : ∀ t ∈ Ioc s t2, φ t < c := by
      intro t ht
      by_contra hct
      rw [not_lt] at hct
      have : t ∈ S := ⟨⟨hs0.trans ht.1.le, ht.2⟩, hct⟩
      exact absurd (le_csSup hbdd this) (not_le.2 ht.1)
    have hmono : MonotoneOn φ (Icc s t2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s t2)
        (hcont.mono fun t ht => hs0.trans ht.1) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := hs0.trans_lt ht.1
        exact ((hder t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).differentiableAt
          |>.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := hs0.trans_lt ht.1
        rw [((hder t ht0.le).hasDerivAt (Ici_mem_nhds ht0)).deriv]
        have hv : V g (x t) < bigG g p := (hout t ⟨ht.1, ht.2.le⟩).trans_le hcp
        have := gF_nonpos hfe hgp hgo hF (abs_lt_of_V_lt hg hgp hgo hp hv)
        linarith
    have := hmono ⟨le_rfl, hst2.le⟩ ⟨hst2.le, le_rfl⟩ hst2.le
    have h5 : c ≤ φ s := hsS.2
    linarith
  exact hall

theorem origin_not_mem_omegaLim
    (hg1 : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g)
    (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0)
    {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution (h f g) x) (hx0 : x 0 ≠ 0) :
    (0 : ℝ × ℝ) ∉ omegaLim x := by
  have hg : Continuous g := hg1.continuous
  set c : ℝ := min (V g (x 0)) (bigG g p) with hc
  have hc0 : 0 < c := lt_min (V_pos hg hgp hgo hx0) (bigG_pos hg hgp hgo hp.ne')
  have hall := V_ge_min hg1 hfe hgo hgp hp hF hx
  intro hmem
  rw [mem_omegaLim_iff, mapClusterPt_iff_frequently] at hmem
  have hU : {z : ℝ × ℝ | V g z < c} ∈ 𝓝 (0 : ℝ × ℝ) :=
    ((V_continuous hg).isOpen_preimage _ isOpen_Iio).mem_nhds (by show V g 0 < c; rw [V_zero]; exact hc0)
  obtain ⟨t, ht, ht0⟩ := ((hmem _ hU).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
  exact absurd (hall t ht0) (not_le.2 ht)

end TuriMath.LienardTheorem.Lemma4
