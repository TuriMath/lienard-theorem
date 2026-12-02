import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Lemmas.PeriodicExists
import Theorems.LienardTheorem.PB.Jordan.Proof.Log
import Theorems.LienardTheorem.Equiv

/-!
# Lemma 5 (part 2): every periodic orbit surrounds the origin

Winding-number argument.
* Along a periodic orbit, a continuous argument `θ` crosses the levels `π/2 + mπ` (the `y`-axis)
  only downwards, because `ẋ = y` on the `y`-axis (`theta_down`, `no_up`). So it cannot return to
  its start without leaving a half-plane `x > 0` or `x < 0`, and inside one of those `y` is strictly
  monotone (`ẏ = -g(x)`). Hence the winding number around the origin is non-zero (`winding_ne`).
* If the origin were in the unbounded component of `ℝ² \ Γ`, a path from the origin to a far
  point avoiding `Γ` would carry the winding number to that of a far point, which is zero.
-/

open Filter Set Topology Complex
open TuriMath.JordanCurveTheorem.Aux (exists_log eq_of_exp_eq)

namespace TuriMath.LienardTheorem.Lemma5

open TuriMath.LienardTheorem.A

/-- The plane `ℝ × ℝ` as `ℂ`. -/
def toC (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

lemma toC_continuous : Continuous toC :=
  Complex.equivRealProdCLM.symm.continuous

@[simp] lemma toC_re (z : ℝ × ℝ) : (toC z).re = z.1 := rfl
@[simp] lemma toC_im (z : ℝ × ℝ) : (toC z).im = z.2 := rfl

lemma toC_eq_zero {z : ℝ × ℝ} : toC z = 0 ↔ z = 0 := by
  constructor
  · intro h; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · rintro rfl; rfl

/-- A continuous function cannot cross a level from below if it crosses every such level only
downwards. -/
lemma no_up {θ : ℝ → ℝ} (hθ : Continuous θ) {P : ℝ → Prop}
    (hP : ∀ t, P (θ t) → ∃ δ > 0, (∀ s ∈ Ioo t (t + δ), θ s < θ t) ∧
      ∀ s ∈ Ioo (t - δ) t, θ t < θ s)
    {c : ℝ} (hc : P c) {a b : ℝ} (hab : a ≤ b) (ha : θ a ≤ c) : θ b ≤ c := by
  by_contra hb
  rw [not_le] at hb
  set S : Set ℝ := Icc a b ∩ θ ⁻¹' Iic c with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hθ)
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
      ContinuousWithinAt.mem_closure_image hθ.continuousWithinAt
        (by rw [closure_Ioc hsb.ne]; exact ⟨le_rfl, hsb.le⟩)
    exact closure_minimal (s := θ '' Ioc s b) (t := Ici c)
      (by rintro _ ⟨t, ht, rfl⟩; exact (hgt t ht).le) isClosed_Ici hcl
  obtain ⟨δ, hδ, hafter, -⟩ := hP s (hθs ▸ hc)
  set t := min (s + δ / 2) b
  have hts : s < t := lt_min (by linarith) hsb
  have := hafter t ⟨hts, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have := hgt t ⟨hts, min_le_right _ _⟩
  linarith

variable {f g : ℝ → ℝ}

/-- At a time where `γ` is on the `y`-axis, any continuous argument of `γ` is strictly
decreasing through that time. -/
lemma theta_down {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {L : ℝ → ℂ}
    (hL : Continuous L) (hexp : ∀ t, exp (L t) = toC (γ t)) (t : ℝ)
    (ht : Real.cos (L t).im = 0) :
    ∃ δ > 0, (∀ s ∈ Ioo t (t + δ), (L s).im < (L t).im) ∧
      ∀ s ∈ Ioo (t - δ) t, (L t).im < (L s).im := by
  set θ : ℝ → ℝ := fun s => (L s).im with hθdef
  have hθ : Continuous θ := Complex.continuous_im.comp hL
  have hx : ∀ s, (γ s).1 = Real.exp (L s).re * Real.cos (θ s) := fun s => by
    rw [← toC_re, ← hexp, Complex.exp_re]
  have hy : ∀ s, (γ s).2 = Real.exp (L s).re * Real.sin (θ s) := fun s => by
    rw [← toC_im, ← hexp, Complex.exp_im]
  have hsin2 : Real.sin (θ t) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (θ t); rw [ht] at this; linarith
  set σ := Real.sin (θ t)
  -- ψ = x · sin θ(t), with ψ(t) = 0 and ψ'(t) = y(t) sin θ(t) > 0
  have hx0 : (γ t).1 = 0 := by rw [hx, ht, mul_zero]
  have hdx : HasDerivAt (fun s => (γ s).1) ((γ t).2 - bigF f (γ t).1) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have hpos : 0 < ((γ t).2 - bigF f (γ t).1) * σ := by
    rw [hx0, Lemma2.bigF_zero, sub_zero, hy]
    have : Real.exp (L t).re * Real.sin (θ t) * σ = Real.exp (L t).re * σ ^ 2 := by ring
    rw [this, hsin2, mul_one]; exact Real.exp_pos _
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hdx.mul_const σ)).eventually_const_lt hpos
  have hnear : ∀ᶠ s in 𝓝 t, |θ s - θ t| < Real.pi / 2 := by
    have := (hθ.tendsto t).sub_const (θ t)
    simp only [sub_self] at this
    exact (this.abs).eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  have hcomb := (eventually_nhdsWithin_of_eventually_nhds hnear).and hslope
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ, hH⟩ := hcomb
  -- key identity: x(s) σ = -exp(..) sin(θ s - θ t)
  have hid : ∀ s, (γ s).1 * σ = -(Real.exp (L s).re * Real.sin (θ s - θ t)) := by
    intro s
    rw [hx, Real.sin_sub, ht]
    ring
  have hψt : (γ t).1 * σ = 0 := by rw [hx0, zero_mul]
  refine ⟨δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
  · have hd : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
    obtain ⟨hb, hsl⟩ := hH hd (ne_of_gt hs.1)
    rw [slope_def_field, hψt, sub_zero] at hsl
    have hpos' : 0 < (γ s).1 * σ := by
      have := (lt_div_iff₀ (by linarith [hs.1] : (0 : ℝ) < s - t)).1 hsl
      simpa using this
    rw [hid] at hpos'
    have hsin : Real.sin (θ s - θ t) < 0 := by
      by_contra hc; rw [not_lt] at hc
      have := mul_nonneg (Real.exp_pos (L s).re).le hc; linarith
    by_contra hc; rw [not_lt] at hc
    have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hc)
      (by linarith [(abs_lt.1 hb).2, Real.pi_pos])
    linarith
  · have hd : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]; linarith [hs.1]
    obtain ⟨hb, hsl⟩ := hH hd (ne_of_lt hs.2)
    rw [slope_def_field, hψt, sub_zero] at hsl
    have hneg' : (γ s).1 * σ < 0 := by
      have := (lt_div_iff_of_neg (by linarith [hs.2] : s - t < 0)).1 hsl
      simpa using this
    rw [hid] at hneg'
    have hsin : 0 < Real.sin (θ s - θ t) := by
      by_contra hc; rw [not_lt] at hc
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (L s).re).le hc; linarith
    by_contra hc; rw [not_lt] at hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 hc)
      (by linarith [(abs_lt.1 hb).1, Real.pi_pos])
    linarith

/-- The winding number of a periodic orbit around the origin is non-zero. -/
theorem winding_ne (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) {L : ℝ → ℂ}
    (hL : Continuous L) (hexp : ∀ t, exp (L t) = toC (γ t)) : L T ≠ L 0 := by
  intro hLT
  have hLper : ∀ t, L (t + T) = L t := fun t =>
    eq_of_exp_eq (F := fun t => L (t + T)) (G := L) (hL.comp (continuous_id.add continuous_const)) hL
      (fun t => by simp only [hexp, hper t]) 0 t (by simpa using hLT)
  set θ : ℝ → ℝ := fun s => (L s).im with hθdef
  have hθ : Continuous θ := Complex.continuous_im.comp hL
  have hθper : ∀ t, θ (t + T) = θ t := fun t => by simp only [hθdef, hLper]
  have hx : ∀ s, (γ s).1 = Real.exp (L s).re * Real.cos (θ s) := fun s => by
    rw [← toC_re, ← hexp, Complex.exp_re]
  -- a time off the y-axis
  obtain ⟨t0, ht0⟩ : ∃ t0, (γ t0).1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply absurd hnc
    push Not
    have hzero : ∀ t, γ t = 0 := by
      intro t
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
      have hd0 : HasDerivAt (fun s => (γ s).1) 0 t := by
        have : (fun s => (γ s).1) = fun _ => (0 : ℝ) := funext hall
        rw [this]; exact hasDerivAt_const _ _
      have := hd.unique hd0
      simp only [h, ContinuousLinearMap.coe_fst', hall t, Lemma2.bigF_zero, sub_zero] at this
      exact Prod.ext (hall t) this
    intro s t; rw [hzero s, hzero t]
  have hcos0 : Real.cos (θ t0) ≠ 0 := fun h0 => ht0 (by rw [hx, h0, mul_zero])
  -- the band `(c1, c1 + π)` containing `θ t0`
  set m : ℤ := ⌊(θ t0 - Real.pi / 2) / Real.pi⌋ with hm
  set c1 : ℝ := Real.pi / 2 + m * Real.pi with hc1
  have hpi := Real.pi_pos
  have hcos_lvl : ∀ k : ℤ, Real.cos (Real.pi / 2 + k * Real.pi) = 0 := fun k => by
    rw [Real.cos_eq_zero_iff]; exact ⟨k, by ring⟩
  have hc1le : c1 ≤ θ t0 := by
    have := Int.floor_le ((θ t0 - Real.pi / 2) / Real.pi)
    rw [le_div_iff₀ hpi] at this; rw [hc1]; linarith
  have hlt2 : θ t0 < c1 + Real.pi := by
    have := Int.lt_floor_add_one ((θ t0 - Real.pi / 2) / Real.pi)
    rw [div_lt_iff₀ hpi] at this; rw [hc1]; linarith
  have hc1lt : c1 < θ t0 := lt_of_le_of_ne hc1le (fun h => hcos0 (by rw [← h]; exact hcos_lvl m))
  have hc2 : Real.cos (c1 + Real.pi) = 0 := by
    have := hcos_lvl (m + 1); push_cast at this; rw [hc1]; convert this using 2; ring
  have hP : ∀ t, (fun c => Real.cos c = 0) (θ t) → ∃ δ > 0, (∀ s ∈ Ioo t (t + δ), θ s < θ t) ∧
      ∀ s ∈ Ioo (t - δ) t, θ t < θ s := fun t ht => theta_down hγ hL hexp t ht
  have hup : ∀ t, t0 ≤ t → θ t ≤ c1 + Real.pi := fun t ht =>
    no_up hθ (P := fun c => Real.cos c = 0) hP (c := c1 + Real.pi) hc2 ht hlt2.le
  have hband : ∀ t ∈ Icc t0 (t0 + T), Real.cos (θ t) ≠ 0 := by
    intro t ht h0
    have hlow : c1 < θ t := by
      by_contra hle; rw [not_lt] at hle
      have := no_up hθ (P := fun c => Real.cos c = 0) hP (c := c1) (hcos_lvl m) ht.2 hle
      rw [hθper] at this; linarith
    have hhigh : θ t < c1 + Real.pi := by
      rcases (hup t ht.1).lt_or_eq with h | h
      · exact h
      · exfalso
        rcases ht.1.eq_or_lt with h' | h'
        · rw [← h'] at h; linarith
        · obtain ⟨δ, hδ, -, hbefore⟩ := hP t (by rw [h]; exact hc2)
          set s := max (t - δ / 2) t0
          have hs1 : t - δ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hs2 : s < t := max_lt (by linarith) h'
          have := hbefore s ⟨hs1, hs2⟩
          have := hup s (le_max_right _ _)
          linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
    rw [hk, hc1] at hlow hhigh
    have h1 : (m : ℝ) < k := by nlinarith
    have h2 : (k : ℝ) < m + 1 := by nlinarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m + 1 := by exact_mod_cast h2
    omega
  -- mean value theorem for `y` over one period
  have hdy : ∀ t, HasDerivAt (fun s => (γ s).2) (-g (γ t).1) t := fun t =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => (γ s).2) (fun t => -g (γ t).1)
    (by linarith : t0 < t0 + T)
    (fun t _ => (hdy t).continuousAt.continuousWithinAt) (fun t _ => hdy t)
  have : (γ (t0 + T)).2 = (γ t0).2 := by rw [hper]
  rw [this, sub_self, zero_div, neg_eq_zero] at hcd
  have hxc : (γ c).1 = 0 := (Lemma2.g_eq_zero_iff hgo hgp).1 hcd
  exact hband c (Ioo_subset_Icc_self hc) (by
    have := hx c; rw [hxc] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h)

/-- **Lemma 5 (surrounding).** Every non-constant periodic orbit of the Liénard system surrounds
the origin. -/
theorem surrounds (hg : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0)
    {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) : SurroundsOrigin (range γ) := by
  have hgc : Continuous g := hg.continuous
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- the origin is not on the orbit
  have h0Γ : (0 : ℝ × ℝ) ∉ range γ := by
    rintro ⟨s, hs⟩
    have hγ' : IsFullSolution (h f g) (fun t => γ (t + s)) := fun t => (hγ (t + s)).comp_add_const t s
    have hper' : Function.Periodic (fun t => γ (t + s)) T := fun t => by
      simp only [add_right_comm t T s]; exact hper _
    have hG : Lemma4.V g (γ (0 + s)) < Lemma4.bigG g p := by
      rw [zero_add, hs, Lemma4.V_zero]; exact Lemma4.bigG_pos hgc hgp hgo hp.ne'
    have hz := eq_zero_of_periodic_small hg hfe hgo hgp hp hF hγ' hT hper' hG
    obtain ⟨a, b, hab⟩ := hnc
    apply hab
    have ha := hz (a - s); have hb := hz (b - s)
    simp only [sub_add_cancel] at ha hb
    rw [ha, hb]
  refine ⟨h0Γ, ?_⟩
  by_contra hunb
  have hΓc : IsCompact (range γ) := by
    have : range γ = γ '' Icc 0 T := by
      ext P; constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
        exact ⟨y, Ico_subset_Icc_self hy, hty.symm⟩
      · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    rw [this]; exact isCompact_Icc.image hγc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hΓc.image toC_continuous).isBounded
  have hU : IsOpen (range γ)ᶜ := hΓc.isClosed.isOpen_compl
  -- a far point in the origin's component, and a path to it
  obtain ⟨w, hwC, hwR⟩ : ∃ w ∈ connectedComponentIn (range γ)ᶜ 0, R < ‖w‖ := by
    by_contra hall; push Not at hall
    exact hunb (isBounded_iff_forall_norm_le.2 ⟨R, hall⟩)
  rw [Equiv.comp_eq_path hU h0Γ] at hwC
  obtain ⟨β, hβc, hβ0, hβ1, hβU⟩ := Equiv.mem_path_iff.1 hwC
  set pr : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprm : ∀ s, pr s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.mem _
  have hpr0 : pr 0 = 0 := by simp [hpr]
  have hpr1 : pr 1 = 1 := by simp [hpr]
  set H : ℝ × ℝ → ℂ := fun q => toC (γ q.2) - toC (β (pr q.1)) with hH
  have hHc : Continuous H :=
    (toC_continuous.comp (hγc.comp continuous_snd)).sub
      (toC_continuous.comp (hβc.comp_continuous (hprc.comp continuous_fst) fun q => hprm _))
  have hH0 : ∀ q, H q ≠ 0 := by
    intro q hq
    have h1 : toC (γ q.2) = toC (β (pr q.1)) := sub_eq_zero.1 hq
    have : γ q.2 = β (pr q.1) := Prod.ext (congrArg Complex.re h1) (congrArg Complex.im h1)
    exact hβU _ (hprm q.1) ⟨q.2, this⟩
  obtain ⟨L, hLc, hLe⟩ := exists_log H hHc hH0
  have hγT : γ T = γ 0 := by simpa using hper 0
  have hHper : ∀ s, H (s, T) = H (s, 0) := fun s => by simp only [hH, hγT]
  -- the winding number `L(s,T) - L(s,0)` does not depend on `s`
  have hD : L (1, T) = L (1, 0) + (L (0, T) - L (0, 0)) := by
    refine eq_of_exp_eq (F := fun s => L (s, T)) (G := fun s => L (s, 0) + (L (0, T) - L (0, 0)))
      (by fun_prop) (by fun_prop) (fun s => ?_) 0 1 (by ring)
    rw [Complex.exp_add, Complex.exp_sub, hLe, hLe, hLe, hLe, hHper, hHper]
    have := hH0 (0, 0)
    field_simp
  -- at `s = 0` it is the winding number of the orbit around the origin: non-zero
  have hw0 : L (0, T) ≠ L (0, 0) := by
    refine winding_ne hgo hgp hγ hT hper hnc (L := fun t => L (0, t)) (by fun_prop) (fun t => ?_)
    rw [hLe]; simp [hH, hpr0, hβ0, toC, Complex.ext_iff]
  -- at `s = 1` it is zero: the orbit stays in a half-plane seen from the far point `w`
  have hw1 : L (1, T) = L (1, 0) := by
    have hwC0 : toC w ≠ 0 := fun h0 => by
      have : w = 0 := toC_eq_zero.1 h0
      rw [this, norm_zero] at hwR
      exact absurd ((norm_nonneg _).trans (hR _ ⟨γ 0, ⟨0, rfl⟩, rfl⟩)) (not_le.2 hwR)
    have hwn : R < ‖toC w‖ := by
      refine lt_of_lt_of_le hwR ?_
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by simpa using Complex.abs_re_le_norm (toC w))
        (by simpa using Complex.abs_im_le_norm (toC w))
    set u : ℝ → ℂ := fun t => 1 - toC (γ t) / toC w with hu
    have huH : ∀ t, H (1, t) = u t * (-toC w) := fun t => by
      simp only [hH, hu, hpr1, hβ1]; field_simp; ring
    have hure : ∀ t, 0 < (u t).re := by
      intro t
      have h1 : ‖toC (γ t) / toC w‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 hwC0)]
        exact lt_of_le_of_lt (hR _ ⟨γ t, ⟨t, rfl⟩, rfl⟩) hwn
      have h2 := Complex.re_le_norm (toC (γ t) / toC w)
      simp only [hu, Complex.sub_re, Complex.one_re]; linarith
    have huc : Continuous u := by
      simp only [hu]; exact continuous_const.sub ((toC_continuous.comp hγc).div_const _)
    have hlogc : Continuous fun t => log (u t) := continuous_iff_continuousAt.2 fun t =>
      (continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (hure t)))).comp huc.continuousAt
    have hu0 : ∀ t, u t ≠ 0 := fun t h0 => by have := hure t; rw [h0] at this; simp at this
    have := eq_of_exp_eq (F := fun t => L (1, t)) (G := fun t => log (u t) + (L (1, 0) - log (u 0)))
      (by fun_prop) (hlogc.add continuous_const) (fun t => ?_) 0 T (by ring)
    · rw [this, show u T = u 0 by simp only [hu, hγT]]; ring
    · rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hu0 t), Complex.exp_log (hu0 0),
        hLe, hLe, huH, huH]
      field_simp [hu0 0]
  apply hw0
  have := hD; rw [hw1] at this
  linear_combination -this

end TuriMath.LienardTheorem.Lemma5
