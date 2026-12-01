import Mathlib
import Theorems.LienardTheorem.A

/-!
# Lemma 2: Liénard system basics

For `f` even `C¹`, `g` odd `C¹` (no further hypotheses unless stated):
* `h f g` is `C¹` and locally Lipschitz; `F = bigF f` is `C¹` with `F' = f`;
* odd symmetry `h (-z) = -h z`, so `t ↦ -x t` is a solution when `x` is;
* uniqueness of forward / backward solutions (local flow: existence is Mathlib's Picard–Lindelöf
  for `C¹` fields, `exists_solution`);
* the origin is the only equilibrium (needs `g > 0` on `x > 0`);
* sign structure: `ẋ = y - F(x)`, `ẏ = -g(x)`, with `g < 0` for `x < 0`, `F < 0` on `(0, p)`,
  `F > 0` on `(-p, 0)`.
-/

open Filter Set Topology Metric

namespace TuriMath.LienardTheorem.Lemma2

open TuriMath.LienardTheorem.A

variable {f g : ℝ → ℝ}

lemma bigF_hasDerivAt (hf : Continuous f) (x : ℝ) : HasDerivAt (bigF f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma bigF_contDiff (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (bigF f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (bigF_hasDerivAt hf.continuous x).differentiableAt, ?_⟩
  have : deriv (bigF f) = f := funext fun x => (bigF_hasDerivAt hf.continuous x).deriv
  rw [this]; exact hf.continuous

lemma bigF_zero : bigF f 0 = 0 := by simp [bigF]

lemma bigF_odd (hfe : Function.Even f) (x : ℝ) : bigF f (-x) = -bigF f x := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun ξ => f ξ)
  simp only [neg_zero] at h1
  have h2 : ∫ ξ in (0 : ℝ)..x, f (-ξ) = ∫ ξ in (0 : ℝ)..x, f ξ := by
    simp only [hfe _]
  unfold bigF
  rw [intervalIntegral.integral_symm, ← h1, h2]

/-- The Liénard field is `C¹`. -/
lemma h_contDiff (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (h f g) := by
  unfold h
  have hF := bigF_contDiff hf
  exact (contDiff_snd.sub (hF.comp contDiff_fst)).prodMk (hg.comp contDiff_fst).neg

lemma h_locallyLipschitz (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    LocallyLipschitz (h f g) :=
  (h_contDiff hf hg).locallyLipschitz

/-- Odd symmetry of the field: `h (-z) = -h z`. -/
lemma h_neg (hfe : Function.Even f) (hgo : Function.Odd g) (z : ℝ × ℝ) :
    h f g (-z) = -h f g z := by
  simp only [h, Prod.fst_neg, Prod.snd_neg, bigF_odd hfe, hgo _, Prod.neg_mk]
  ext <;> simp <;> ring

/-- `t ↦ -x t` is a forward solution if `x` is. -/
lemma isForwardSolution_neg (hfe : Function.Even f) (hgo : Function.Odd g) {x : ℝ → ℝ × ℝ}
    (hx : IsForwardSolution (h f g) x) : IsForwardSolution (h f g) (fun t => -x t) := by
  intro t ht
  have := (hx t ht).neg
  rwa [← h_neg hfe hgo] at this

lemma isBackwardSolution_neg (hfe : Function.Even f) (hgo : Function.Odd g) {x : ℝ → ℝ × ℝ}
    (hx : IsBackwardSolution (h f g) x) : IsBackwardSolution (h f g) (fun t => -x t) := by
  intro t ht
  have := (hx t ht).neg
  rwa [← h_neg hfe hgo] at this

lemma isFullSolution_neg (hfe : Function.Even f) (hgo : Function.Odd g) {x : ℝ → ℝ × ℝ}
    (hx : IsFullSolution (h f g) x) : IsFullSolution (h f g) (fun t => -x t) := by
  intro t
  have := (hx t).neg
  rwa [← h_neg hfe hgo] at this

/-- Local existence of solutions through any point (Picard–Lindelöf for `C¹` fields). -/
lemma exists_solution (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (z : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, x 0 = z ∧ ∃ ε > (0 : ℝ),
      ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt x (h f g (x t)) t :=
  (h_contDiff hf hg).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    |> fun H => by simpa using H

private lemma continuousOn_of_forward {x : ℝ → ℝ × ℝ} {V : ℝ × ℝ → ℝ × ℝ}
    (hx : IsForwardSolution V x) (T : ℝ) : ContinuousOn x (Icc 0 T) := fun t ht =>
  ((hx t ht.1).continuousWithinAt).mono (fun s hs => hs.1)

/-- Uniqueness of forward solutions: two forward solutions with the same initial point agree for
all `t ≥ 0`. -/
theorem forward_unique (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {x y : ℝ → ℝ × ℝ}
    (hx : IsForwardSolution (h f g) x) (hy : IsForwardSolution (h f g) y) (h0 : x 0 = y 0) :
    ∀ t, 0 ≤ t → x t = y t := by
  intro T hT
  have cx := continuousOn_of_forward hx T
  have cy := continuousOn_of_forward hy T
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R := by
    obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn cx).isBounded.exists_norm_le
    obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn cy).isBounded.exists_norm_le
    exact ⟨max a b, fun t ht => ⟨(ha _ ⟨t, ht, rfl⟩).trans (le_max_left _ _),
      (hb _ ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩⟩
  obtain ⟨K, hK⟩ := ((h_contDiff hf hg).contDiffOn (s := closedBall (0 : ℝ × ℝ) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => h f g) (s := fun _ => closedBall 0 R)
    (a := 0) (b := T) (fun _ _ => hK) cx (fun t ht => (hx t ht.1).mono (Ici_subset_Ici.2 ht.1)) (fun t ht => by
      simpa using (hR t ⟨ht.1, ht.2.le⟩).1) cy (fun t ht => (hy t ht.1).mono (Ici_subset_Ici.2 ht.1))
    (fun t ht => by simpa using (hR t ⟨ht.1, ht.2.le⟩).2) h0
  exact this ⟨hT, le_rfl⟩

/-- Uniqueness of backward solutions. -/
theorem backward_unique (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {x y : ℝ → ℝ × ℝ}
    (hx : IsBackwardSolution (h f g) x) (hy : IsBackwardSolution (h f g) y) (h0 : x 0 = y 0) :
    ∀ t, t ≤ 0 → x t = y t := by
  intro T hT
  have cont : ∀ {x : ℝ → ℝ × ℝ}, IsBackwardSolution (h f g) x → ContinuousOn x (Icc T 0) :=
    fun hx t ht => ((hx t ht.2).continuousWithinAt).mono (fun s hs => hs.2)
  have cx := cont hx
  have cy := cont hy
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Icc T 0, ‖x t‖ ≤ R ∧ ‖y t‖ ≤ R := by
    obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn cx).isBounded.exists_norm_le
    obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn cy).isBounded.exists_norm_le
    exact ⟨max a b, fun t ht => ⟨(ha _ ⟨t, ht, rfl⟩).trans (le_max_left _ _),
      (hb _ ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩⟩
  obtain ⟨K, hK⟩ := ((h_contDiff hf hg).contDiffOn (s := closedBall (0 : ℝ × ℝ) R)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have := ODE_solution_unique_of_mem_Icc_left (v := fun _ => h f g) (s := fun _ => closedBall 0 R)
    (a := T) (b := 0) (fun _ _ => hK) cx (fun t ht => (hx t ht.2).mono (Iic_subset_Iic.2 ht.2)) (fun t ht => by
      simpa using (hR t ⟨ht.1.le, ht.2⟩).1) cy (fun t ht => (hy t ht.2).mono (Iic_subset_Iic.2 ht.2))
    (fun t ht => by simpa using (hR t ⟨ht.1.le, ht.2⟩).2) h0
  exact this ⟨le_rfl, hT⟩

/-- `g x < 0` for `x < 0`. -/
lemma g_neg (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) {x : ℝ} (hx : x < 0) :
    g x < 0 := by
  have := hgp (-x) (by linarith)
  rw [hgo] at this; linarith

lemma g_eq_zero_iff (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) {x : ℝ} :
    g x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    rcases lt_trichotomy x 0 with h | h | h
    · linarith [g_neg hgo hgp h]
    · exact h
    · linarith [hgp x h]
  · rintro rfl; exact hgo.map_zero

/-- The origin is the only equilibrium of the Liénard system. -/
theorem h_eq_zero_iff (hfe : Function.Even f) (hgo : Function.Odd g)
    (hgp : ∀ x : ℝ, 0 < x → 0 < g x) {z : ℝ × ℝ} : h f g z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    have h1 : -g z.1 = 0 := congrArg Prod.snd h0
    have h2 : z.2 - bigF f z.1 = 0 := congrArg Prod.fst h0
    have hx : z.1 = 0 := (g_eq_zero_iff hgo hgp).1 (neg_eq_zero.1 h1)
    rw [hx, bigF_zero] at h2
    exact Prod.ext hx (by simpa using h2)
  · rintro rfl
    simp [h, bigF_zero, hgo.map_zero]

/-- Sign of `ẏ = -g(x)`: negative for `x > 0`, positive for `x < 0`, zero on `x = 0`. -/
lemma h_snd_neg (hgp : ∀ x : ℝ, 0 < x → 0 < g x) {z : ℝ × ℝ} (hz : 0 < z.1) :
    (h f g z).2 < 0 := by
  simp [h, hgp _ hz]

lemma h_snd_pos (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x) {z : ℝ × ℝ}
    (hz : z.1 < 0) : 0 < (h f g z).2 := by
  simp [h, g_neg hgo hgp hz]

/-- On the `y`-axis, `ẋ = y`: the field points right above the origin and left below it. -/
lemma h_fst_on_yaxis {z : ℝ × ℝ} (hz : z.1 = 0) : (h f g z).1 = z.2 := by
  simp [h, hz, bigF_zero]

/-- `F > 0` on `(-p, 0)` (by oddness). -/
lemma bigF_pos_neg (hfe : Function.Even f) {p : ℝ}
    (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0) {x : ℝ} (hx0 : x < 0) (hxp : -p < x) :
    0 < bigF f x := by
  have := hF (-x) (by linarith) (by linarith)
  rw [bigF_odd hfe] at this; linarith

/-- Sign of `ẋ` on the strip `|x| < p`: on the curve `y = F(x)` the first component vanishes,
above it is positive, below it negative. -/
lemma h_fst_sign (z : ℝ × ℝ) : 0 < (h f g z).1 ↔ bigF f z.1 < z.2 := by
  simp [h, sub_pos]

end TuriMath.LienardTheorem.Lemma2
