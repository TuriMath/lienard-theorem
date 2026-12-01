import Mathlib
import Theorems.LienardTheorem.PB.Lemmas.Sol
import Theorems.LienardTheorem.PB.Lemmas.ContDep

/-!
# Lemma 1, part 3: uniform local existence on compact sets (TuriMath/poincare-bendixson-theorem#4)
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of `y' = G y` on `[0,T]` starting at `p` stays in `closedBall p ρ` if `G` is bounded
by `M ≥ 0` on that ball and `M * T < ρ`. -/
theorem IsSolOn.stay_closedBall {G : E → E} {y : ℝ → E} {p : E} {ρ M T : ℝ}
    (hy : IsSolOn G y (Icc 0 T)) (hy0 : y 0 = p) (hM : ∀ z ∈ closedBall p ρ, ‖G z‖ ≤ M)
    (hM0 : 0 ≤ M) (hMT : M * T < ρ) (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T, y t ∈ closedBall p ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (mul_nonneg hM0 hT) hMT
  by_contra hcon
  push Not at hcon
  obtain ⟨t', ht', hlt'⟩ := hcon
  set Bad : Set ℝ := Icc 0 T ∩ {t | ρ ≤ dist (y t) p} with hBad
  have hg : ContinuousOn (fun t => dist (y t) p) (Icc 0 T) :=
    fun t ht => Filter.Tendsto.dist (hy.continuousOn t ht) tendsto_const_nhds
  have hBadc : IsClosed Bad := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : Bad.Nonempty := ⟨t', ht', (not_le.1 (mem_closedBall.not.1 hlt')).le⟩
  have hbdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
  set t₁ := sInf Bad with ht₁
  have ht₁B : t₁ ∈ Bad := hBadc.csInf_mem hne hbdd
  have hbefore : ∀ s ∈ Ico 0 t₁, dist (y s) p < ρ := by
    intro s hs
    by_contra hs'
    push Not at hs'
    have : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans ht₁B.1.2⟩, hs'⟩
    exact absurd (csInf_le hbdd this) (not_le.2 hs.2)
  have h1 : (0 : ℝ) < t₁ := by
    rcases ht₁B.1.1.eq_or_lt with h | h
    · exfalso
      have h2 := ht₁B.2
      simp only [mem_ofPred_eq] at h2
      rw [← h, hy0, dist_self] at h2
      linarith
    · exact h
  have hbound := norm_image_sub_le_of_norm_deriv_right_le_segment (f := y) (f' := fun t => G (y t))
    (a := 0) (b := t₁) (C := M) ((hy.continuousOn).mono (Icc_subset_Icc_right ht₁B.1.2))
    (fun t ht => (hy.mono (Icc_subset_Icc_right ht₁B.1.2)).hasDerivWithinAt_Ici ht)
    (fun t ht => hM _ (mem_closedBall.2 (hbefore t ht).le)) t₁ ⟨h1.le, le_rfl⟩
  have h2 := ht₁B.2
  simp only [mem_ofPred_eq] at h2
  rw [hy0, ← dist_eq_norm] at hbound
  have : M * (t₁ - 0) ≤ M * T := by
    apply mul_le_mul_of_nonneg_left _ hM0; linarith [ht₁B.1.2]
  linarith

/-- **Uniform local existence** on a compact subset `S ⊆ U`: there is one time `ε > 0` such that
through every `p ∈ S` there is a solution on `[-ε, ε]`, staying in `U`. -/
theorem exists_uniform_local_solution [ProperSpace E] {U S : Set E} {F : E → E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ ε > 0, ∀ p ∈ S, ∃ y : ℝ → E, y 0 = p ∧ IsSolOn F y (Icc (-ε) ε) ∧
      ∀ t ∈ Icc (-ε) ε, y t ∈ U := by
  obtain ⟨r, hr, hrU⟩ := hS.exists_cthickening_subset_open hU hSU
  have hT : IsCompact (cthickening r S) := hS.cthickening
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_compact hF hU hT hrU
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (hF.continuousOn.mono hrU)
  set L : ℝ≥0 := ⟨|C| + 1, by positivity⟩ with hL
  have hLval : (L : ℝ) = |C| + 1 := rfl
  have hLpos : (0 : ℝ) < L := by rw [hLval]; positivity
  set ε : ℝ := r / (2 * L) with hε
  have hε0 : 0 < ε := by positivity
  have hLε : (L : ℝ) * ε = r / 2 := by rw [hε]; field_simp
  refine ⟨ε, hε0, fun p hp => ?_⟩
  have hball : closedBall p r ⊆ cthickening r S := closedBall_subset_cthickening hp r
  have hb : ∀ z ∈ closedBall p (⟨r, hr.le⟩ : ℝ≥0), ‖F z‖ ≤ L := fun z hz =>
    (hC z (hball (by simpa using hz))).trans (by rw [hLval]; linarith [le_abs_self C])
  have hl : LipschitzOnWith K F (closedBall p (⟨r, hr.le⟩ : ℝ≥0)) :=
    hK.mono hball
  have hmem0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε0.le⟩
  have hm : (L : ℝ) * max (ε - (⟨0, hmem0⟩ : Icc (-ε) ε)) ((⟨0, hmem0⟩ : Icc (-ε) ε) - (-ε))
      ≤ ((⟨r, hr.le⟩ : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by
    simp only [sub_zero, zero_sub, neg_neg, NNReal.coe_zero, max_self]
    show (L : ℝ) * ε ≤ r
    rw [hLε]; linarith
  have hpl := IsPicardLindelof.of_time_independent (tmin := -ε) (tmax := ε)
    (t₀ := ⟨0, hmem0⟩) (x₀ := p) (r := 0) hb hl hm
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hsol : IsSolOn F α (Icc (-ε) ε) := fun t ht => hα t ht
  have hα0' : α 0 = p := hα0
  have hMball : ∀ z ∈ closedBall p r, ‖F z‖ ≤ (L : ℝ) := fun z hz => hb z hz
  have hMT : (L : ℝ) * ε < r := by rw [hLε]; linarith
  have hfwd : ∀ t ∈ Icc 0 ε, α t ∈ closedBall p r :=
    IsSolOn.stay_closedBall (hsol.mono (Icc_subset_Icc_left (by linarith))) hα0' hMball
      hLpos.le hMT hε0.le
  have hbwd : ∀ t ∈ Icc 0 ε, α (-t) ∈ closedBall p r := by
    have h1 := hsol.neg
    rw [preimage_neg_Icc, neg_neg] at h1
    exact IsSolOn.stay_closedBall (G := fun z => -F z) (y := fun t => α (-t))
      (h1.mono (Icc_subset_Icc_left (by linarith))) (by simpa using hα0')
      (fun z hz => by simpa using hMball z hz) hLpos.le hMT hε0.le
  refine ⟨α, hα0', hsol, fun t ht => hrU (hball ?_)⟩
  rcases le_total 0 t with h | h
  · exact hfwd t ⟨h, ht.2⟩
  · simpa using hbwd (-t) ⟨by linarith, by linarith [ht.1]⟩

end TuriMath.PoincareBendixson.Lemmas
