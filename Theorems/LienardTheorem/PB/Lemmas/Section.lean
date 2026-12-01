import Mathlib
import Theorems.LienardTheorem.PB.Statement
import Theorems.LienardTheorem.PB.Lemmas.Omega
import Theorems.LienardTheorem.PB.Lemmas.FlowBox
import Theorems.LienardTheorem.PB.Lemmas.SectionDyn

/-!
# Lemma 4, part 2: sections at regular points and nearby crossings
(TuriMath/poincare-bendixson-theorem#7)
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology Metric
open TuriMath.PoincareBendixson.A

/-- **A section through a regular point.**  If `F r ≠ 0`, there are functionals `ν, σ` and `a < σ r < b`
such that the segment `{ν z = ν r, a ≤ σ z ≤ b}` lies in `U` and is crossed upward by the flow. -/
theorem exists_section {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {r : ℝ × ℝ} (hrU : r ∈ U) (hFr : F r ≠ 0) :
    ∃ (ν σ : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ), (∀ z, ν z = 0 → σ z = 0 → z = 0) ∧ a < σ r ∧ σ r < b ∧
      ∀ z, ν z = ν r → a ≤ σ z → σ z ≤ b → z ∈ U ∧ 0 < ν (F z) := by
  set v := F r with hv
  have hN : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h; simp only [not_or, not_not] at h; exact hFr (Prod.ext h.1 h.2)
    rcases this with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1]
  set ν : ℝ × ℝ →L[ℝ] ℝ := v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    with hν
  set σ : ℝ × ℝ →L[ℝ] ℝ := v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
    with hσ
  have hνz : ∀ z : ℝ × ℝ, ν z = v.1 * z.1 + v.2 * z.2 := fun z => by simp [hν]
  have hσz : ∀ z : ℝ × ℝ, σ z = v.2 * z.1 - v.1 * z.2 := fun z => by simp [hσ]
  have hind : ∀ z, ν z = 0 → σ z = 0 → z = 0 := by
    intro z h1 h2
    rw [hνz] at h1; rw [hσz] at h2
    have e1 : (v.1 ^ 2 + v.2 ^ 2) * z.1 = 0 := by linear_combination v.1 * h1 + v.2 * h2
    have e2 : (v.1 ^ 2 + v.2 ^ 2) * z.2 = 0 := by linear_combination v.2 * h1 - v.1 * h2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hN.ne') ((mul_eq_zero.1 e2).resolve_left hN.ne')
  -- the direction `u` with `ν u = 0`, `σ u = 1`
  set u : ℝ × ℝ := (v.2 / (v.1 ^ 2 + v.2 ^ 2), -v.1 / (v.1 ^ 2 + v.2 ^ 2)) with hu
  have hνu : ν u = 0 := by rw [hνz]; simp only [hu]; field_simp; ring
  have hσu : σ u = 1 := by rw [hσz]; simp only [hu]; field_simp; ring
  set g : ℝ → ℝ × ℝ := fun s => r + s • u with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : g 0 = r := by simp [hg]
  have hFc : ContinuousAt F r := hF.continuousOn.continuousAt (hU.mem_nhds hrU)
  have hνF : ContinuousAt (fun w => ν (F w)) r := ν.continuous.continuousAt.comp hFc
  have hνr : 0 < ν (F r) := by rw [hνz]; show 0 < v.1 * v.1 + v.2 * v.2; nlinarith
  have hW : {w | w ∈ U ∧ 0 < ν (F w)} ∈ 𝓝 r :=
    inter_mem (hU.mem_nhds hrU) (hνF.eventually (lt_mem_nhds hνr))
  have hW' : g ⁻¹' {w | w ∈ U ∧ 0 < ν (F w)} ∈ 𝓝 (0 : ℝ) := by
    apply hgc.continuousAt.preimage_mem_nhds
    rw [hg0]; exact hW
  obtain ⟨h, hh, hball⟩ := Metric.mem_nhds_iff.1 hW'
  refine ⟨ν, σ, σ r - h / 2, σ r + h / 2, hind, by linarith, by linarith, ?_⟩
  intro z hz1 hz2 hz3
  have hzg : z = g (σ z - σ r) := by
    have := hind (z - g (σ z - σ r)) (by
      rw [map_sub, hz1]; simp only [hg, map_add, map_smul, hνu, smul_zero, add_zero, sub_self])
      (by
        rw [map_sub]; simp only [hg, map_add, map_smul, hσu, smul_eq_mul, mul_one]; ring)
    exact sub_eq_zero.1 this
  have hmem : σ z - σ r ∈ ball (0 : ℝ) h := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
  have := hball hmem
  rw [mem_preimage] at this
  rw [hzg]; exact this

/-- **Nearby orbits cross the section near `q`.**  Through every point `z` close to `q` there is a
solution on `[-ε, ε]` (inside `U`) that crosses `ν = ν q` at a point whose `σ`-coordinate is
`η`-close to `σ q`. -/
theorem exists_cross_near {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {q : ℝ × ℝ} (hq : q ∈ U) (ν σ : ℝ × ℝ →L[ℝ] ℝ)
    (hpos : 0 < ν (F q)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ ρ > 0, ∀ z ∈ ball q ρ, ∃ y : ℝ → ℝ × ℝ, y 0 = z ∧ IsSolOn F y (Icc (-ε) ε) ∧
      (∀ t ∈ Icc (-ε) ε, y t ∈ U) ∧ ∃ t ∈ Icc (-ε) ε, ν (y t) = ν q ∧ |σ (y t) - σ q| < η := by
  obtain ⟨ε, hε, r0, hr0, Hex, Hbox, Hcont⟩ := exists_transversal_box hU hF hq ν hpos
  obtain ⟨y₀, hy₀0, hy₀, hy₀U⟩ := Hex q (mem_ball_self hr0)
  have hmem0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  set η'' := η / (‖σ‖ + 1) with hη''
  have hη''0 : 0 < η'' := by positivity
  obtain ⟨η₁, hη₁, hy₀near⟩ : ∃ η₁ > 0, ∀ t ∈ Icc (-ε) ε, |t| < η₁ → dist (y₀ t) q < η'' / 2 := by
    obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hy₀.continuousOn 0 hmem0) (η'' / 2)
      (by positivity)
    exact ⟨δ, hδ, fun t ht htd => by
      have := H ht (by rwa [Real.dist_eq, sub_zero])
      rwa [hy₀0] at this⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := Hcont y₀ hy₀ (by rw [hy₀0]; exact mem_ball_self hr0) 0 hmem0
    (by rw [hy₀0]) η₁ hη₁
  obtain ⟨δ₂, hδ₂, H₂⟩ := IsSolOn.continuous_dependence_at hU hF hmem0 hy₀ hy₀U
    (ε := η'' / 2) (by positivity)
  refine ⟨ε, hε, min (min δ₁ δ₂) r0, lt_min (lt_min hδ₁ hδ₂) hr0, fun z hz => ?_⟩
  have hzr : z ∈ ball q r0 := mem_ball.2 (hz.trans_le (min_le_right _ _))
  obtain ⟨y, hy0, hy, hyU⟩ := Hex z hzr
  obtain ⟨-, -, τ, hτ, hτc⟩ := Hbox y hy (by rw [hy0]; exact hzr)
  have hτI : τ ∈ Icc (-ε) ε := ⟨hτ.1.le, hτ.2.le⟩
  have hd1 : dist (y 0) (y₀ 0) < δ₁ := by
    rw [hy0, hy₀0]; exact (mem_ball.1 hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hd2 : dist (y 0) (y₀ 0) < δ₂ := by
    rw [hy0, hy₀0]; exact (mem_ball.1 hz).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτsmall : |τ - 0| < η₁ := H₁ y hy hd1 τ hτI hτc
  rw [sub_zero] at hτsmall
  have hnear : dist (y τ) q < η'' := by
    have h1 := H₂ y hy hd2 τ hτI
    have h2 := hy₀near τ hτI hτsmall
    calc dist (y τ) q ≤ dist (y τ) (y₀ τ) + dist (y₀ τ) q := dist_triangle _ _ _
      _ < η'' := by linarith
  exact ⟨y, hy0, hy, hyU, τ, hτI, hτc, nu_close σ hη hnear⟩

end TuriMath.PoincareBendixson.Lemmas
