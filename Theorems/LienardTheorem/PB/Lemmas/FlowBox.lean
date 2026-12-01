import Mathlib
import Theorems.LienardTheorem.PB.Lemmas.Sol
import Theorems.LienardTheorem.PB.Lemmas.ContDep
import Theorems.LienardTheorem.PB.Lemmas.Exist

/-!
# Lemma 2: transversal sections at regular points (internal, TuriMath/poincare-bendixson-theorem#5)

Let `F` be `C¹` on an open `U`, `p ∈ U`, and `ν` a continuous linear functional with
`ν (F p) > 0`. The line `Σ = {z | ν z = ν p}` is a transversal section at `p`.  Only continuity
of solutions in their initial point (Lemma 1) is used: along every solution that stays near `p`
the function `t ↦ ν (y t)` is strictly increasing, so each such solution crosses `Σ` exactly once
in the time window `(-ε, ε)`, and the crossing time depends continuously on the initial point.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a solution staying in a region where `ν (F ·) > 0`, `ν ∘ y` is strictly increasing. -/
theorem IsSolOn.strictMonoOn_of_pos {F : E → E} {y : ℝ → E} {a b : ℝ} (ν : E →L[ℝ] ℝ)
    (hy : IsSolOn F y (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < ν (F (y t))) :
    StrictMonoOn (fun t => ν (y t)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact ν.continuous.comp_continuousOn hy.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt y (F (y t)) t :=
      (hy t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have := (ν.hasFDerivAt.comp_hasDerivAt t hd).deriv
    simp only [Function.comp_def] at this ⊢
    rw [this]
    exact hpos t ⟨ht.1.le, ht.2.le⟩

theorem nu_close (ν : E →L[ℝ] ℝ) {a b : E} {m : ℝ} (hm : 0 < m)
    (h : dist a b < m / (‖ν‖ + 1)) : |ν a - ν b| < m := by
  have hn : 0 ≤ ‖ν‖ := norm_nonneg _
  have h1 : |ν a - ν b| ≤ ‖ν‖ * dist a b := by
    rw [← map_sub, dist_eq_norm, ← Real.norm_eq_abs]; exact ν.le_opNorm _
  have h2 : ‖ν‖ * dist a b ≤ ‖ν‖ * (m / (‖ν‖ + 1)) := mul_le_mul_of_nonneg_left h.le hn
  have h3 : ‖ν‖ * (m / (‖ν‖ + 1)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Transversal section / first-hit time.**  There are `ε, r > 0` such that through each
`z ∈ B(p,r)` there is a solution on `[-ε, ε]`; every solution on `[-ε, ε]` starting in `B(p,r)`
stays in `U` with `ν (F ·) > 0` (transversality), has `ν ∘ y` strictly increasing, and crosses
the section `ν = ν p` at exactly one time, in `(-ε, ε)`; and that crossing time depends
continuously on the initial point. -/
theorem exists_transversal_box [ProperSpace E] {U : Set E} {F : E → E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {p : E} (hp : p ∈ U) (ν : E →L[ℝ] ℝ) (hν : 0 < ν (F p)) :
    ∃ ε > 0, ∃ r > 0,
      (∀ z ∈ ball p r, ∃ y : ℝ → E, y 0 = z ∧ IsSolOn F y (Icc (-ε) ε) ∧
        ∀ t ∈ Icc (-ε) ε, y t ∈ U) ∧
      (∀ y : ℝ → E, IsSolOn F y (Icc (-ε) ε) → y 0 ∈ ball p r →
        (∀ t ∈ Icc (-ε) ε, y t ∈ U ∧ 0 < ν (F (y t))) ∧
        StrictMonoOn (fun t => ν (y t)) (Icc (-ε) ε) ∧
        ∃ t ∈ Ioo (-ε) ε, ν (y t) = ν p) ∧
      (∀ y₀ : ℝ → E, IsSolOn F y₀ (Icc (-ε) ε) → y₀ 0 ∈ ball p r →
        ∀ t₀ ∈ Icc (-ε) ε, ν (y₀ t₀) = ν p → ∀ η > 0, ∃ δ > 0,
          ∀ y : ℝ → E, IsSolOn F y (Icc (-ε) ε) → dist (y 0) (y₀ 0) < δ →
            ∀ t ∈ Icc (-ε) ε, ν (y t) = ν p → |t - t₀| < η) := by
  have hFc : ContinuousAt F p := hF.continuousOn.continuousAt (hU.mem_nhds hp)
  have hνF : ContinuousAt (fun w => ν (F w)) p := ν.continuous.continuousAt.comp hFc
  -- a closed ball around `p` inside `U` on which `ν ∘ F > 0`
  obtain ⟨ρ, hρ, hρU, hρpos⟩ : ∃ ρ > 0, closedBall p ρ ⊆ U ∧ ∀ w ∈ closedBall p ρ, 0 < ν (F w) := by
    have h1 : {w | 0 < ν (F w)} ∈ nhds p := hνF.eventually (lt_mem_nhds hν)
    obtain ⟨ρ', hρ', hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (hU.mem_nhds hp))
    refine ⟨ρ' / 2, by positivity, ?_, ?_⟩
    · intro w hw; exact (hsub (closedBall_subset_ball (by linarith) hw)).2
    · intro w hw; exact (hsub (closedBall_subset_ball (by linarith) hw)).1
  -- uniform existence time on `closedBall p ρ`, and the solution `y₀` through `p`
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_uniform_local_solution hU hF (isCompact_closedBall p ρ) hρU
  obtain ⟨y₀, hy₀0, hy₀, hy₀U⟩ := H₁ p (mem_closedBall_self hρ.le)
  have hcont : ContinuousAt y₀ 0 :=
    hy₀.continuousOn.continuousAt (Icc_mem_nhds (by linarith) hε₁)
  obtain ⟨ε₂, hε₂, H₂⟩ := Metric.continuousAt_iff.1 hcont (ρ / 2) (by positivity)
  set ε := min ε₁ ε₂ / 2 with hε
  have hε0 : 0 < ε := by have := lt_min hε₁ hε₂; positivity
  have hεε₁ : ε < ε₁ := by have := min_le_left ε₁ ε₂; linarith
  have hεε₂ : ε < ε₂ := by have := min_le_right ε₁ ε₂; linarith
  have hsub : Icc (-ε) ε ⊆ Icc (-ε₁) ε₁ := Icc_subset_Icc (by linarith) hεε₁.le
  have hy₀' : IsSolOn F y₀ (Icc (-ε) ε) := hy₀.mono hsub
  have hy₀near : ∀ t ∈ Icc (-ε) ε, dist (y₀ t) p < ρ / 2 := by
    intro t ht
    have := H₂ (x := t) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rwa [hy₀0] at this
  have hy₀mono : StrictMonoOn (fun t => ν (y₀ t)) (Icc (-ε) ε) :=
    IsSolOn.strictMonoOn_of_pos ν hy₀' (fun t ht =>
      hρpos _ (mem_closedBall.2 (by linarith [hy₀near t ht])))
  have hmem0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hlo : ν (y₀ (-ε)) < ν p := by
    have := hy₀mono ⟨le_rfl, by linarith⟩ hmem0 (by linarith)
    simpa [hy₀0] using this
  have hhi : ν p < ν (y₀ ε) := by
    have := hy₀mono hmem0 ⟨by linarith, le_rfl⟩ (by linarith)
    simpa [hy₀0] using this
  set m := min (ν (y₀ ε) - ν p) (ν p - ν (y₀ (-ε))) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  set ε' := min (ρ / 2) (m / (‖ν‖ + 1)) with hε'
  have hnn : 0 ≤ ‖ν‖ := norm_nonneg _
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, Hδ⟩ := IsSolOn.continuous_dependence_at hU hF hmem0 hy₀' (fun t ht => hy₀U t (hsub ht)) hε'0
  -- facts about every solution starting in `B(p, δ₁)`
  have key : ∀ y : ℝ → E, IsSolOn F y (Icc (-ε) ε) → dist (y 0) p < δ₁ →
      (∀ t ∈ Icc (-ε) ε, y t ∈ U ∧ 0 < ν (F (y t))) ∧
        StrictMonoOn (fun t => ν (y t)) (Icc (-ε) ε) ∧
        ν (y (-ε)) < ν p ∧ ν p < ν (y ε) := by
    intro y hy hy0
    have hd := Hδ y hy (by rwa [hy₀0])
    have hnear : ∀ t ∈ Icc (-ε) ε, dist (y t) p < ρ := by
      intro t ht
      have h1 := hd t ht
      have h2 := hy₀near t ht
      have h3 : ε' ≤ ρ / 2 := min_le_left _ _
      calc dist (y t) p ≤ dist (y t) (y₀ t) + dist (y₀ t) p := dist_triangle _ _ _
        _ < ρ := by linarith
    have hpos : ∀ t ∈ Icc (-ε) ε, y t ∈ U ∧ 0 < ν (F (y t)) := fun t ht =>
      ⟨hρU (mem_closedBall.2 (hnear t ht).le), hρpos _ (mem_closedBall.2 (hnear t ht).le)⟩
    refine ⟨hpos, IsSolOn.strictMonoOn_of_pos ν hy (fun t ht => (hpos t ht).2), ?_, ?_⟩
    · have := nu_close ν hm0 (a := y (-ε)) (b := y₀ (-ε))
        ((hd (-ε) ⟨le_rfl, by linarith⟩).trans_le (min_le_right _ _))
      have := (abs_lt.1 this).2
      have : m ≤ ν p - ν (y₀ (-ε)) := min_le_right _ _
      linarith
    · have := nu_close ν hm0 (a := y ε) (b := y₀ ε)
        ((hd ε ⟨by linarith, le_rfl⟩).trans_le (min_le_right _ _))
      have := (abs_lt.1 this).1
      have : m ≤ ν (y₀ ε) - ν p := min_le_left _ _
      linarith
  have hroot : ∀ y : ℝ → E, IsSolOn F y (Icc (-ε) ε) → dist (y 0) p < δ₁ →
      ∃ t ∈ Ioo (-ε) ε, ν (y t) = ν p := by
    intro y hy hy0
    obtain ⟨-, -, hl, hh⟩ := key y hy hy0
    have hc : ContinuousOn (fun t => ν (y t)) (Icc (-ε) ε) :=
      ν.continuous.comp_continuousOn hy.continuousOn
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith) hc ⟨hl.le, hh.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hte⟩
    · rintro rfl; simp only at hte; linarith
    · rintro rfl; simp only at hte; linarith
  have hr : ∀ z, z ∈ ball p (min δ₁ ρ) → dist z p < δ₁ ∧ z ∈ closedBall p ρ := fun z hz =>
    ⟨(mem_ball.1 hz).trans_le (min_le_left _ _),
      mem_closedBall.2 ((mem_ball.1 hz).le.trans (min_le_right _ _))⟩
  refine ⟨ε, hε0, min δ₁ ρ, lt_min hδ₁ hρ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy0, hy, hyU⟩ := H₁ z (hr z hz).2
    exact ⟨y, hy0, hy.mono hsub, fun t ht => hyU t (hsub ht)⟩
  · intro y hy hy0
    have h := (hr _ hy0).1
    exact ⟨(key y hy h).1, (key y hy h).2.1, hroot y hy h⟩
  · intro y₀' hy₀' hy₀'0 t₀ ht₀ hroot₀ η hη
    have hd0 := (hr _ hy₀'0).1
    obtain ⟨hU', hmono, hl, hh⟩ := key y₀' hy₀' hd0
    have ht₀lo : -ε < t₀ := lt_of_le_of_ne ht₀.1 (by rintro rfl; linarith)
    have ht₀hi : t₀ < ε := lt_of_le_of_ne ht₀.2 (by rintro rfl; linarith)
    set η' := min η (min (t₀ + ε) (ε - t₀)) with hη'
    have hη'0 : 0 < η' := lt_min hη (lt_min (by linarith) (by linarith))
    have hη'η : η' ≤ η := min_le_left _ _
    have hη'1 : η' ≤ t₀ + ε := (min_le_right _ _).trans (min_le_left _ _)
    have hη'2 : η' ≤ ε - t₀ := (min_le_right _ _).trans (min_le_right _ _)
    have ha : t₀ - η' ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
    have hb : t₀ + η' ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
    have hga : ν (y₀' (t₀ - η')) < ν p := by
      have := hmono ha ht₀ (by linarith); simpa [hroot₀] using this
    have hgb : ν p < ν (y₀' (t₀ + η')) := by
      have := hmono ht₀ hb (by linarith); simpa [hroot₀] using this
    set m' := min (ν p - ν (y₀' (t₀ - η'))) (ν (y₀' (t₀ + η')) - ν p) with hm'
    have hm'0 : 0 < m' := lt_min (by linarith) (by linarith)
    have hε''0 : 0 < m' / (‖ν‖ + 1) := by positivity
    obtain ⟨δ', hδ', Hδ'⟩ := IsSolOn.continuous_dependence_at hU hF hmem0 hy₀' (fun t ht => (hU' t ht).1) hε''0
    refine ⟨min δ' (δ₁ - dist (y₀' 0) p), lt_min hδ' (by linarith), ?_⟩
    intro y hy hyd t ht hroot
    have hyδ : dist (y 0) (y₀' 0) < δ' := hyd.trans_le (min_le_left _ _)
    have hy0 : dist (y 0) p < δ₁ := by
      have := hyd.trans_le (min_le_right _ _)
      calc dist (y 0) p ≤ dist (y 0) (y₀' 0) + dist (y₀' 0) p := dist_triangle _ _ _
        _ < δ₁ := by linarith
    have hdd := Hδ' y hy hyδ
    obtain ⟨-, hmy, -, -⟩ := key y hy hy0
    have h1 := (abs_lt.1 (nu_close ν hm'0 (hdd _ ha))).2
    have h2 := (abs_lt.1 (nu_close ν hm'0 (hdd _ hb))).1
    have h1' : m' ≤ ν p - ν (y₀' (t₀ - η')) := min_le_left _ _
    have h2' : m' ≤ ν (y₀' (t₀ + η')) - ν p := min_le_right _ _
    have hyl : t₀ - η' < t := by
      by_contra hcon
      have := hmy.monotoneOn ht ha (not_lt.1 hcon)
      linarith
    have hyh : t < t₀ + η' := by
      by_contra hcon
      have := hmy.monotoneOn hb ht (not_lt.1 hcon)
      linarith
    rw [abs_lt]; constructor <;> linarith

/-- In the plane, a nonzero vector `v` has a linear functional `ν` with `ν v > 0`
(a transversal direction). -/
theorem exists_functional_pos {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ ν : ℝ × ℝ →L[ℝ] ℝ, 0 < ν v := by
  refine ⟨v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
  have : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h; simp only [not_or, not_not] at h; exact hv (Prod.ext h.1 h.2)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rcases this with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1]

end TuriMath.PoincareBendixson.Lemmas
