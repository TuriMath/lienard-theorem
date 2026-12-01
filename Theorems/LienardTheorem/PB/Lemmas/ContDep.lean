import Mathlib
import Theorems.LienardTheorem.PB.Lemmas.Sol

/-!
# Lemma 1, part 2: continuous dependence and uniqueness (TuriMath/poincare-bendixson-theorem#4)

For `F` of class `C¹` on an open `U`: a solution `y` on `[a,b]` inside `U` is stable under
perturbation of the initial value, among *all* solutions `z` of `z' = F z` on `[a,b]`
(`z` is not assumed to stay in `U`; this is part of the conclusion). Uniqueness follows.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C¹` field on an open set is Lipschitz on each compact subset of the open set. -/
theorem exists_lipschitzOnWith_of_compact {U S : Set E} {F : E → E} (hF : ContDiffOn ℝ 1 F U)
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) : ∃ K, LipschitzOnWith K F S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro x hx
  obtain ⟨K, t, ht, hl⟩ := ((hF.contDiffAt (hU.mem_nhds (hSU hx)))).exists_lipschitzOnWith
  exact ⟨K, S ∩ t, inter_mem_nhdsWithin S ht, hl.mono inter_subset_right⟩


/-- **Continuous dependence on the initial point** (forward in time). -/
theorem IsSolOn.continuous_dependence [ProperSpace E] {U : Set E} {F : E → E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {y : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hy : IsSolOn F y (Icc a b)) (hyU : ∀ t ∈ Icc a b, y t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → E, IsSolOn F z (Icc a b) → dist (z a) (y a) < δ →
      ∀ t ∈ Icc a b, dist (z t) (y t) < ε := by
  have hS : IsCompact (y '' Icc a b) := isCompact_Icc.image_of_continuousOn hy.continuousOn
  have hSU : y '' Icc a b ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hyU t ht
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_compact hF hU (hS.cthickening (r := η)) hηU
  set ε' := min ε η with hε'
  have hε'0 : 0 < ε' := lt_min hε hη
  set δ := ε' / 2 / Real.exp (K * (b - a)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ * Real.exp (K * (b - a)) = ε' / 2 := by
    rw [hδ]; field_simp
  have hδle : δ ≤ ε' := by
    rw [hδ]
    have : 1 ≤ Real.exp (K * (b - a)) := Real.one_le_exp (by positivity)
    calc ε' / 2 / Real.exp (K * (b - a)) ≤ ε' / 2 / 1 := by gcongr
      _ ≤ ε' := by linarith
  refine ⟨δ, hδ0, fun z hz hza => ?_⟩
  have key : ∀ t ∈ Icc a b, dist (z t) (y t) < ε' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t', ht', hlt'⟩ := hcon
    set Bad : Set ℝ := Icc a b ∩ {t | ε' ≤ dist (z t) (y t)} with hBad
    have hg : ContinuousOn (fun t => dist (z t) (y t)) (Icc a b) :=
      fun t ht => Filter.Tendsto.dist (hz.continuousOn t ht) (hy.continuousOn t ht)
    have hBadc : IsClosed Bad :=
      hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : Bad.Nonempty := ⟨t', ht', hlt'⟩
    have hbdd : BddBelow Bad := ⟨a, fun s hs => hs.1.1⟩
    set t₁ := sInf Bad with ht₁
    have ht₁B : t₁ ∈ Bad := hBadc.csInf_mem hne hbdd
    have hbefore : ∀ s ∈ Ico a t₁, dist (z s) (y s) < ε' := by
      intro s hs
      by_contra hs'
      push Not at hs'
      have : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans ht₁B.1.2⟩, hs'⟩
      exact absurd (csInf_le hbdd this) (not_le.2 hs.2)
    have ha1 : a < t₁ := by
      rcases ht₁B.1.1.eq_or_lt with h | h
      · exfalso
        have h2 := ht₁B.2
        rw [← h] at h2
        have : dist (z a) (y a) < ε' := lt_of_lt_of_le hza hδle
        exact absurd h2 (not_le.2 this)
      · exact h
    have hzs : IsSolOn F z (Icc a t₁) := hz.mono (Icc_subset_Icc_right ht₁B.1.2)
    have hys : IsSolOn F y (Icc a t₁) := hy.mono (Icc_subset_Icc_right ht₁B.1.2)
    have hmem : ∀ s ∈ Ico a t₁, ∀ w, dist w (y s) ≤ ε' → w ∈ cthickening η (y '' Icc a b) := by
      intro s hs w hw
      exact mem_cthickening_of_dist_le w (y s) η _
        ⟨s, ⟨hs.1, hs.2.le.trans ht₁B.1.2⟩, rfl⟩ (hw.trans (min_le_right _ _))
    have hIco : ∀ s ∈ Ico a t₁, s ∈ Icc a b := fun s hs => ⟨hs.1, hs.2.le.trans ht₁B.1.2⟩
    have hzm : ∀ s ∈ Ico a t₁, z s ∈ cthickening η (y '' Icc a b) := fun s hs =>
      hmem s hs _ (hbefore s hs).le
    have hym : ∀ s ∈ Ico a t₁, y s ∈ cthickening η (y '' Icc a b) := fun s hs =>
      self_subset_cthickening _ ⟨s, hIco s hs, rfl⟩
    have hG := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
      (s := fun _ => cthickening η (y '' Icc a b)) (K := K) (a := a) (b := t₁) (δ := δ)
      (fun t _ => hK) hzs.continuousOn (fun t ht => hzs.hasDerivWithinAt_Ici ht) hzm
      hys.continuousOn (fun t ht => hys.hasDerivWithinAt_Ici ht) hym hza.le t₁ ⟨ha1.le, le_rfl⟩
    have hexp : Real.exp (K * (t₁ - a)) ≤ Real.exp (K * (b - a)) :=
      Real.exp_le_exp.2 (by have := ht₁B.1.2; gcongr)
    have : dist (z t₁) (y t₁) ≤ ε' / 2 := by
      calc _ ≤ δ * Real.exp (K * (t₁ - a)) := hG
        _ ≤ δ * Real.exp (K * (b - a)) := by gcongr
        _ = ε' / 2 := hδε
    have := ht₁B.2
    simp only [mem_ofPred_eq] at this
    linarith
  exact fun t ht => (key t ht).trans_le (min_le_left _ _)

theorem preimage_neg_Icc (a b : ℝ) : (fun t : ℝ => -t) ⁻¹' Icc a b = Icc (-b) (-a) := by
  ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **Continuous dependence on the initial point** (backward in time, initial time `b`). -/
theorem IsSolOn.continuous_dependence_bwd [ProperSpace E] {U : Set E} {F : E → E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {y : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hy : IsSolOn F y (Icc a b)) (hyU : ∀ t ∈ Icc a b, y t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → E, IsSolOn F z (Icc a b) → dist (z b) (y b) < δ →
      ∀ t ∈ Icc a b, dist (z t) (y t) < ε := by
  have hy' := hy.neg
  rw [preimage_neg_Icc] at hy'
  obtain ⟨δ, hδ, H⟩ := IsSolOn.continuous_dependence (F := fun z => -F z) hU hF.neg
    (neg_le_neg hab) hy' (fun t ht => hyU (-t) (by
      have : t ∈ (fun t : ℝ => -t) ⁻¹' Icc a b := by rw [preimage_neg_Icc]; exact ht
      exact this)) hε
  refine ⟨δ, hδ, fun z hz hzb t ht => ?_⟩
  have hz' := hz.neg
  rw [preimage_neg_Icc] at hz'
  have := H _ hz' (by simpa using hzb) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using this

/-- **Continuous dependence on the initial point**, with initial time `t₀ ∈ [a,b]`. -/
theorem IsSolOn.continuous_dependence_at [ProperSpace E] {U : Set E} {F : E → E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {y : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hy : IsSolOn F y (Icc a b)) (hyU : ∀ t ∈ Icc a b, y t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℝ → E, IsSolOn F z (Icc a b) → dist (z t₀) (y t₀) < δ →
      ∀ t ∈ Icc a b, dist (z t) (y t) < ε := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := IsSolOn.continuous_dependence hU hF ht₀.2 (hy.mono (Icc_subset_Icc_left ht₀.1))
    (fun t ht => hyU t ⟨ht₀.1.trans ht.1, ht.2⟩) hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := IsSolOn.continuous_dependence_bwd hU hF ht₀.1
    (hy.mono (Icc_subset_Icc_right ht₀.2)) (fun t ht => hyU t ⟨ht.1, ht.2.trans ht₀.2⟩) hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzt t ht => ?_⟩
  rcases le_total t₀ t with h | h
  · exact H₁ z (hz.mono (Icc_subset_Icc_left ht₀.1)) (hzt.trans_le (min_le_left _ _)) t ⟨h, ht.2⟩
  · exact H₂ z (hz.mono (Icc_subset_Icc_right ht₀.2)) (hzt.trans_le (min_le_right _ _)) t ⟨ht.1, h⟩

/-- **Uniqueness**: two solutions on `[a,b]`, one of which stays in `U`, that agree at one time
agree on all of `[a,b]`. -/
theorem IsSolOn.eqOn_of_eq [ProperSpace E] {U : Set E} {F : E → E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {y z : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hy : IsSolOn F y (Icc a b)) (hyU : ∀ t ∈ Icc a b, y t ∈ U) (hz : IsSolOn F z (Icc a b))
    (h : z t₀ = y t₀) : EqOn z y (Icc a b) := by
  intro t ht
  by_contra hne
  have hpos : 0 < dist (z t) (y t) := dist_pos.2 hne
  obtain ⟨δ, hδ, H⟩ := IsSolOn.continuous_dependence_at hU hF ht₀ hy hyU hpos
  exact lt_irrefl _ (H z hz (by rw [h, dist_self]; exact hδ) t ht)

end TuriMath.PoincareBendixson.Lemmas
