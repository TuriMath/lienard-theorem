import Mathlib
import Theorems.LienardTheorem.PB.Statement
import Theorems.LienardTheorem.PB.Lemmas.Omega
import Theorems.LienardTheorem.PB.Lemmas.FlowBox
import Theorems.LienardTheorem.PB.Lemmas.SectionTopo

/-!
# Lemma 3, part 3: monotone successive crossings of a section (dynamics)
(TuriMath/poincare-bendixson-theorem#6)

Setting of statement A: `F` is `C¹` on the open `U`, `x` is a forward solution.  The section is
`L = {z | ν z = c ∧ a ≤ σ z ∧ σ z ≤ b}` for continuous linear functionals `ν, σ` with
`(ν, σ)` injective (so `σ` is a coordinate along the line `ν = c`), with `L ⊆ U` and `ν ∘ F > 0`
on `L` (the flow crosses `L` upward).
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology Metric
open TuriMath.PoincareBendixson.A

/-- The setting of Lemma 3. -/
structure SecData (F : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (x : ℝ → ℝ × ℝ)
    (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c a b : ℝ) : Prop where
  hU : IsOpen U
  hF : ContDiffOn ℝ 1 F U
  hx : IsForwardSolution F U x
  ind : ∀ z, ν z = 0 → σ z = 0 → z = 0
  subU : ∀ z, ν z = c → a ≤ σ z → σ z ≤ b → z ∈ U
  pos : ∀ z, ν z = c → a ≤ σ z → σ z ≤ b → 0 < ν (F z)

variable {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ → ℝ × ℝ} {ν σ : ℝ × ℝ →L[ℝ] ℝ}
  {c a b : ℝ}

/-- The section segment. -/
def secL (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c a b : ℝ) : Set (ℝ × ℝ) :=
  {z | ν z = c ∧ a ≤ σ z ∧ σ z ≤ b}

/-- Standard coordinates `Φ z = (σ z, ν z - c)`. -/
def stdCoord (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (σ z, ν z - c)

theorem stdCoord_inj (h : SecData F U x ν σ c a b) {z w : ℝ × ℝ}
    (e : stdCoord ν σ c z = stdCoord ν σ c w) : z = w := by
  have h1 : σ z = σ w := (Prod.ext_iff.1 e).1
  have h2 : ν z = ν w := by have := (Prod.ext_iff.1 e).2; simp only [stdCoord] at this; linarith
  have := h.ind (z - w) (by rw [map_sub, h2, sub_self]) (by rw [map_sub, h1, sub_self])
  exact sub_eq_zero.1 this

theorem continuous_stdCoord (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c : ℝ) : Continuous (stdCoord ν σ c) := by
  unfold stdCoord; fun_prop

theorem mem_secL_iff {z : ℝ × ℝ} :
    z ∈ secL ν σ c a b ↔ stdCoord ν σ c z ∈ segSet a b := by
  simp only [secL, stdCoord, segSet, mem_ofPred_eq, sub_eq_zero]

/-- A forward solution is continuous on `[0,∞)`. -/
theorem SecData.continuousOn (h : SecData F U x ν σ c a b) : ContinuousOn x (Ici 0) :=
  fun t ht => (h.hx t ht).2.continuousWithinAt

/-! ### Periodicity from a repeated value -/

/-- If `x t = x t'` for `0 ≤ t < t'`, the solution is `(t'-t)`-periodic on `[0,∞)`. -/
theorem SecData.periodic (h : SecData F U x ν σ c a b) {t t' : ℝ} (ht : 0 ≤ t) (htt : t < t')
    (he : x t = x t') : ∀ s, 0 ≤ s → x (s + (t' - t)) = x s := by
  intro s hs
  set P := t' - t with hP
  have hP0 : 0 < P := sub_pos.2 htt
  set N := max s t with hN
  have hsN : s ≤ N := le_max_left _ _
  have htN : t ≤ N := le_max_right _ _
  have hy : IsSolOn F x (Icc 0 N) := (IsForwardSolution.isSolOn h.hx).mono
    (fun r hr => hr.1)
  have hz : IsSolOn F (fun r => x (r + P)) (Icc 0 N) := by
    have := (IsForwardSolution.isSolOn h.hx).shift (-P)
    have h' := this.mono (J := Icc 0 N) (by
      intro r hr; simp only [mem_preimage, mem_Ici]; linarith [hr.1])
    simpa [sub_neg_eq_add] using h'
  have ht' : t + P = t' := by rw [hP]; ring
  exact IsSolOn.eqOn_of_eq h.hU h.hF (t₀ := t) ⟨ht, htN⟩ hy (fun r hr => (h.hx r hr.1).1) hz
    (by show x (t + P) = x t; rw [ht']; exact he.symm) ⟨hs, hsN⟩

/-! ### Crossing direction -/

/-- At a time `t ≥ 0` at which `x t` is on the section, `ν ∘ x` is `> c` just after `t`
and (if `t > 0`) `< c` just before. -/
theorem SecData.cross_sign (h : SecData F U x ν σ c a b) {t : ℝ} (ht : 0 ≤ t)
    (hL : x t ∈ secL ν σ c a b) :
    (∃ δ > 0, ∀ t' ∈ Ioc t (t + δ), c < ν (x t')) ∧
      (0 < t → ∃ δ > 0, ∀ t' ∈ Ioo (t - δ) t, ν (x t') < c) := by
  obtain ⟨hc, ha, hb⟩ := hL
  have hpos : 0 < ν (F (x t)) := h.pos _ hc ha hb
  have hd : HasDerivWithinAt (fun r => ν (x r)) (ν (F (x t))) (Ici 0) t :=
    ν.hasFDerivAt.comp_hasDerivWithinAt t (h.hx t ht).2
  have ev := (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ev
  have key : ∀ t', 0 ≤ t' → t' ≠ t → |t' - t| < ε → 0 < slope (fun r => ν (x r)) t t' := by
    intro t' h0 hne hlt
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hlt, h0, hne⟩
  refine ⟨⟨ε / 2, by positivity, fun t' ht' => ?_⟩, fun htp => ⟨min ε t, lt_min hε htp, fun t' ht' => ?_⟩⟩
  · have := key t' (by linarith [ht'.1]) (ne_of_gt ht'.1) (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
    rw [slope_def_field] at this
    have h2 := (div_pos_iff_of_pos_right (sub_pos.2 ht'.1)).1 this
    linarith
  · have hm1 : min ε t ≤ ε := min_le_left _ _
    have hm2 : min ε t ≤ t := min_le_right _ _
    have := key t' (by linarith [ht'.1]) (ne_of_lt ht'.2) (by rw [abs_lt]; constructor <;> linarith [ht'.1, ht'.2])
    rw [slope_def_field] at this
    have hneg : t' - t < 0 := by linarith [ht'.2]
    have h3 : ν (x t') - ν (x t) = (ν (x t') - ν (x t)) / (t' - t) * (t' - t) :=
      (div_mul_cancel₀ _ hneg.ne).symm
    have := mul_neg_of_pos_of_neg this hneg
    linarith

/-! ### The triple lemma -/

/-- **Strict monotonicity of three successive crossings.**  If `t₁ < t₂ < t₃` are successive times
at which the solution is on the section `L` (no crossing strictly between), then the positions
`σ (x tᵢ)` are either all equal (periodic orbit) or strictly monotone. -/
theorem SecData.triple (h : SecData F U x ν σ c a b) {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h0 : 0 ≤ t₁)
    (m1 : x t₁ ∈ secL ν σ c a b) (m2 : x t₂ ∈ secL ν σ c a b) (m3 : x t₃ ∈ secL ν σ c a b)
    (n12 : ∀ t ∈ Ioo t₁ t₂, x t ∉ secL ν σ c a b) (n23 : ∀ t ∈ Ioo t₂ t₃, x t ∉ secL ν σ c a b) :
    (σ (x t₁) = σ (x t₂) ∧ σ (x t₂) = σ (x t₃)) ∨
      (σ (x t₁) < σ (x t₂) ∧ σ (x t₂) < σ (x t₃)) ∨
      (σ (x t₂) < σ (x t₁) ∧ σ (x t₃) < σ (x t₂)) := by
  have eqL : ∀ {p q : ℝ}, x p ∈ secL ν σ c a b → x q ∈ secL ν σ c a b → σ (x p) = σ (x q) →
      x p = x q := by
    intro p q hp hq hσ
    refine stdCoord_inj h ?_
    simp only [stdCoord]
    rw [hσ, hp.1, hq.1]
  -- a repeated value inside `[t₁, t₃]` forces `x t₂ = x t₁`
  have rep : ∀ p q : ℝ, t₁ ≤ p → p < q → q ≤ t₃ → (t₁ < p ∨ q < t₃) → x p = x q → x t₂ = x t₁ := by
    intro p q hp hpq hq hor he
    have hper := h.periodic (h0.trans hp) hpq he
    set P := q - p with hP
    have hP0 : 0 < P := sub_pos.2 hpq
    have hx1 : x (t₁ + P) = x t₁ := hper t₁ h0
    have hlt3 : t₁ + P < t₃ := by
      rcases hor with h' | h' <;> linarith
    have hmem : x (t₁ + P) ∈ secL ν σ c a b := by rw [hx1]; exact m1
    rcases lt_trichotomy (t₁ + P) t₂ with hlt | heq | hgt
    · exact absurd hmem (n12 _ ⟨by linarith, hlt⟩)
    · rw [← heq, hx1]
    · exact absurd hmem (n23 _ ⟨hgt, hlt3⟩)
  by_cases hσ12 : σ (x t₁) = σ (x t₂)
  · -- periodic case
    left
    refine ⟨hσ12, ?_⟩
    have he : x t₁ = x t₂ := eqL m1 m2 hσ12
    have hper := h.periodic h0 h12 he
    set P := t₂ - t₁ with hP
    have hP0 : 0 < P := sub_pos.2 h12
    have hx2 : x (t₂ + P) = x t₂ := hper t₂ (h0.trans h12.le)
    have ht3 : t₃ = t₂ + P := by
      rcases lt_trichotomy t₃ (t₂ + P) with hlt | heq | hgt
      · exfalso
        have := hper (t₃ - P) (by linarith)
        rw [sub_add_cancel] at this
        exact n12 (t₃ - P) ⟨by linarith, by linarith⟩ (by rw [← this]; exact m3)
      · exact heq
      · exfalso
        exact n23 (t₂ + P) ⟨by linarith, hgt⟩ (by rw [hx2]; exact m2)
    rw [ht3, hx2]
  · right
    have hne21 : x t₂ ≠ x t₁ := fun e => hσ12 (by rw [e])
    set A : ℝ → ℝ × ℝ := fun t => stdCoord ν σ c (x t) with hA
    have hAc : ContinuousOn A (Ici 0) :=
      (continuous_stdCoord ν σ c).comp_continuousOn h.continuousOn
    have hinj : InjOn A (Icc t₁ t₂) := by
      intro p hp q hq he
      have hxe : x p = x q := stdCoord_inj h he
      rcases lt_trichotomy p q with hpq | heq | hqp
      · exact absurd (rep p q hp.1 hpq (hq.2.trans h23.le) (Or.inr (by linarith [hq.2])) hxe) hne21
      · exact heq
      · exact absurd (rep q p hq.1 hqp (hp.2.trans h23.le) (Or.inr (by linarith [hp.2])) hxe.symm) hne21
    have hAt : ∀ t, x t ∈ secL ν σ c a b → A t = (σ (x t), 0) := by
      intro t ht; simp only [hA, stdCoord, ht.1, sub_self]
    obtain ⟨⟨δ1, hδ1, hup1⟩, -⟩ := h.cross_sign h0 m1
    obtain ⟨-, hdn2⟩ := h.cross_sign (h0.trans h12.le) m2
    obtain ⟨⟨δ2, hδ2, hup2⟩, -⟩ := h.cross_sign (h0.trans h12.le) m2
    obtain ⟨-, hdn3⟩ := h.cross_sign (h0.trans (h12.trans h23).le) m3
    obtain ⟨δ2', hδ2', hdn2'⟩ := hdn2 (by linarith)
    obtain ⟨δ3, hδ3, hdn3'⟩ := hdn3 (by linarith)
    have hmon := section_monotone_std (A := A) (y := A) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)
      (s₁ := σ (x t₁)) (s₂ := σ (x t₂)) (s₃ := σ (x t₃)) (a := a) (b := b) h12 h23 hσ12
      (hAc.mono (fun t ht => le_trans h0 ht.1)) hinj (hAt _ m1) (hAt _ m2)
      m1.2.1 m1.2.2 m2.2.1 m2.2.2 m3.2.1 m3.2.2
      (fun t ht hmem => n12 t ht (mem_secL_iff.2 hmem))
      (hAc.mono (fun t ht => le_trans (h0.trans h12.le) ht.1)) (hAt _ m2) (hAt _ m3)
      (fun t ht ⟨t', ht', he⟩ => by
        have hxe : x t' = x t := stdCoord_inj h he
        exact hne21 (rep t' t ht'.1 (lt_of_le_of_lt ht'.2 ht.1) ht.2.le (Or.inr ht.2) hxe))
      (fun t ht hmem => n23 t ht (mem_secL_iff.2 hmem))
      ⟨δ1, hδ1, fun t ht => by have := hup1 t ht; simp only [hA, stdCoord]; linarith⟩
      ⟨δ2' / 2, by positivity, fun t ht => by
        have := hdn2' t ⟨by linarith [ht.1], ht.2⟩; simp only [hA, stdCoord]; linarith⟩
      ⟨δ2, hδ2, fun t ht => by
        have := hup2 t ⟨ht.1, ht.2.le⟩; simp only [hA, stdCoord]; linarith⟩
      ⟨δ3, hδ3, fun t ht => by have := hdn3' t ht; simp only [hA, stdCoord]; linarith⟩
    -- exclude `σ₂ = σ₃`
    have hne32 : σ (x t₂) ≠ σ (x t₃) := by
      intro e
      exact hne21 (rep t₂ t₃ h12.le h23 le_rfl (Or.inl h12) (eqL m2 m3 e))
    rcases hmon with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact Or.inl ⟨h1, lt_of_le_of_ne h2' hne32⟩
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2' (Ne.symm hne32)⟩

/-! ### Crossing times: closed and discrete; no interior peak -/

/-- The set of crossing times of the section. -/
def crossT (x : ℝ → ℝ × ℝ) (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c a b : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ x t ∈ secL ν σ c a b}

theorem isClosed_secL (ν σ : ℝ × ℝ →L[ℝ] ℝ) (c a b : ℝ) : IsClosed (secL ν σ c a b) := by
  have : secL ν σ c a b = {z | ν z = c} ∩ ({z | a ≤ σ z} ∩ {z | σ z ≤ b}) := by
    ext z; simp [secL]
  rw [this]
  exact (isClosed_eq ν.continuous continuous_const).inter
    ((isClosed_le continuous_const σ.continuous).inter (isClosed_le σ.continuous continuous_const))

theorem SecData.isClosed_crossT (h : SecData F U x ν σ c a b) :
    IsClosed (crossT x ν σ c a b) := by
  have := h.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_secL ν σ c a b)
  exact this

/-- Crossing times are isolated. -/
theorem SecData.isolated (h : SecData F U x ν σ c a b) {t : ℝ} (ht : t ∈ crossT x ν σ c a b) :
    ∃ δ > 0, ∀ t' ∈ crossT x ν σ c a b, t' ≠ t → δ ≤ |t' - t| := by
  obtain ⟨⟨δr, hδr, hr⟩, hl⟩ := h.cross_sign ht.1 ht.2
  have hr' : ∀ t' ∈ crossT x ν σ c a b, t < t' → t' ≤ t + δr → False := by
    intro t' ht' h1 h2
    exact absurd ht'.2.1 (ne_of_gt (hr t' ⟨h1, h2⟩))
  by_cases ht0 : 0 < t
  · obtain ⟨δl, hδl, hl'⟩ := hl ht0
    refine ⟨min δr δl, lt_min hδr hδl, fun t' ht' hne => ?_⟩
    by_contra hcon
    rw [not_le, lt_min_iff] at hcon
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hcon
      exact absurd ht'.2.1 (ne_of_lt (hl' t' ⟨by linarith [hcon.2], hlt⟩))
    · rw [abs_of_pos (by linarith)] at hcon
      exact hr' t' ht' hgt (by linarith [hcon.1])
  · have ht00 : t = 0 := le_antisymm (not_lt.1 ht0) ht.1
    refine ⟨δr, hδr, fun t' ht' hne => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have : t < t' := lt_of_le_of_ne (ht00 ▸ ht'.1) (Ne.symm hne)
    rw [abs_of_pos (by linarith)] at hcon
    exact hr' t' ht' this (by linarith)

/-- **No interior peak.**  Three crossing times with positions `< m`, `> m`, `< m` are impossible. -/
theorem SecData.no_peak (h : SecData F U x ν σ c a b) {τ₁ τ₂ τ₃ m : ℝ}
    (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃)
    (m1 : τ₁ ∈ crossT x ν σ c a b) (m2 : τ₂ ∈ crossT x ν σ c a b) (m3 : τ₃ ∈ crossT x ν σ c a b)
    (v1 : σ (x τ₁) < m) (v2 : m < σ (x τ₂)) (v3 : σ (x τ₃) < m) : False := by
  set T := crossT x ν σ c a b with hT
  have hTc : IsClosed T := h.isClosed_crossT
  have hσc : ContinuousOn (fun t => σ (x t)) (Ici 0) := σ.continuous.comp_continuousOn h.continuousOn
  set K := T ∩ Icc τ₁ τ₃ with hK
  have hKc : IsCompact K := isCompact_Icc.inter_left hTc
  have hKne : K.Nonempty := ⟨τ₂, m2, h12.le, h23.le⟩
  have hKσ : ContinuousOn (fun t => σ (x t)) K := hσc.mono (fun t ht => ht.1.1)
  obtain ⟨tm, htmK, hmax⟩ := hKc.exists_isMaxOn hKne hKσ
  set M := σ (x tm) with hM
  have hM2 : σ (x τ₂) ≤ M := hmax ⟨m2, h12.le, h23.le⟩
  -- the set where the maximum is attained
  set K' := K ∩ (fun t => σ (x t)) ⁻¹' {M} with hK'
  have hK'c : IsCompact K' :=
    hKc.of_isClosed_subset (hKσ.preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton)
      inter_subset_left
  have hK'ne : K'.Nonempty := ⟨tm, htmK, rfl⟩
  have hts : sInf K' ∈ K' := hK'c.sInf_mem hK'ne
  set ts := sInf K' with hts_def
  have hmaxs : ∀ t ∈ K, σ (x t) ≤ σ (x ts) := by
    intro t ht
    have h1 : σ (x t) ≤ σ (x tm) := hmax ht
    have h2 : σ (x ts) = M := hts.2
    rw [h2]; exact h1
  have hσts : σ (x ts) = M := hts.2
  have hts1 : τ₁ < ts := by
    rcases eq_or_lt_of_le hts.1.2.1 with e | e
    · exfalso; rw [← e] at hσts; linarith
    · exact e
  have hts3 : ts < τ₃ := by
    rcases eq_or_lt_of_le hts.1.2.2 with e | e
    · exfalso; rw [e] at hσts; linarith
    · exact e
  have htsT : ts ∈ T := hts.1.1
  obtain ⟨δ, hδ, hiso⟩ := h.isolated htsT
  -- predecessor
  have hτ1le : τ₁ ≤ ts - δ := by
    have := hiso τ₁ m1 (ne_of_lt hts1)
    rw [abs_of_neg (by linarith)] at this; linarith
  set Kp := T ∩ Icc τ₁ (ts - δ) with hKp
  have hKpc : IsCompact Kp := isCompact_Icc.inter_left hTc
  have hKpne : Kp.Nonempty := ⟨τ₁, m1, le_rfl, hτ1le⟩
  have hpred := hKpc.sSup_mem hKpne
  set tp := sSup Kp with htp
  have htp_lt : tp < ts := by have := hpred.2.2; linarith
  have htp_ge : τ₁ ≤ tp := hpred.2.1
  have hpred_none : ∀ t ∈ T, tp < t → t < ts → False := by
    intro t ht h1 h2
    have := hiso t ht (ne_of_lt h2)
    rw [abs_of_neg (by linarith)] at this
    have hmem : t ∈ Kp := ⟨ht, by linarith, by linarith⟩
    exact absurd (le_csSup hKpc.bddAbove hmem) (not_le.2 h1)
  -- successor
  have hτ3ge : ts + δ ≤ τ₃ := by
    have := hiso τ₃ m3 (ne_of_gt hts3)
    rw [abs_of_pos (by linarith)] at this; linarith
  set Ks := T ∩ Icc (ts + δ) τ₃ with hKs
  have hKsc : IsCompact Ks := isCompact_Icc.inter_left hTc
  have hKsne : Ks.Nonempty := ⟨τ₃, m3, hτ3ge, le_rfl⟩
  have hsucc := hKsc.sInf_mem hKsne
  set tn := sInf Ks with htn
  have htn_gt : ts < tn := by have := hsucc.2.1; linarith
  have htn_le : tn ≤ τ₃ := hsucc.2.2
  have hsucc_none : ∀ t ∈ T, ts < t → t < tn → False := by
    intro t ht h1 h2
    have := hiso t ht (ne_of_gt h1)
    rw [abs_of_pos (by linarith)] at this
    have hmem : t ∈ Ks := ⟨ht, by linarith, by linarith [htn_le]⟩
    exact absurd (csInf_le hKsc.bddBelow hmem) (not_le.2 h2)
  have hpT : tp ∈ T := hpred.1
  have hnT : tn ∈ T := hsucc.1
  have hpK : tp ∈ K := ⟨hpT, htp_ge, by linarith⟩
  have hnK : tn ∈ K := ⟨hnT, by linarith, htn_le⟩
  have hlt_p : σ (x tp) < σ (x ts) := by
    refine lt_of_le_of_ne (hmaxs _ hpK) (fun e => ?_)
    have : tp ∈ K' := ⟨hpK, by simp only [mem_preimage, mem_singleton_iff]; rw [e, hσts]⟩
    exact absurd (csInf_le hK'c.bddBelow this) (not_le.2 htp_lt)
  have hle_n : σ (x tn) ≤ σ (x ts) := hmaxs _ hnK
  have := h.triple htp_lt htn_gt hpT.1 hpT.2 htsT.2 hnT.2
    (fun t ht hm => hpred_none t ⟨by linarith [ht.1, hpT.1], hm⟩ ht.1 ht.2)
    (fun t ht hm => hsucc_none t ⟨by linarith [ht.1, htsT.1], hm⟩ ht.1 ht.2)
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · linarith
  · linarith
  · linarith

/-! ### The orbit crosses near every ω-point of the section -/

/-- If `p ∈ ω(x)` lies in the open section segment, the orbit crosses the section at
arbitrarily late times arbitrarily close (in `σ`) to `p`. -/
theorem SecData.exists_crossing_near (h : SecData F U x ν σ c a b) {p : ℝ × ℝ}
    (hp : p ∈ omegaLim x) (hpc : ν p = c) (hpa : a < σ p) (hpb : σ p < b) {η : ℝ} (hη : 0 < η)
    (N : ℝ) : ∃ t ∈ crossT x ν σ c a b, N ≤ t ∧ |σ (x t) - σ p| < η := by
  have hpL : p ∈ secL ν σ c a b := ⟨hpc, hpa.le, hpb.le⟩
  have hpU : p ∈ U := h.subU p hpc hpa.le hpb.le
  obtain ⟨ε, hε, r, hr, Hex, Hbox, Hcont⟩ :=
    exists_transversal_box h.hU h.hF hpU ν (h.pos p hpc hpa.le hpb.le)
  obtain ⟨y₀, hy₀0, hy₀, hy₀U⟩ := Hex p (mem_ball_self hr)
  have hmem0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  -- how close the crossing point must be
  set η' := min η (min (σ p - a) (b - σ p)) with hη'
  have hη'0 : 0 < η' := lt_min hη (lt_min (by linarith) (by linarith))
  set η'' := η' / (‖σ‖ + 1) with hη''
  have hη''0 : 0 < η'' := by positivity
  -- crossing time of the nearby solutions is small
  obtain ⟨η₁, hη₁, hy₀near⟩ : ∃ η₁ > 0, ∀ t ∈ Icc (-ε) ε, |t| < η₁ → dist (y₀ t) p < η'' / 2 := by
    obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hy₀.continuousOn 0 hmem0) (η'' / 2)
      (by positivity)
    exact ⟨δ, hδ, fun t ht htd => by
      have := H ht (by rwa [Real.dist_eq, sub_zero])
      rwa [hy₀0] at this⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := Hcont y₀ hy₀ (by rw [hy₀0]; exact mem_ball_self hr) 0 hmem0
    (by rw [hy₀0, hpc]) η₁ hη₁
  obtain ⟨δ₂, hδ₂, H₂⟩ := IsSolOn.continuous_dependence_at h.hU h.hF hmem0 hy₀ hy₀U
    (ε := η'' / 2) (by positivity)
  -- the orbit returns near `p`
  have hfreq := (mem_omegaLim_iff x p).1 hp
  rw [mapClusterPt_iff_frequently] at hfreq
  have hev := hfreq (ball p (min (min δ₁ δ₂) r)) (ball_mem_nhds _ (lt_min (lt_min hδ₁ hδ₂) hr))
  rw [Filter.frequently_atTop] at hev
  obtain ⟨t₀, ht₀, ht₀b⟩ := hev (max N 0 + ε)
  have ht₀' : max N 0 + ε ≤ t₀ := ht₀
  have hNε : N + ε ≤ t₀ := by linarith [le_max_left N 0]
  have h0ε : ε ≤ t₀ := by linarith [le_max_right N 0]
  have hd0 : dist (x t₀) p < min (min δ₁ δ₂) r := ht₀b
  have hsol : IsSolOn F (fun s => x (s + t₀)) (Icc (-ε) ε) := by
    have := (IsForwardSolution.isSolOn h.hx).shift (-t₀)
    have h' := this.mono (J := Icc (-ε) ε) (by
      intro s hs; simp only [mem_preimage, mem_Ici]; linarith [hs.1])
    simpa [sub_neg_eq_add] using h'
  obtain ⟨-, -, τ, hτ, hτc⟩ := Hbox _ hsol (by
    show x (0 + t₀) ∈ ball p r
    rw [zero_add]; exact mem_ball.2 (hd0.trans_le (min_le_right _ _)))
  have hτI : τ ∈ Icc (-ε) ε := ⟨hτ.1.le, hτ.2.le⟩
  have hτsmall : |τ - 0| < η₁ := H₁ _ hsol (by
      show dist (x (0 + t₀)) (y₀ 0) < δ₁
      rw [zero_add, hy₀0]; exact hd0.trans_le ((min_le_left _ _).trans (min_le_left _ _))) τ hτI hτc
  rw [sub_zero] at hτsmall
  have hnear : dist (x (τ + t₀)) p < η'' := by
    have h1 := H₂ _ hsol (by
      show dist (x (0 + t₀)) (y₀ 0) < δ₂
      rw [zero_add, hy₀0]; exact hd0.trans_le ((min_le_left _ _).trans (min_le_right _ _))) τ hτI
    have h2 := hy₀near τ hτI hτsmall
    calc dist (x (τ + t₀)) p ≤ dist (x (τ + t₀)) (y₀ τ) + dist (y₀ τ) p := dist_triangle _ _ _
      _ < η'' := by linarith
  have hσclose : |σ (x (τ + t₀)) - σ p| < η' := nu_close σ hη'0 hnear
  have hνc : ν (x (τ + t₀)) = c := by rw [← hpc]; exact hτc
  have h1 := abs_lt.1 hσclose
  have h3 : η' ≤ σ p - a := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : η' ≤ b - σ p := (min_le_right _ _).trans (min_le_right _ _)
  have h5 : η' ≤ η := min_le_left _ _
  refine ⟨τ + t₀, ⟨by linarith [hτ.1], hνc, by linarith [h1.1], by linarith [h1.2]⟩,
    by linarith [hτ.1], lt_of_lt_of_le hσclose h5⟩

/-- **Lemma 3 (consequence).**  An ω-limit set meets the open section segment in at most one point. -/
theorem SecData.omegaLim_subsingleton (h : SecData F U x ν σ c a b) {p q : ℝ × ℝ}
    (hp : p ∈ omegaLim x) (hpc : ν p = c) (hpa : a < σ p) (hpb : σ p < b)
    (hq : q ∈ omegaLim x) (hqc : ν q = c) (hqa : a < σ q) (hqb : σ q < b) : p = q := by
  -- same `σ` gives the same point
  have fin : σ p = σ q → p = q := fun e =>
    sub_eq_zero.1 (h.ind (p - q) (by rw [map_sub, hpc, hqc, sub_self]) (by rw [map_sub, e, sub_self]))
  -- two points with `σ p < σ q` are impossible
  have main : ∀ {p q : ℝ × ℝ}, p ∈ omegaLim x → ν p = c → a < σ p → σ p < b → q ∈ omegaLim x →
      ν q = c → a < σ q → σ q < b → σ p < σ q → False := by
    intro p q hp hpc hpa hpb hq hqc hqa hqb hlt
    set η := (σ q - σ p) / 2 with hη
    have hη0 : 0 < η := by linarith
    obtain ⟨τ₁, m1, -, d1⟩ := h.exists_crossing_near hp hpc hpa hpb hη0 0
    obtain ⟨τ₂, m2, g2, d2⟩ := h.exists_crossing_near hq hqc hqa hqb hη0 (τ₁ + 1)
    obtain ⟨τ₃, m3, g3, d3⟩ := h.exists_crossing_near hp hpc hpa hpb hη0 (τ₂ + 1)
    have := abs_lt.1 d1; have := abs_lt.1 d2; have := abs_lt.1 d3
    exact h.no_peak (m := (σ p + σ q) / 2) (by linarith) (by linarith) m1 m2 m3
      (by linarith) (by linarith) (by linarith)
  rcases lt_trichotomy (σ p) (σ q) with hlt | heq | hgt
  · exact (main hp hpc hpa hpb hq hqc hqa hqb hlt).elim
  · exact fin heq
  · exact (main hq hqc hqa hqb hp hpc hpa hpb hgt).elim

end TuriMath.PoincareBendixson.Lemmas
