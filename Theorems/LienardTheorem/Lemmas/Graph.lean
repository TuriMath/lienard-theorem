import Mathlib
import Theorems.LienardTheorem.Lemmas.HalfTurn

/-!
# Lemma 6 (part 2): graphs of half-turn arcs, and monotonicity of the half-turn map

* `exists_inv_mono`, `exists_inv_anti`: a continuous inverse of a strictly monotone continuous
  function on `[a, b]`.
* `arcs_disjoint`: first half-turns from different points of the positive `y`-axis never meet.
* `halfTurn_mono`: if `α₁ < α₂` then the half-turn from `(0, α₂)` reaches further right and ends
  lower: `β(α₁) < β(α₂)`.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma6

open TuriMath.LienardTheorem.A

/-- Continuous inverse of a strictly increasing continuous function on `[a, b]`. -/
lemma exists_inv_mono {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hm : StrictMonoOn φ (Icc a b)) :
    ∃ T : ℝ → ℝ, Continuous T ∧ (∀ c ∈ Icc (φ a) (φ b), T c ∈ Icc a b ∧ φ (T c) = c) ∧
      ∀ t ∈ Icc a b, T (φ t) = t := by
  set P : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ) with hP
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPm : ∀ t, P t ∈ Icc a b := fun t => Subtype.mem _
  have hPid : ∀ t ∈ Icc a b, P t = t := fun t ht => by simp [hP, projIcc_of_mem _ ht]
  set ψ : ℝ → ℝ := fun t => φ (P t) + (t - P t) with hψ
  have hψc : Continuous ψ :=
    (hc.comp_continuous hPc hPm).add (continuous_id.sub hPc)
  have hψid : ∀ t ∈ Icc a b, ψ t = φ t := fun t ht => by simp [hψ, hPid t ht]
  have hPmono : Monotone P := fun s t hst => by
    simp only [hP]; exact_mod_cast monotone_projIcc hab hst
  have hψm : StrictMono ψ := by
    intro s t hst
    simp only [hψ]
    rcases (hPmono hst.le).lt_or_eq with h1 | h1
    · have := hm (hPm s) (hPm t) h1
      have h2 : s - P s ≤ t - P t := by
        simp only [hP]
        rcases le_or_gt s a with hs | hs
        · rw [projIcc_of_le_left hab hs]
          rcases le_or_gt t a with ht | ht
          · rw [projIcc_of_le_left hab ht]; simp; linarith
          · rcases le_or_gt t b with ht' | ht'
            · rw [projIcc_of_mem hab ⟨ht.le, ht'⟩]; simp; linarith
            · rw [projIcc_of_right_le hab ht'.le]; simp; linarith
        · rcases le_or_gt s b with hs' | hs'
          · rw [projIcc_of_mem hab ⟨hs.le, hs'⟩]
            rcases le_or_gt t b with ht' | ht'
            · rw [projIcc_of_mem hab ⟨by linarith, ht'⟩]; simp
            · rw [projIcc_of_right_le hab ht'.le]; simp; linarith
          · rw [projIcc_of_right_le hab hs'.le, projIcc_of_right_le hab (by linarith)]; simp
            linarith
      linarith
    · rw [h1]
      have : s - P s < t - P t := by
        have := hst; linarith [h1]
      linarith
  have htop : Tendsto ψ atTop atTop := by
    refine (tendsto_atTop_add_const_left atTop (φ b - b) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    simp only [hψ, hP, projIcc_of_right_le hab ht, id]; ring
  have hbot : Tendsto ψ atBot atBot := by
    refine (tendsto_atBot_add_const_left atBot (φ a - a) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht
    simp only [hψ, hP, projIcc_of_le_left hab ht, id]; ring
  have hsurj : Function.Surjective ψ := hψc.surjective htop hbot
  set T := Function.surjInv hsurj with hT
  have hTr : ∀ c, ψ (T c) = c := Function.surjInv_eq hsurj
  have hTl : ∀ t, T (ψ t) = t := fun t => hψm.injective (hTr _)
  have hTm : Monotone T := by
    intro c d hcd
    by_contra hlt; rw [not_le] at hlt
    have := hψm hlt; rw [hTr, hTr] at this; linarith
  have hTc : Continuous T := hTm.continuous_of_surjective (fun t => ⟨ψ t, hTl t⟩)
  refine ⟨T, hTc, fun c hc' => ?_, fun t ht => by rw [← hψid t ht, hTl]⟩
  have hmem : T c ∈ Icc a b := by
    constructor
    · by_contra hlt; rw [not_le] at hlt
      have := hψm hlt; rw [hTr, hψid a ⟨le_rfl, hab⟩] at this; linarith [hc'.1]
    · by_contra hlt; rw [not_le] at hlt
      have := hψm hlt; rw [hTr, hψid b ⟨hab, le_rfl⟩] at this; linarith [hc'.2]
  exact ⟨hmem, by rw [← hψid _ hmem, hTr]⟩

/-- Continuous inverse of a strictly decreasing continuous function on `[a, b]`. -/
lemma exists_inv_anti {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hm : StrictAntiOn φ (Icc a b)) :
    ∃ T : ℝ → ℝ, Continuous T ∧ (∀ c ∈ Icc (φ b) (φ a), T c ∈ Icc a b ∧ φ (T c) = c) ∧
      ∀ t ∈ Icc a b, T (φ t) = t := by
  obtain ⟨T, hTc, h1, h2⟩ := exists_inv_mono (φ := fun t => -φ t) hab hc.neg
    (fun s hs t ht hst => neg_lt_neg (hm hs ht hst))
  refine ⟨fun c => T (-c), hTc.comp continuous_neg, fun c hc' => ?_, fun t ht => by simpa using h2 t ht⟩
  obtain ⟨hm', he⟩ := h1 (-c) ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  exact ⟨hm', by linarith⟩

/-- IVT comparison: `u < v` at one end and never equal, so `u < v` throughout. -/
lemma lt_of_never_eq {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) {c : ℝ} (hc : c ∈ Icc a b) (hlt : u c < v c)
    (hne : ∀ d ∈ Icc a b, u d ≠ v d) : ∀ d ∈ Icc a b, u d < v d := by
  intro d hd
  by_contra hge; rw [not_lt] at hge
  have hconn : IsPreconnected (Icc a b) := isPreconnected_Icc
  have := hconn.intermediate_value₂ hc hd hu hv hlt.le hge
  obtain ⟨e, he, heq⟩ := this
  exact hne e he heq

variable {f g : ℝ → ℝ} {p : ℝ}

lemma HalfTurn.x_strictMono (H : Hyp f g p) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) {τ tc : ℝ}
    (ht : HalfTurn f g z τ tc) : StrictMonoOn (fun t => (z t).1) (Icc 0 tc) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 tc)
    (fun t ht' => (x_hasDerivAt (hz t ht'.1)).continuousAt.continuousWithinAt) fun t ht' => ?_
  rw [interior_Icc] at ht'
  rw [(x_hasDerivAt (hz t ht'.1.le)).deriv]
  linarith [ht.s_pos t ⟨ht'.1.le, ht'.2⟩]

lemma HalfTurn.x_strictAnti (H : Hyp f g p) {z : ℝ → ℝ × ℝ} (hz : IsSol f g z) {τ tc : ℝ}
    (ht : HalfTurn f g z τ tc) : StrictAntiOn (fun t => (z t).1) (Icc tc τ) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc tc τ)
    (fun t ht' => (x_hasDerivAt (hz t (ht.tc_pos.le.trans ht'.1))).continuousAt.continuousWithinAt)
    fun t ht' => ?_
  rw [interior_Icc] at ht'
  rw [(x_hasDerivAt (hz t (ht.tc_pos.le.trans ht'.1.le))).deriv]
  linarith [ht.s_neg t ⟨ht'.1, ht'.2.le⟩]

lemma arcs_disjoint_aux (H : Hyp f g p) {α1 α2 : ℝ} (hne : α1 ≠ α2) (hα2 : 0 < α2)
    {z1 z2 : ℝ → ℝ × ℝ} (hz1 : IsSol f g z1) (hz2 : IsSol f g z2) (hz10 : z1 0 = (0, α1))
    (hz20 : z2 0 = (0, α2)) {τ1 tc1 : ℝ} (ht1 : HalfTurn f g z1 τ1 tc1) {s1 s2 : ℝ}
    (hs1 : s1 ∈ Icc 0 τ1) (hs2 : 0 ≤ s2) (h21 : s2 ≤ s1) : z1 s1 ≠ z2 s2 := by
  intro he
  have := shift_of_meet H hz1 hz2 hs2 h21 he 0 le_rfl
  rw [hz20, zero_add] at this
  set d := s1 - s2
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hdτ : d ≤ τ1 := by simp only [d]; linarith [hs1.2]
  rcases hd0.eq_or_lt with h0 | h0
  · rw [← h0, hz10] at this; exact hne (congrArg Prod.snd this).symm
  rcases hdτ.lt_or_eq with h1 | h1
  · have := congrArg Prod.fst this; simp at this
    linarith [ht1.x_pos d ⟨h0, h1⟩]
  · rw [h1] at this
    have := congrArg Prod.snd this; simp at this
    linarith [ht1.y_end]

/-- First half-turns from different points of the positive `y`-axis never meet. -/
lemma arcs_disjoint (H : Hyp f g p) {α1 α2 : ℝ} (hne : α1 ≠ α2) (hα1 : 0 < α1) (hα2 : 0 < α2)
    {z1 z2 : ℝ → ℝ × ℝ} (hz1 : IsSol f g z1) (hz2 : IsSol f g z2) (hz10 : z1 0 = (0, α1))
    (hz20 : z2 0 = (0, α2)) {τ1 tc1 τ2 tc2 : ℝ} (ht1 : HalfTurn f g z1 τ1 tc1)
    (ht2 : HalfTurn f g z2 τ2 tc2) {s1 s2 : ℝ} (hs1 : s1 ∈ Icc 0 τ1) (hs2 : s2 ∈ Icc 0 τ2) :
    z1 s1 ≠ z2 s2 := by
  rcases le_total s2 s1 with h | h
  · exact arcs_disjoint_aux H hne hα2 hz1 hz2 hz10 hz20 ht1 hs1 hs2.1 h
  · exact fun he => arcs_disjoint_aux H (Ne.symm hne) hα1 hz2 hz1 hz20 hz10 ht2 hs2 hs1.1 h he.symm

/-- Upper and lower graphs of a half-turn arc. -/
structure Graphs (f g : ℝ → ℝ) (z : ℝ → ℝ × ℝ) (τ tc : ℝ) (U L : ℝ → ℝ) (TU TL : ℝ → ℝ) :
    Prop where
  TU_mem : ∀ c ∈ Icc 0 (z tc).1, TU c ∈ Icc 0 tc
  TU_x : ∀ c ∈ Icc 0 (z tc).1, (z (TU c)).1 = c
  U_def : ∀ c, U c = (z (TU c)).2
  TU_zero : TU 0 = 0
  TU_top : TU (z tc).1 = tc
  U_cont : ContinuousOn U (Icc 0 (z tc).1)
  TL_mem : ∀ c ∈ Icc 0 (z tc).1, TL c ∈ Icc tc τ
  TL_x : ∀ c ∈ Icc 0 (z tc).1, (z (TL c)).1 = c
  L_def : ∀ c, L c = (z (TL c)).2
  TL_zero : TL 0 = τ
  TL_top : TL (z tc).1 = tc
  L_cont : ContinuousOn L (Icc 0 (z tc).1)

lemma exists_graphs (H : Hyp f g p) {α : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsSol f g z)
    (hz0 : z 0 = (0, α)) {τ tc : ℝ} (ht : HalfTurn f g z τ tc) :
    ∃ U L TU TL, Graphs f g z τ tc U L TU TL := by
  have hx0 : (z 0).1 = 0 := by rw [hz0]
  have hzc : ContinuousOn z (Ici 0) := hz.continuousOn
  obtain ⟨TU, hTUc, hTU1, hTU2⟩ := exists_inv_mono ht.tc_pos.le
    ((continuous_fst.comp_continuousOn hzc).mono Icc_subset_Ici_self) (ht.x_strictMono H hz)
  obtain ⟨TL, hTLc, hTL1, hTL2⟩ := exists_inv_anti ht.tc_lt.le
    ((continuous_fst.comp_continuousOn hzc).mono fun t h => ht.tc_pos.le.trans h.1)
    (ht.x_strictAnti H hz)
  replace hTU1 : ∀ c ∈ Icc 0 (z tc).1, TU c ∈ Icc 0 tc ∧ (z (TU c)).1 = c := fun c hc =>
    hTU1 c (by simp only [Function.comp, hx0]; exact hc)
  replace hTL1 : ∀ c ∈ Icc 0 (z tc).1, TL c ∈ Icc tc τ ∧ (z (TL c)).1 = c := fun c hc =>
    hTL1 c (by simp only [Function.comp, ht.x_end]; exact hc)
  refine ⟨fun c => (z (TU c)).2, fun c => (z (TL c)).2, TU, TL, fun c hc => (hTU1 c hc).1,
    fun c hc => (hTU1 c hc).2, fun _ => rfl, by simpa [hx0] using hTU2 0 ⟨le_rfl, ht.tc_pos.le⟩,
    hTU2 tc ⟨ht.tc_pos.le, le_rfl⟩, ?_, fun c hc => (hTL1 c hc).1, fun c hc => (hTL1 c hc).2,
    fun _ => rfl, by simpa [ht.x_end] using hTL2 τ ⟨ht.tc_lt.le, le_rfl⟩,
    hTL2 tc ⟨le_rfl, ht.tc_lt.le⟩, ?_⟩
  · exact (continuous_snd.comp_continuousOn hzc).comp hTUc.continuousOn
      fun c hc => (hTU1 c hc).1.1
  · exact (continuous_snd.comp_continuousOn hzc).comp hTLc.continuousOn
      fun c hc => ht.tc_pos.le.trans (hTL1 c hc).1.1

/-- **Ordering of the graphs** of two half-turn arcs. -/
theorem graphs_order (H : Hyp f g p) {α1 α2 : ℝ} (hα1 : 0 < α1) (h12 : α1 < α2)
    {z1 z2 : ℝ → ℝ × ℝ} (hz1 : IsSol f g z1) (hz2 : IsSol f g z2) (hz10 : z1 0 = (0, α1))
    (hz20 : z2 0 = (0, α2)) {τ1 tc1 τ2 tc2 : ℝ} (ht1 : HalfTurn f g z1 τ1 tc1)
    (ht2 : HalfTurn f g z2 τ2 tc2) {U1 L1 TU1 TL1 U2 L2 TU2 TL2 : ℝ → ℝ}
    (G1 : Graphs f g z1 τ1 tc1 U1 L1 TU1 TL1) (G2 : Graphs f g z2 τ2 tc2 U2 L2 TU2 TL2) :
    (z1 tc1).1 < (z2 tc2).1 ∧ (∀ c ∈ Icc 0 (z1 tc1).1, U1 c < U2 c) ∧
      (∀ c ∈ Icc 0 (z1 tc1).1, L2 c < L1 c) := by
  have hα2 : 0 < α2 := hα1.trans h12
  set m1 := (z1 tc1).1
  set m2 := (z2 tc2).1
  have hdisj : ∀ {s1 s2 : ℝ}, s1 ∈ Icc 0 τ1 → s2 ∈ Icc 0 τ2 → z1 s1 ≠ z2 s2 := fun h1 h2 =>
    arcs_disjoint H h12.ne hα1 hα2 hz1 hz2 hz10 hz20 ht1 ht2 h1 h2
  -- upper graphs never meet
  have hU : ∀ c, c ∈ Icc 0 m1 → c ∈ Icc 0 m2 → U1 c ≠ U2 c := by
    intro c hc1 hc2 he
    rw [G1.U_def, G2.U_def] at he
    exact hdisj ⟨(G1.TU_mem c hc1).1, (G1.TU_mem c hc1).2.trans ht1.tc_lt.le⟩
      ⟨(G2.TU_mem c hc2).1, (G2.TU_mem c hc2).2.trans ht2.tc_lt.le⟩
      (Prod.ext (by rw [G1.TU_x c hc1, G2.TU_x c hc2]) he)
  have hL : ∀ c, c ∈ Icc 0 m1 → c ∈ Icc 0 m2 → L1 c ≠ L2 c := by
    intro c hc1 hc2 he
    rw [G1.L_def, G2.L_def] at he
    exact hdisj ⟨ht1.tc_pos.le.trans (G1.TL_mem c hc1).1, (G1.TL_mem c hc1).2⟩
      ⟨ht2.tc_pos.le.trans (G2.TL_mem c hc2).1, (G2.TL_mem c hc2).2⟩
      (Prod.ext (by rw [G1.TL_x c hc1, G2.TL_x c hc2]) he)
  have hU0 : U1 0 < U2 0 := by
    rw [G1.U_def, G2.U_def, G1.TU_zero, G2.TU_zero, hz10, hz20]; exact h12
  have hm1 : 0 < m1 := ht1.x_pos tc1 ⟨ht1.tc_pos, ht1.tc_lt⟩
  have hm2 : 0 < m2 := ht2.x_pos tc2 ⟨ht2.tc_pos, ht2.tc_lt⟩
  -- the second arc reaches further right
  have h_m : m1 < m2 := by
    by_contra hle; rw [not_lt] at hle
    have hsub : ∀ c ∈ Icc 0 m2, c ∈ Icc 0 m1 := fun c hc => ⟨hc.1, hc.2.trans hle⟩
    have hlt := lt_of_never_eq (G1.U_cont.mono fun c hc => hsub c hc) G2.U_cont
      ⟨le_rfl, hm2.le⟩ hU0 (fun c hc => hU c (hsub c hc) hc) m2 ⟨hm2.le, le_rfl⟩
    have e2 : U2 m2 = bigF f m2 := by rw [G2.U_def, G2.TU_top, ht2.s_zero]
    have e1 : bigF f m2 ≤ U1 m2 := by
      rw [G1.U_def]
      have hmem := G1.TU_mem m2 (hsub m2 ⟨hm2.le, le_rfl⟩)
      have hx := G1.TU_x m2 (hsub m2 ⟨hm2.le, le_rfl⟩)
      rcases hmem.2.lt_or_eq with h | h
      · have := ht1.s_pos _ ⟨hmem.1, h⟩; rw [hx] at this; exact this.le
      · rw [h, ht1.s_zero]; rw [h] at hx; rw [hx]
    linarith
  have hsub : ∀ c ∈ Icc 0 m1, c ∈ Icc 0 m2 := fun c hc => ⟨hc.1, hc.2.trans h_m.le⟩
  refine ⟨h_m, lt_of_never_eq G1.U_cont (G2.U_cont.mono fun c hc => hsub c hc) ⟨le_rfl, hm1.le⟩
    hU0 (fun c hc => hU c hc (hsub c hc)), ?_⟩
  -- lower graphs: compare at `m1`, then carry to `0`
  have hLm1 : L2 m1 < L1 m1 := by
    have e1 : L1 m1 = bigF f m1 := by rw [G1.L_def, G1.TL_top, ht1.s_zero]
    rw [e1, G2.L_def]
    have hmem := G2.TL_mem m1 (hsub m1 ⟨hm1.le, le_rfl⟩)
    have hx := G2.TL_x m1 (hsub m1 ⟨hm1.le, le_rfl⟩)
    have hne : TL2 m1 ≠ tc2 := fun h => by rw [h] at hx; exact h_m.ne hx.symm
    have := ht2.s_neg _ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
    rw [hx] at this; exact this
  exact lt_of_never_eq (G2.L_cont.mono fun c hc => hsub c hc) G1.L_cont ⟨hm1.le, le_rfl⟩ hLm1
    (fun c hc he => hL c hc (hsub c hc) he.symm)

/-- **Monotonicity of the half-turn.** -/
theorem halfTurn_mono (H : Hyp f g p) {α1 α2 : ℝ} (hα1 : 0 < α1) (h12 : α1 < α2)
    {z1 z2 : ℝ → ℝ × ℝ} (hz1 : IsSol f g z1) (hz2 : IsSol f g z2) (hz10 : z1 0 = (0, α1))
    (hz20 : z2 0 = (0, α2)) {τ1 tc1 τ2 tc2 : ℝ} (ht1 : HalfTurn f g z1 τ1 tc1)
    (ht2 : HalfTurn f g z2 τ2 tc2) :
    (z1 tc1).1 < (z2 tc2).1 ∧ (z2 τ2).2 < (z1 τ1).2 := by
  obtain ⟨U1, L1, TU1, TL1, G1⟩ := exists_graphs H hz1 hz10 ht1
  obtain ⟨U2, L2, TU2, TL2, G2⟩ := exists_graphs H hz2 hz20 ht2
  obtain ⟨hm, -, hL⟩ := graphs_order H hα1 h12 hz1 hz2 hz10 hz20 ht1 ht2 G1 G2
  have hm1 : 0 < (z1 tc1).1 := ht1.x_pos tc1 ⟨ht1.tc_pos, ht1.tc_lt⟩
  have := hL 0 ⟨le_rfl, hm1.le⟩
  rw [G1.L_def, G2.L_def, G1.TL_zero, G2.TL_zero] at this
  exact ⟨hm, this⟩

end TuriMath.LienardTheorem.Lemma6
