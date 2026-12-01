import Mathlib
import Theorems.LienardTheorem.PB.Lemmas.SectionJordan

/-!
# Lemma 3, part 2: the topology of a closed orbit arc plus a section segment
(TuriMath/poincare-bendixson-theorem#6)

Standard coordinates: the section is `{z | z.2 = 0}`, the flow crosses it upward.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Topology

/-- Open box just above the section, centred over `(s, 0)`. -/
def upBox (s r : ℝ) : Set (ℝ × ℝ) := Ioo (s - r) (s + r) ×ˢ Ioo 0 r
/-- Open box just below the section, centred under `(s, 0)`. -/
def loBox (s r : ℝ) : Set (ℝ × ℝ) := Ioo (s - r) (s + r) ×ˢ Ioo (-r) 0

theorem isPreconnected_upBox (s r : ℝ) : IsPreconnected (upBox s r) :=
  isPreconnected_Ioo.prod isPreconnected_Ioo

theorem isPreconnected_loBox (s r : ℝ) : IsPreconnected (loBox s r) :=
  isPreconnected_Ioo.prod isPreconnected_Ioo

theorem upBox_mono {s s' r r' : ℝ} (h : |s' - s| + r' ≤ r) : upBox s' r' ⊆ upBox s r := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  have := abs_le.1 (le_refl |s' - s|)
  have h1 := neg_abs_le (s' - s)
  have h2 := le_abs_self (s' - s)
  refine ⟨⟨?_, ?_⟩, hy1, ?_⟩ <;> simp only at * <;> linarith

theorem loBox_mono {s s' r r' : ℝ} (h : |s' - s| + r' ≤ r) : loBox s' r' ⊆ loBox s r := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  have h1 := neg_abs_le (s' - s)
  have h2 := le_abs_self (s' - s)
  refine ⟨⟨?_, ?_⟩, ?_, hy2⟩ <;> simp only at * <;> linarith

theorem mem_upBox_self {s r : ℝ} (hr : 0 < r) : (s, r / 2) ∈ upBox s r :=
  ⟨⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩

theorem mem_loBox_self {s r : ℝ} (hr : 0 < r) : (s, -(r / 2)) ∈ loBox s r :=
  ⟨⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩

/-- A compact set not containing `q` is avoided by a whole box around `q`. -/
theorem exists_box_avoid {K : Set (ℝ × ℝ)} (hK : IsClosed K) {q : ℝ × ℝ} (hq : q ∉ K) :
    ∃ r > 0, ∀ z ∈ K, ¬ (|z.1 - q.1| < r ∧ |z.2 - q.2| < r) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hq
  refine ⟨r, hr, fun z hz ⟨h1, h2⟩ => hb ?_ hz⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2⟩

/-- **Two-sidedness.** If the curve `C` near `(s,0)` is just the section, the two open boxes
above and below lie in different Jordan regions. -/
theorem two_sided {U V C : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hUV : U ∪ V = Cᶜ) (hnb : ∀ q ∈ C, ∀ N ∈ 𝓝 q, (N ∩ U).Nonempty ∧ (N ∩ V).Nonempty)
    {s ρ : ℝ} (hρ : 0 < ρ) (hq : (s, 0) ∈ C)
    (hseg : ∀ z : ℝ × ℝ, z.2 = 0 → z.1 ∈ Ioo (s - ρ) (s + ρ) → z ∈ C)
    (hup : upBox s ρ ⊆ Cᶜ) (hlo : loBox s ρ ⊆ Cᶜ) :
    (upBox s ρ ⊆ U ∧ loBox s ρ ⊆ V) ∨ (upBox s ρ ⊆ V ∧ loBox s ρ ⊆ U) := by
  set N : Set (ℝ × ℝ) := Ioo (s - ρ) (s + ρ) ×ˢ Ioo (-ρ) ρ with hN
  have hNn : N ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
    refine (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ?_
    exact ⟨⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩
  have hsplit : ∀ W : Set (ℝ × ℝ), W ⊆ Cᶜ → N ∩ W ⊆ upBox s ρ ∪ loBox s ρ := by
    intro W hW z ⟨hzN, hzW⟩
    have hzC : z ∉ C := hW hzW
    rcases lt_trichotomy z.2 0 with h | h | h
    · right; exact ⟨hzN.1, hzN.2.1, h⟩
    · exact absurd (hseg z h hzN.1) hzC
    · left; exact ⟨hzN.1, h, hzN.2.2⟩
  have hsub : ∀ B : Set (ℝ × ℝ), B ⊆ Cᶜ → IsPreconnected B → B ⊆ U ∨ B ⊆ V := fun B hB hc =>
    hc.subset_or_subset hU hV hd (by rw [hUV]; exact hB)
  obtain ⟨⟨z, hzN, hzU⟩, ⟨w, hwN, hwV⟩⟩ := hnb _ hq N hNn
  have hUC : U ⊆ Cᶜ := hUV ▸ subset_union_left
  have hVC : V ⊆ Cᶜ := hUV ▸ subset_union_right
  rcases hsub _ hup (isPreconnected_upBox s ρ) with a | a <;>
    rcases hsub _ hlo (isPreconnected_loBox s ρ) with b | b
  · exfalso
    have := hsplit V hVC ⟨hwN, hwV⟩
    rcases this with h | h
    · exact (disjoint_left.1 hd (a h)) hwV
    · exact (disjoint_left.1 hd (b h)) hwV
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩
  · exfalso
    have := hsplit U hUC ⟨hzN, hzU⟩
    rcases this with h | h
    · exact (disjoint_left.1 hd hzU) (a h)
    · exact (disjoint_left.1 hd hzU) (b h)

theorem isClosed_segSet (s₁ s₂ : ℝ) : IsClosed (segSet s₁ s₂) := by
  have : segSet s₁ s₂ = {z : ℝ × ℝ | z.2 = 0} ∩ ({z : ℝ × ℝ | s₁ ≤ z.1} ∩ {z : ℝ × ℝ | z.1 ≤ s₂}) := by
    ext z; simp [segSet]
  rw [this]
  exact (isClosed_eq continuous_snd continuous_const).inter
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const))

theorem mem_upBox_of_close {z q : ℝ × ℝ} {ρ : ℝ} (hq : q.2 = 0) (hd : dist z q < ρ)
    (hpos : 0 < z.2) : z ∈ upBox q.1 ρ := by
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hd.1 : |z.1 - q.1| < ρ)
  have h2 := abs_lt.1 (by simpa [Real.dist_eq, hq] using hd.2 : |z.2| < ρ)
  exact ⟨⟨by linarith, by linarith⟩, hpos, h2.2⟩

theorem mem_loBox_of_close {z q : ℝ × ℝ} {ρ : ℝ} (hq : q.2 = 0) (hd : dist z q < ρ)
    (hneg : z.2 < 0) : z ∈ loBox q.1 ρ := by
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 := abs_lt.1 (by simpa [Real.dist_eq] using hd.1 : |z.1 - q.1| < ρ)
  have h2 := abs_lt.1 (by simpa [Real.dist_eq, hq] using hd.2 : |z.2| < ρ)
  exact ⟨⟨by linarith, by linarith⟩, h2.1, hneg⟩

/-- Orientation of the Jordan regions along the segment: one region lies above the whole open
segment, the other below. -/
theorem exists_orientation {s₁ s₂ : ℝ} {U V C : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hUV : U ∪ V = Cᶜ)
    (two : ∀ s ∈ Ioo s₁ s₂, ∃ ρ > 0,
      (upBox s ρ ⊆ U ∧ loBox s ρ ⊆ V) ∨ (upBox s ρ ⊆ V ∧ loBox s ρ ⊆ U)) :
    ∃ Ωp Ωm : Set (ℝ × ℝ), IsOpen Ωp ∧ IsOpen Ωm ∧ Disjoint Ωp Ωm ∧ Ωp ∪ Ωm = Cᶜ ∧
      (∀ s ∈ Ioo s₁ s₂, ∃ ρ > 0, upBox s ρ ⊆ Ωp) ∧ (∀ s ∈ Ioo s₁ s₂, ∃ ρ > 0, loBox s ρ ⊆ Ωm) := by
  -- the sets of `s` whose upper box lies in `U`, resp. `V`
  have gopen : ∀ W : Set (ℝ × ℝ), IsOpen {s : ℝ | ∃ ρ > 0, upBox s ρ ⊆ W} := by
    intro W
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨ρ, hρ, hW⟩
    refine Metric.mem_nhds_iff.2 ⟨ρ / 2, by positivity, fun s' hs' => ⟨ρ / 2, by positivity, ?_⟩⟩
    refine (upBox_mono (s := s) (s' := s') (r := ρ) (r' := ρ / 2) ?_).trans hW
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have := abs_sub_comm s' s; linarith
  have gdisj : Disjoint {s : ℝ | ∃ ρ > 0, upBox s ρ ⊆ U} {s : ℝ | ∃ ρ > 0, upBox s ρ ⊆ V} := by
    rw [disjoint_left]
    rintro s ⟨ρ, hρ, h⟩ ⟨ρ', hρ', h'⟩
    set m := min ρ ρ'
    have hm : 0 < m := lt_min hρ hρ'
    have z1 : (s, m / 2) ∈ upBox s ρ := upBox_mono (s := s) (s' := s) (r := ρ) (r' := m)
      (by simp; exact min_le_left _ _) (mem_upBox_self hm)
    have z2 : (s, m / 2) ∈ upBox s ρ' := upBox_mono (s := s) (s' := s) (r := ρ') (r' := m)
      (by simp; exact min_le_right _ _) (mem_upBox_self hm)
    exact disjoint_left.1 hd (h z1) (h' z2)
  have hcover : Ioo s₁ s₂ ⊆ {s : ℝ | ∃ ρ > 0, upBox s ρ ⊆ U} ∪ {s : ℝ | ∃ ρ > 0, upBox s ρ ⊆ V} := by
    intro s hs
    obtain ⟨ρ, hρ, h | h⟩ := two s hs
    · exact Or.inl ⟨ρ, hρ, h.1⟩
    · exact Or.inr ⟨ρ, hρ, h.1⟩
  rcases isPreconnected_Ioo.subset_or_subset (gopen U) (gopen V) gdisj hcover with h | h
  · refine ⟨U, V, hU, hV, hd, hUV, fun s hs => h hs, fun s hs => ?_⟩
    obtain ⟨ρ, hρ, h' | h'⟩ := two s hs
    · exact ⟨ρ, hρ, h'.2⟩
    · exact absurd ⟨ρ, hρ, h'.1⟩ (disjoint_left.1 gdisj (h hs))
  · refine ⟨V, U, hV, hU, hd.symm, by rw [union_comm]; exact hUV, fun s hs => h hs, fun s hs => ?_⟩
    obtain ⟨ρ, hρ, h' | h'⟩ := two s hs
    · exact absurd ⟨ρ, hρ, h'.1⟩ (disjoint_right.1 gdisj (h hs))
    · exact ⟨ρ, hρ, h'.2⟩

/-- **Topological core of monotonicity** (standard coordinates, `s₁ < s₂`).

`A` is an arc from `(s₁,0)` at time `t₁` to `(s₂,0)` at time `t₂`, injective, meeting the section
segment `[a,b]×{0}` only at its endpoints, crossing upward at `t₁` and arriving from below at `t₂`.
`y` continues from `(s₂,0)` (upward), stays off the arc and off the segment until it arrives from
below at `(s₃,0)` with `a ≤ s₃`.  Then `s₂ ≤ s₃`. -/
theorem section_core {A y : ℝ → ℝ × ℝ} {t₁ t₂ t₃ s₁ s₂ s₃ a b : ℝ}
    (hlt : t₁ < t₂) (hlt2 : t₂ < t₃) (hs : s₁ < s₂)
    (hA : ContinuousOn A (Icc t₁ t₂)) (hinj : InjOn A (Icc t₁ t₂))
    (h1 : A t₁ = (s₁, 0)) (h2 : A t₂ = (s₂, 0)) (hab : a ≤ s₁) (hab' : s₂ ≤ b)
    (hAL : ∀ t ∈ Ioo t₁ t₂, A t ∉ segSet a b)
    (hy : ContinuousOn y (Icc t₂ t₃)) (hy2 : y t₂ = (s₂, 0)) (hy3 : y t₃ = (s₃, 0))
    (hs3 : a ≤ s₃)
    (hyA : ∀ t ∈ Ioo t₂ t₃, y t ∉ A '' Icc t₁ t₂) (hyL : ∀ t ∈ Ioo t₂ t₃, y t ∉ segSet a b)
    (hup1 : ∃ δ > 0, ∀ t ∈ Ioc t₁ (t₁ + δ), 0 < (A t).2)
    (hdn2 : ∃ δ > 0, ∀ t ∈ Ico (t₂ - δ) t₂, (A t).2 < 0)
    (hup2 : ∃ δ > 0, ∀ t ∈ Ioo t₂ (t₂ + δ), 0 < (y t).2)
    (hdn3 : ∃ δ > 0, ∀ t ∈ Ioo (t₃ - δ) t₃, (y t).2 < 0) : s₂ ≤ s₃ := by
  by_contra hcon
  have hs32 : s₃ < s₂ := not_le.1 hcon
  have hmiss : ∀ t ∈ Ioo t₁ t₂, A t ∉ segSet s₁ s₂ := fun t ht h =>
    hAL t ht ⟨h.1, hab.trans h.2.1, h.2.2.trans hab'⟩
  obtain ⟨U, V, hU, hV, hd, hUV, hnb⟩ := jordan_arc_seg hlt hs hA hinj h1 h2 hmiss
  set C := A '' Icc t₁ t₂ ∪ segSet s₁ s₂ with hC
  have hAcl : IsClosed (A '' Icc t₁ t₂) := (isCompact_Icc.image_of_continuousOn hA).isClosed
  have hCcl : IsClosed C := hAcl.union (isClosed_segSet _ _)
  -- an arc point strictly inside `[s₁, s₂]` position is never on the section except at endpoints
  have hAsec : ∀ t ∈ Icc t₁ t₂, (A t).2 = 0 → s₁ ≤ (A t).1 → (A t).1 ≤ s₂ → t = t₁ ∨ t = t₂ := by
    intro t ht h0 hl hr
    by_contra hne
    push Not at hne
    exact hmiss t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ ⟨h0, hl, hr⟩
  -- Step 1: two-sidedness at each point of the open segment
  have two : ∀ s ∈ Ioo s₁ s₂, ∃ ρ > 0,
      (upBox s ρ ⊆ U ∧ loBox s ρ ⊆ V) ∨ (upBox s ρ ⊆ V ∧ loBox s ρ ⊆ U) := by
    intro s hs'
    have hnot : ((s, 0) : ℝ × ℝ) ∉ A '' Icc t₁ t₂ := by
      rintro ⟨t, ht, he⟩
      rcases hAsec t ht (by rw [he]) (by rw [he]; exact hs'.1.le) (by rw [he]; exact hs'.2.le) with rfl | rfl
      · rw [h1] at he; have := (Prod.ext_iff.1 he).1; simp only at this; linarith [hs'.1]
      · rw [h2] at he; have := (Prod.ext_iff.1 he).1; simp only at this; linarith [hs'.2]
    obtain ⟨r, hr, hav⟩ := exists_box_avoid hAcl hnot
    set ρ := min r (min (s - s₁) (s₂ - s)) with hρ
    have hρ0 : 0 < ρ := lt_min hr (lt_min (by linarith [hs'.1]) (by linarith [hs'.2]))
    have hρr : ρ ≤ r := min_le_left _ _
    have hρ1 : ρ ≤ s - s₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ s₂ - s := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, hρ0, two_sided hU hV hd hUV hnb hρ0 (Or.inr ⟨rfl, hs'.1.le, hs'.2.le⟩) ?_ ?_ ?_⟩
    · intro z hz0 hz1
      right
      exact ⟨hz0, by linarith [hz1.1], by linarith [hz1.2]⟩
    · rintro z hz (hzA | hzS)
      · obtain ⟨t, ht, rfl⟩ := hzA
        exact hav _ ⟨t, ht, rfl⟩ ⟨by have := hz.1; rw [abs_lt]; constructor <;> simp only at * <;> linarith [this.1, this.2],
          by have := hz.2; rw [abs_lt]; simp only [sub_zero]; constructor <;> linarith [this.1, this.2]⟩
      · have := hzS.1; have := hz.2.1; simp only at *; linarith
    · rintro z hz (hzA | hzS)
      · obtain ⟨t, ht, rfl⟩ := hzA
        exact hav _ ⟨t, ht, rfl⟩ ⟨by have := hz.1; rw [abs_lt]; constructor <;> simp only at * <;> linarith [this.1, this.2],
          by have := hz.2; rw [abs_lt]; simp only [sub_zero]; constructor <;> linarith [this.1, this.2]⟩
      · have := hzS.1; have := hz.2.2; simp only at *; linarith
  obtain ⟨Ωp, Ωm, hΩp, hΩm, hdΩ, hΩU, hupΩ, hloΩ⟩ := exists_orientation hU hV hd hUV two
  have hΩsub : ∀ B : Set (ℝ × ℝ), B ⊆ Cᶜ → IsPreconnected B → B ⊆ Ωp ∨ B ⊆ Ωm := fun B hB hc =>
    hc.subset_or_subset hΩp hΩm hdΩ (by rw [hΩU]; exact hB)
  have hΩp_sub : Ωp ⊆ Cᶜ := hΩU ▸ subset_union_left
  have hΩm_sub : Ωm ⊆ Cᶜ := hΩU ▸ subset_union_right
  -- Step 3: the upper box at `(s₂, 0)` lies in `Ωp`
  obtain ⟨ρ₂, hρ₂, hup2Ω⟩ : ∃ ρ > 0, upBox s₂ ρ ⊆ Ωp := by
    obtain ⟨δ, hδ, hneg⟩ := hdn2
    set δ₀ := min δ (t₂ - t₁) with hδ₀
    have hδ₀pos : 0 < δ₀ := lt_min hδ (by linarith)
    set t' := t₂ - δ₀ / 2 with ht'
    have ht'1 : t₁ < t' := by have := min_le_right δ (t₂ - t₁); linarith
    have ht'2 : t' < t₂ := by linarith
    have hKcl : IsClosed (A '' Icc t₁ t') :=
      (isCompact_Icc.image_of_continuousOn (hA.mono (Icc_subset_Icc_right ht'2.le))).isClosed
    have hnot : ((s₂, 0) : ℝ × ℝ) ∉ A '' Icc t₁ t' := by
      rintro ⟨t, ht, he⟩
      have := hinj ⟨ht.1, ht.2.trans ht'2.le⟩ ⟨hlt.le, le_rfl⟩ (he.trans h2.symm)
      linarith [ht.2]
    obtain ⟨r, hr, hav⟩ := exists_box_avoid hKcl hnot
    have hbox : upBox s₂ r ⊆ Cᶜ := by
      rintro z hz (⟨t, ht, rfl⟩ | hzS)
      · by_cases htt : t ≤ t'
        · exact hav _ ⟨t, ⟨ht.1, htt⟩, rfl⟩
            ⟨by have := hz.1; rw [abs_lt]; simp only at *; constructor <;> linarith [this.1, this.2],
             by have := hz.2; rw [abs_lt]; simp only [sub_zero] at *; constructor <;> linarith [this.1, this.2]⟩
        · have hpos := hz.2.1
          rcases eq_or_lt_of_le ht.2 with rfl | hlt'
          · rw [h2] at hpos; simp at hpos
          · have := hneg t ⟨by have := min_le_left δ (t₂ - t₁); linarith [not_le.1 htt], hlt'⟩
            linarith
      · have := hzS.1; have := hz.2.1; simp only at *; linarith
    refine ⟨r, hr, ?_⟩
    set s := max ((s₁ + s₂) / 2) (s₂ - r / 2) with hsdef
    have hs1 : s₁ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs2 : s < s₂ := max_lt (by linarith) (by linarith)
    have hs3' : s₂ - r / 2 ≤ s := le_max_right _ _
    obtain ⟨ρ', hρ', hup'⟩ := hupΩ s ⟨hs1, hs2⟩
    refine (isPreconnected_upBox s₂ r).subset_left_of_subset_union hΩp hΩm hdΩ
      (by rw [hΩU]; exact hbox) ⟨(s, min r ρ' / 2), ?_, ?_⟩ |>.trans le_rfl
    · exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; positivity,
        by simp only; have := min_le_left r ρ'; linarith⟩
    · refine hup' ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; positivity,
        by simp only; have := min_le_right r ρ'; linarith⟩
  -- Step 4: the lower box at `(s₁, 0)` lies in `Ωm`
  obtain ⟨ρ₁, hρ₁, hlo1Ω⟩ : ∃ ρ > 0, loBox s₁ ρ ⊆ Ωm := by
    obtain ⟨δ, hδ, hpos⟩ := hup1
    set δ₀ := min δ (t₂ - t₁) with hδ₀
    have hδ₀pos : 0 < δ₀ := lt_min hδ (by linarith)
    set t' := t₁ + δ₀ / 2 with ht'
    have ht'1 : t₁ < t' := by linarith
    have ht'2 : t' < t₂ := by have := min_le_right δ (t₂ - t₁); linarith
    have hKcl : IsClosed (A '' Icc t' t₂) :=
      (isCompact_Icc.image_of_continuousOn (hA.mono (Icc_subset_Icc_left ht'1.le))).isClosed
    have hnot : ((s₁, 0) : ℝ × ℝ) ∉ A '' Icc t' t₂ := by
      rintro ⟨t, ht, he⟩
      have := hinj ⟨ht'1.le.trans ht.1, ht.2⟩ ⟨le_rfl, hlt.le⟩ (he.trans h1.symm)
      linarith [ht.1]
    obtain ⟨r, hr, hav⟩ := exists_box_avoid hKcl hnot
    have hbox : loBox s₁ r ⊆ Cᶜ := by
      rintro z hz (⟨t, ht, rfl⟩ | hzS)
      · by_cases htt : t' ≤ t
        · exact hav _ ⟨t, ⟨htt, ht.2⟩, rfl⟩
            ⟨by have := hz.1; rw [abs_lt]; simp only at *; constructor <;> linarith [this.1, this.2],
             by have := hz.2; rw [abs_lt]; simp only [sub_zero] at *; constructor <;> linarith [this.1, this.2]⟩
        · have hneg := hz.2.2
          rcases eq_or_lt_of_le ht.1 with rfl | hlt'
          · rw [h1] at hneg; simp at hneg
          · have := hpos t ⟨hlt', by have := min_le_left δ (t₂ - t₁); linarith [not_le.1 htt]⟩
            linarith
      · have := hzS.1; have := hz.2.2; simp only at *; linarith
    refine ⟨r, hr, ?_⟩
    set s := min ((s₁ + s₂) / 2) (s₁ + r / 2) with hsdef
    have hs1 : s₁ < s := lt_min (by linarith) (by linarith)
    have hs2 : s < s₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs3' : s ≤ s₁ + r / 2 := min_le_right _ _
    obtain ⟨ρ', hρ', hlo'⟩ := hloΩ s ⟨hs1, hs2⟩
    refine (isPreconnected_loBox s₁ r).subset_left_of_subset_union hΩm hΩp hdΩ.symm
      (by rw [union_comm, hΩU]; exact hbox) ⟨(s, -(min r ρ' / 2)), ?_, ?_⟩
    · exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; have := min_le_left r ρ'; have : 0 < min r ρ' := lt_min hr hρ'; linarith,
        by simp only; have : 0 < min r ρ' := lt_min hr hρ'; linarith⟩
    · refine hlo' ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        by simp only; have := min_le_right r ρ'; have : 0 < min r ρ' := lt_min hr hρ'; linarith,
        by simp only; have : 0 < min r ρ' := lt_min hr hρ'; linarith⟩
  -- continuity of `y` at the ends, in ε-δ form
  have hyc2 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc t₂ t₃, |t - t₂| < δ → dist (y t) (y t₂) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hy t₂ ⟨le_rfl, hlt2.le⟩) ε hε
    exact ⟨δ, hδ, fun t ht ht' => h ht (by rwa [Real.dist_eq])⟩
  have hyc3 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc t₂ t₃, |t - t₃| < δ → dist (y t) (y t₃) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hy t₃ ⟨hlt2.le, le_rfl⟩) ε hε
    exact ⟨δ, hδ, fun t ht ht' => h ht (by rwa [Real.dist_eq])⟩
  -- Step 5: the orbit after `t₂` lies in `Ωp`
  have hyΩp : ∀ t ∈ Ioo t₂ t₃, y t ∈ Ωp := by
    obtain ⟨δ', hδ', hpos⟩ := hup2
    obtain ⟨δ'', hδ'', hcl⟩ := hyc2 ρ₂ hρ₂
    set m := min (min δ' δ'') (t₃ - t₂) with hm
    have hm0 : 0 < m := lt_min (lt_min hδ' hδ'') (by linarith)
    have hm1 : m ≤ δ' := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ δ'' := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ t₃ - t₂ := min_le_right _ _
    have hBpre : IsPreconnected (y '' Ioo t₂ t₃) :=
      isPreconnected_Ioo.image y (hy.mono Ioo_subset_Icc_self)
    have hBC : y '' Ioo t₂ t₃ ⊆ Cᶜ := by
      rintro _ ⟨t, ht, rfl⟩ (hA' | hS')
      · exact hyA t ht hA'
      · exact hyL t ht ⟨hS'.1, hab.trans hS'.2.1, hS'.2.2.trans hab'⟩
    have ht : t₂ + m / 2 ∈ Ioo t₂ t₃ := ⟨by linarith, by linarith⟩
    have hmem : y (t₂ + m / 2) ∈ upBox s₂ ρ₂ := by
      have hd := hcl (t₂ + m / 2) ⟨by linarith, by linarith⟩ (by rw [abs_lt]; constructor <;> linarith)
      rw [hy2] at hd
      have := mem_upBox_of_close (z := y (t₂ + m / 2)) (q := (s₂, 0)) rfl hd
        (hpos _ ⟨by linarith, by linarith⟩)
      exact this
    have hne : (y '' Ioo t₂ t₃ ∩ Ωp).Nonempty :=
      ⟨y (t₂ + m / 2), ⟨t₂ + m / 2, ht, rfl⟩, hup2Ω hmem⟩
    have hsub := hBpre.subset_left_of_subset_union hΩp hΩm hdΩ (by rw [hΩU]; exact hBC) hne
    exact fun t ht => hsub ⟨t, ht, rfl⟩
  -- Step 6: arriving from below at `(s₃, 0)`, `s₃ < s₂`, is impossible
  obtain ⟨δ₃, hδ₃, hneg3⟩ := hdn3
  have tail : ∀ ρ > 0, ∃ t ∈ Ioo t₂ t₃, dist (y t) (y t₃) < ρ ∧ (y t).2 < 0 := by
    intro ρ hρ
    obtain ⟨δ, hδ, h⟩ := hyc3 ρ hρ
    set m := min (min δ δ₃) (t₃ - t₂) with hm
    have hm0 : 0 < m := lt_min (lt_min hδ hδ₃) (by linarith)
    have hm1 : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : m ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : m ≤ t₃ - t₂ := min_le_right _ _
    refine ⟨t₃ - m / 2, ⟨by linarith, by linarith⟩, h _ ⟨by linarith, by linarith⟩ ?_,
      hneg3 _ ⟨by linarith, by linarith⟩⟩
    rw [abs_lt]; constructor <;> linarith
  have hq3 : (y t₃).2 = 0 := by rw [hy3]
  rcases le_or_gt s₁ s₃ with h13 | h13
  · obtain ⟨ρ, hρ, hlo⟩ : ∃ ρ > 0, loBox s₃ ρ ⊆ Ωm := by
      rcases eq_or_lt_of_le h13 with rfl | hlt3
      · exact ⟨ρ₁, hρ₁, hlo1Ω⟩
      · exact hloΩ s₃ ⟨hlt3, hs32⟩
    obtain ⟨t, ht, hd', hn⟩ := tail ρ hρ
    have := mem_loBox_of_close hq3 hd' hn
    rw [hy3] at this
    exact disjoint_left.1 hdΩ (hyΩp t ht) (hlo this)
  · have hSg : (fun s : ℝ => ((s, 0) : ℝ × ℝ)) '' Ico s₃ s₁ ⊆ Cᶜ := by
      rintro _ ⟨s, hs', rfl⟩ (⟨t, ht, he⟩ | hS')
      · rcases eq_or_lt_of_le ht.1 with rfl | h1'
        · rw [h1] at he
          have := (Prod.ext_iff.1 he).1; simp only at this; linarith [hs'.2]
        rcases eq_or_lt_of_le ht.2 with rfl | h2'
        · rw [h2] at he
          have := (Prod.ext_iff.1 he).1; simp only at this; linarith [hs'.2]
        have hh : (A t).2 = 0 := by rw [he]
        have hh1 : (A t).1 = s := by rw [he]
        exact hAL t ⟨h1', h2'⟩ ⟨hh, by rw [hh1]; linarith [hs'.1], by rw [hh1]; linarith [hs'.2]⟩
      · have := hS'.2.1; simp only at this; linarith [hs'.2]
    have hSgpre : IsPreconnected ((fun s : ℝ => ((s, 0) : ℝ × ℝ)) '' Ico s₃ s₁) :=
      isPreconnected_Ico.image _ (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ)).continuousOn
    set s := max s₃ (s₁ - ρ₁ / 2) with hsdef
    have hs31 : s₃ ≤ s := le_max_left _ _
    have hs1 : s₁ - ρ₁ / 2 ≤ s := le_max_right _ _
    have hs2 : s < s₁ := max_lt h13 (by linarith)
    have hsIco : s ∈ Ico s₃ s₁ := ⟨hs31, hs2⟩
    have hsC := hSg ⟨s, hsIco, rfl⟩
    obtain ⟨ρ₂', hρ₂', hball⟩ := Metric.isOpen_iff.1 hCcl.isOpen_compl _ hsC
    set m := min ρ₁ ρ₂' with hm
    have hm0 : 0 < m := lt_min hρ₁ hρ₂'
    have hm1 : m ≤ ρ₁ := min_le_left _ _
    have hm2 : m ≤ ρ₂' := min_le_right _ _
    have hw1 : ((s, -(m / 2)) : ℝ × ℝ) ∈ loBox s₁ ρ₁ :=
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
    have hw2 : ((s, -(m / 2)) : ℝ × ℝ) ∈ Metric.ball ((s, 0) : ℝ × ℝ) ρ₂' := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [Real.dist_eq, hρ₂'], ?_⟩
      simp only [Real.dist_eq]
      rw [show -(m / 2) - 0 = -(m / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hballΩ : Metric.ball ((s, 0) : ℝ × ℝ) ρ₂' ⊆ Ωm :=
      ((convex_ball _ _).isPreconnected).subset_left_of_subset_union hΩm hΩp hdΩ.symm
        (by rw [union_comm, hΩU]; exact hball) ⟨((s, -(m / 2)) : ℝ × ℝ), hw2, hlo1Ω hw1⟩
    have hsΩ : ((s, 0) : ℝ × ℝ) ∈ Ωm := hballΩ (Metric.mem_ball_self hρ₂')
    have hne2 : ((fun s : ℝ => ((s, 0) : ℝ × ℝ)) '' Ico s₃ s₁ ∩ Ωm).Nonempty :=
      ⟨((s, 0) : ℝ × ℝ), ⟨s, hsIco, rfl⟩, hsΩ⟩
    have hSgΩ := hSgpre.subset_left_of_subset_union hΩm hΩp hdΩ.symm
      (by rw [union_comm, hΩU]; exact hSg) hne2
    have h3Ω : y t₃ ∈ Ωm := by
      rw [hy3]; exact hSgΩ ⟨s₃, ⟨le_rfl, h13⟩, rfl⟩
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 hΩm _ h3Ω
    obtain ⟨t, ht, hd', -⟩ := tail ε hε
    exact disjoint_left.1 hdΩ (hyΩp t ht) (hεb (Metric.mem_ball.2 hd'))

/-- **Monotonicity, topological form** (standard coordinates, both orientations).  With `a ≤ sᵢ ≤ b`
for `i = 1,2,3` and `s₁ ≠ s₂`, the third crossing continues in the direction of the first step. -/
theorem section_monotone_std {A y : ℝ → ℝ × ℝ} {t₁ t₂ t₃ s₁ s₂ s₃ a b : ℝ}
    (hlt : t₁ < t₂) (hlt2 : t₂ < t₃) (hs : s₁ ≠ s₂)
    (hA : ContinuousOn A (Icc t₁ t₂)) (hinj : InjOn A (Icc t₁ t₂))
    (h1 : A t₁ = (s₁, 0)) (h2 : A t₂ = (s₂, 0))
    (ha1 : a ≤ s₁) (hb1 : s₁ ≤ b) (ha2 : a ≤ s₂) (hb2 : s₂ ≤ b) (ha3 : a ≤ s₃) (hb3 : s₃ ≤ b)
    (hAL : ∀ t ∈ Ioo t₁ t₂, A t ∉ segSet a b)
    (hy : ContinuousOn y (Icc t₂ t₃)) (hy2 : y t₂ = (s₂, 0)) (hy3 : y t₃ = (s₃, 0))
    (hyA : ∀ t ∈ Ioo t₂ t₃, y t ∉ A '' Icc t₁ t₂) (hyL : ∀ t ∈ Ioo t₂ t₃, y t ∉ segSet a b)
    (hup1 : ∃ δ > 0, ∀ t ∈ Ioc t₁ (t₁ + δ), 0 < (A t).2)
    (hdn2 : ∃ δ > 0, ∀ t ∈ Ico (t₂ - δ) t₂, (A t).2 < 0)
    (hup2 : ∃ δ > 0, ∀ t ∈ Ioo t₂ (t₂ + δ), 0 < (y t).2)
    (hdn3 : ∃ δ > 0, ∀ t ∈ Ioo (t₃ - δ) t₃, (y t).2 < 0) :
    (s₁ < s₂ ∧ s₂ ≤ s₃) ∨ (s₂ < s₁ ∧ s₃ ≤ s₂) := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact Or.inl ⟨h, section_core hlt hlt2 h hA hinj h1 h2 ha1 hb2 hAL hy hy2 hy3 ha3 hyA hyL
      hup1 hdn2 hup2 hdn3⟩
  · refine Or.inr ⟨h, ?_⟩
    -- mirror `(x, u) ↦ (-x, u)`
    set m : ℝ × ℝ → ℝ × ℝ := fun z => (-z.1, z.2) with hm
    have hmc : Continuous m := by fun_prop
    have hmi : Function.Injective m := fun z w hzw => by
      have := Prod.ext_iff.1 hzw
      exact Prod.ext (by simpa [hm] using this.1) this.2
    have hmseg : ∀ z : ℝ × ℝ, m z ∈ segSet (-b) (-a) → z ∈ segSet a b := by
      rintro z ⟨h0, hl, hr⟩
      simp only [hm] at h0 hl hr
      exact ⟨h0, by linarith, by linarith⟩
    have key := section_core (A := m ∘ A) (y := m ∘ y) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)
      (s₁ := -s₁) (s₂ := -s₂) (s₃ := -s₃) (a := -b) (b := -a) hlt hlt2 (by linarith)
      (hmc.comp_continuousOn hA) (hmi.injOn.comp hinj (mapsTo_univ _ _))
      (by simp [hm, h1]) (by simp [hm, h2]) (by linarith) (by linarith)
      (fun t ht hmem => hAL t ht (hmseg _ hmem))
      (hmc.comp_continuousOn hy) (by simp [hm, hy2]) (by simp [hm, hy3]) (by linarith)
      (fun t ht ⟨t', ht', he⟩ => hyA t ht ⟨t', ht', hmi he⟩)
      (fun t ht hmem => hyL t ht (hmseg _ hmem))
      hup1 hdn2 hup2 hdn3
    linarith

end TuriMath.PoincareBendixson.Lemmas
