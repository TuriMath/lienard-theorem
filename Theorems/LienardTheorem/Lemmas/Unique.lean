import Mathlib
import Theorems.LienardTheorem.Lemmas.Energy

/-!
# Lemma 6 (part 4): at most one periodic orbit

* `IsBeta c d`: the half-turn from `(0, c)` ends at `(0, -d)`. It is a function of `c`
  (`isBeta_unique`), defined for all `c > 0` (`exists_isBeta`), and strictly increasing
  (`isBeta_lt`).
* For a periodic orbit `Γ`, the largest point `(0, M)` of `Γ` on the positive `y`-axis is
  symmetric: `IsBeta M M` (`exists_symmetric`). The argument uses the reflected orbit `-Γ` and
  monotonicity only.
* A symmetric half-turn has zero energy change, so by `energy_small` and `energy_lt` there is at
  most one symmetric `M` (`symmetric_unique`), hence at most one periodic orbit
  (`periodic_unique`).
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma6

open TuriMath.LienardTheorem.A

variable {f g : ℝ → ℝ} {p : ℝ}

/-- The half-turn from `(0, c)` ends at `(0, -d)`. -/
def IsBeta (f g : ℝ → ℝ) (c d : ℝ) : Prop :=
  ∃ z τ tc, IsSol f g z ∧ z 0 = (0, c) ∧ HalfTurn f g z τ tc ∧ (z τ).2 = -d

lemma exists_isBeta (H : Hyp f g p) {c : ℝ} (hc : 0 < c) : ∃ d, 0 < d ∧ IsBeta f g c d := by
  obtain ⟨z, hz, hz0⟩ := exists_sol H (0, c)
  obtain ⟨τ, tc, ht⟩ := exists_halfTurn H hc hz hz0
  exact ⟨-(z τ).2, by linarith [ht.y_end], z, τ, tc, hz, hz0, ht, by ring⟩

/-- The end time of a half-turn is the first zero of `x`. -/
lemma halfTurn_time_unique {z : ℝ → ℝ × ℝ} {τ tc τ' : ℝ} (ht : HalfTurn f g z τ tc)
    (hτ' : 0 < τ') (hx' : (z τ').1 = 0) (hpos' : ∀ t ∈ Ioo 0 τ', 0 < (z t).1) : τ' = τ := by
  rcases lt_trichotomy τ' τ with h | h | h
  · exact absurd hx' (ht.x_pos τ' ⟨hτ', h⟩).ne'
  · exact h
  · exact absurd ht.x_end (hpos' τ ⟨ht.tc_pos.trans ht.tc_lt, h⟩).ne'

lemma isBeta_unique (H : Hyp f g p) {c d d' : ℝ} (h1 : IsBeta f g c d) (h2 : IsBeta f g c d') :
    d = d' := by
  obtain ⟨z, τ, tc, hz, hz0, ht, hd⟩ := h1
  obtain ⟨z', τ', tc', hz', hz0', ht', hd'⟩ := h2
  have heq : ∀ t, 0 ≤ t → z' t = z t := by
    have := shift_of_meet H hz hz' le_rfl le_rfl (hz0.trans hz0'.symm)
    intro t ht0; simpa using this t ht0
  have hτ : τ' = τ := halfTurn_time_unique ht (ht'.tc_pos.trans ht'.tc_lt)
    (by rw [← heq τ' (ht'.tc_pos.trans ht'.tc_lt).le]; exact ht'.x_end)
    (fun t htt => by rw [← heq t htt.1.le]; exact ht'.x_pos t htt)
  have : (z' τ').2 = (z τ).2 := by rw [heq τ' (ht'.tc_pos.trans ht'.tc_lt).le, hτ]
  linarith

lemma isBeta_lt (H : Hyp f g p) {c1 c2 d1 d2 : ℝ} (hc1 : 0 < c1) (h12 : c1 < c2)
    (h1 : IsBeta f g c1 d1) (h2 : IsBeta f g c2 d2) : d1 < d2 := by
  obtain ⟨z1, τ1, tc1, hz1, hz10, ht1, hd1⟩ := h1
  obtain ⟨z2, τ2, tc2, hz2, hz20, ht2, hd2⟩ := h2
  have := (halfTurn_mono H hc1 h12 hz1 hz2 hz10 hz20 ht1 ht2).2
  linarith

lemma isBeta_le (H : Hyp f g p) {c1 c2 d1 d2 : ℝ} (hc1 : 0 < c1) (h12 : c1 ≤ c2)
    (h1 : IsBeta f g c1 d1) (h2 : IsBeta f g c2 d2) : d1 ≤ d2 := by
  rcases h12.lt_or_eq with h | h
  · exact (isBeta_lt H hc1 h h1 h2).le
  · subst h; exact (isBeta_unique H h1 h2).le

/-- A symmetric half-turn reaches beyond `x = p`, and there is at most one. -/
theorem symmetric_unique (H : Hyp f g p) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h1 : IsBeta f g c1 c1) (h2 : IsBeta f g c2 c2) : c1 = c2 := by
  have big : ∀ {c : ℝ}, 0 < c → ∀ {z τ tc}, IsSol f g z → z 0 = (0, c) → HalfTurn f g z τ tc →
      (z τ).2 = -c → p < (z tc).1 := by
    intro c hc z τ tc hz hz0 ht hd
    by_contra hle; rw [not_lt] at hle
    have := energy_small H hc hz hz0 ht hle
    rw [hd] at this; simp at this
  have key : ∀ {a b : ℝ}, 0 < a → a < b → IsBeta f g a a → IsBeta f g b b → False := by
    intro a b ha hab ha' hb'
    obtain ⟨z1, τ1, tc1, hz1, hz10, ht1, hd1⟩ := ha'
    obtain ⟨z2, τ2, tc2, hz2, hz20, ht2, hd2⟩ := hb'
    have := energy_lt H ha hab hz1 hz2 hz10 hz20 ht1 ht2 (big ha hz1 hz10 ht1 hd1)
    rw [hd1, hd2] at this; simp at this
  rcases lt_trichotomy c1 c2 with h | h | h
  · exact (key hc1 h h1 h2).elim
  · exact h
  · exact (key hc2 h h2 h1).elim

/-! ### Periodic orbits -/

lemma zero_isFullSolution (H : Hyp f g p) : IsFullSolution (h f g) (fun _ => (0 : ℝ × ℝ)) := by
  intro t
  have e : h f g ((fun _ : ℝ => (0 : ℝ × ℝ)) t) = 0 := by
    ext <;> simp [h, Lemma2.bigF_zero, H.hgo.map_zero]
  rw [e]; exact hasDerivAt_const t (0 : ℝ × ℝ)

/-- Uniqueness of full solutions through a common point. -/
lemma full_eq_shift (H : Hyp f g p) {γ1 γ2 : ℝ → ℝ × ℝ} (h1 : IsFullSolution (h f g) γ1)
    (h2 : IsFullSolution (h f g) γ2) {s1 s2 : ℝ} (he : γ1 s1 = γ2 s2) :
    ∀ t, γ2 t = γ1 (t + (s1 - s2)) := by
  intro t
  exact eqOn_Icc H (z := γ2) (w := fun u => γ1 (u + (s1 - s2))) (a := min t s2) (b := max t s2)
    (c := s2) (fun u _ => h2 u) (fun u _ => (h1 _).comp_add_const u _)
    ⟨min_le_right _ _, le_max_right _ _⟩ (by simp [he]) t ⟨min_le_left _ _, le_max_left _ _⟩

lemma full_ne_zero (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ)
    (hnc : ∃ s t, γ s ≠ γ t) (s : ℝ) : γ s ≠ 0 := by
  intro h0
  have := full_eq_shift H hγ (zero_isFullSolution H) (s1 := s) (s2 := 0) h0
  obtain ⟨a, b, hab⟩ := hnc
  apply hab
  have ha := full_eq_shift H (zero_isFullSolution H) hγ (s1 := 0) (s2 := s) h0.symm a
  have hb := full_eq_shift H (zero_isFullSolution H) hγ (s1 := 0) (s2 := s) h0.symm b
  rw [ha, hb]

lemma isSol_of_full {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) (s : ℝ) :
    IsSol f g (fun u => γ (s + u)) := fun t _ => by
  have := (hγ (s + t)).comp_const_add s t
  simpa using this

/-- Right-limit argument. -/
lemma nonneg_of_right {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousAt φ a)
    (hpos : ∀ t ∈ Ioo a b, 0 < φ t) : 0 ≤ φ a := by
  by_contra hneg; rw [not_le] at hneg
  obtain ⟨ε, hε, hH⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hneg))
  set t := a + min ε (b - a) / 2
  have h1 : 0 < min ε (b - a) := lt_min hε (by linarith)
  have := hH (y := t) (by
    rw [Real.dist_eq, abs_of_pos (by simp only [t]; linarith)]
    simp only [t]; linarith [min_le_left ε (b - a)])
  have := hpos t ⟨by simp only [t]; linarith, by simp only [t]; linarith [min_le_right ε (b - a)]⟩
  linarith

/-- A positive hit is followed by the negative hit given by the half-turn. -/
lemma pos_to_neg (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {s c d : ℝ}
    (hs : γ s = (0, c)) (hcd : IsBeta f g c d) : ∃ t, γ t = (0, -d) := by
  obtain ⟨z, τ, tc, hz, hz0, ht, hd⟩ := hcd
  have heq := shift_of_meet H (isSol_of_full hγ s) hz le_rfl le_rfl (by simp [hs, hz0])
  have hτ := heq τ (ht.tc_pos.trans ht.tc_lt).le
  simp only [sub_self, add_zero] at hτ
  refine ⟨s + τ, ?_⟩
  rw [← hτ]; exact Prod.ext ht.x_end hd

/-- A negative hit is preceded by a positive hit whose half-turn ends there. -/
lemma neg_to_pos (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) {s d : ℝ} (hd : 0 < d)
    (hs : γ s = (0, -d)) : ∃ c, 0 < c ∧ (∃ t, γ t = (0, c)) ∧ IsBeta f g c d := by
  set x : ℝ → ℝ := fun t => (γ t).1 with hxdef
  have hxd : ∀ t, HasDerivAt x ((γ t).2 - bigF f (γ t).1) t := fun t => x_hasDerivAt (hγ t)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  obtain ⟨δ, hδ, -, hbefore⟩ := cross_of_deriv_neg (hxd s)
    (by rw [hs]; simp [Lemma2.bigF_zero, hd])
  have hbefore' : ∀ u ∈ Ioo (s - δ) s, 0 < x u := fun u hu => by
    have := hbefore u hu; simp only [hxdef, hs] at this; exact this
  obtain ⟨t0, ht0⟩ := periodic_has_neg H hγ hT hper hnc
  obtain ⟨t1, ht1, ht1e⟩ := hper.exists_mem_Ico hT t0 (s - T)
  have hxt1 : x t1 < 0 := by simp only [hxdef]; rw [← ht1e]; exact ht0
  have ht1s : t1 < s := by linarith [ht1.2]
  set δ' := min δ (s - t1) / 2
  have hδ' : 0 < δ' := by simp only [δ']; exact half_pos (lt_min hδ (by linarith))
  have hδ'1 : δ' < δ := by simp only [δ']; linarith [min_le_left δ (s - t1)]
  have hδ'2 : t1 ≤ s - δ' := by simp only [δ']; linarith [min_le_right δ (s - t1)]
  set A : Set ℝ := Icc t1 (s - δ') ∩ x ⁻¹' Iic 0
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_Iic.preimage hxc)
  have ht1A : t1 ∈ A := ⟨⟨le_rfl, hδ'2⟩, hxt1.le⟩
  have hbdd : BddAbove A := ⟨s - δ', fun t ht => ht.1.2⟩
  set ts := sSup A
  have htsA : ts ∈ A := hAc.csSup_mem ⟨t1, ht1A⟩ hbdd
  have htss : ts < s := by linarith [htsA.1.2]
  have hxpos : ∀ u ∈ Ioo ts s, 0 < x u := by
    intro u hu
    by_cases h : u ≤ s - δ'
    · by_contra hle; rw [not_lt] at hle
      exact absurd (le_csSup hbdd ⟨⟨htsA.1.1.trans hu.1.le, h⟩, hle⟩) (not_le.2 hu.1)
    · exact hbefore' u ⟨by linarith [not_le.1 h], hu.2⟩
  have hxts : x ts = 0 := le_antisymm htsA.2 (nonneg_of_right htss hxc.continuousAt hxpos)
  set c := (γ ts).2
  have hc : 0 < c := by
    rcases lt_trichotomy c 0 with h1 | h1 | h1
    · exfalso
      obtain ⟨δ2, hδ2, hafter, -⟩ := cross_of_deriv_neg (hxd ts)
        (by simp only [hxdef] at hxts; rw [hxts, Lemma2.bigF_zero, sub_zero]; exact h1)
      set u := ts + min δ2 (s - ts) / 2
      have hm : 0 < min δ2 (s - ts) := lt_min hδ2 (by linarith)
      have := hafter u ⟨by simp only [u]; linarith, by simp only [u]; linarith [min_le_left δ2 (s - ts)]⟩
      have := hxpos u ⟨by simp only [u]; linarith, by simp only [u]; linarith [min_le_right δ2 (s - ts)]⟩
      rw [hxts] at *; linarith
    · exact absurd (Prod.ext hxts h1) (full_ne_zero H hγ hnc ts)
    · exact h1
  have hγts : γ ts = (0, c) := Prod.ext hxts rfl
  set z : ℝ → ℝ × ℝ := fun u => γ (ts + u)
  have hz := isSol_of_full hγ ts
  have hz0 : z 0 = (0, c) := by simp [z, hγts]
  obtain ⟨τ, tc, ht⟩ := exists_halfTurn H hc hz hz0
  have hτ : s - ts = τ := halfTurn_time_unique ht (by linarith)
    (by simp only [z, add_sub_cancel]; rw [hs])
    (fun u hu => hxpos (ts + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  refine ⟨c, hc, ⟨ts, hγts⟩, z, τ, tc, hz, hz0, ht, ?_⟩
  rw [← hτ]; simp only [z, add_sub_cancel, hs]

lemma neg_periodic (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ}
    (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) :
    IsFullSolution (h f g) (fun t => -γ t) ∧ Function.Periodic (fun t => -γ t) T ∧
      ∃ s t, -γ s ≠ -γ t := by
  refine ⟨Lemma2.isFullSolution_neg H.hfe H.hgo hγ, fun t => by simp [hper t], ?_⟩
  obtain ⟨a, b, hab⟩ := hnc
  exact ⟨a, b, fun h => hab (neg_injective h)⟩

/-- Some point of a periodic orbit lies on the positive `y`-axis. -/
lemma exists_pos_hit (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) :
    ∃ c, 0 < c ∧ ∃ t, γ t = (0, c) := by
  obtain ⟨hγ', hper', hnc'⟩ := neg_periodic H hγ hper hnc
  obtain ⟨t0, ht0⟩ := periodic_has_neg H hγ hT hper hnc
  obtain ⟨t1, ht1⟩ := periodic_has_neg H hγ' hT hper' hnc'
  simp only [Prod.fst_neg, neg_lt_zero] at ht1
  have hxc : Continuous fun t => (γ t).1 :=
    continuous_iff_continuousAt.2 fun t => (x_hasDerivAt (hγ t)).continuousAt
  obtain ⟨t2, -, ht2⟩ : ∃ t2 ∈ uIcc t0 t1, (γ t2).1 = 0 :=
    intermediate_value_uIcc hxc.continuousOn
      ⟨(min_le_left _ _).trans ht0.le, ht1.le.trans (le_max_right _ _)⟩
  rcases lt_trichotomy (γ t2).2 0 with h1 | h1 | h1
  · obtain ⟨c, hc, hhit, -⟩ := neg_to_pos H hγ hT hper hnc (d := -(γ t2).2) (by linarith)
      (s := t2) (Prod.ext ht2 (by simp))
    exact ⟨c, hc, hhit⟩
  · exact absurd (Prod.ext ht2 h1) (full_ne_zero H hγ hnc t2)
  · exact ⟨_, h1, t2, Prod.ext ht2 rfl⟩

/-- The set of heights of a periodic orbit on the positive `y`-axis is compact. -/
lemma hits_compact {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    IsCompact {c : ℝ | 0 ≤ c ∧ ∃ t, γ t = (0, c)} := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hΓ : IsCompact (range γ) := by
    have : range γ = γ '' Icc 0 T := by
      ext P; constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
        exact ⟨y, Ico_subset_Icc_self hy, hty.symm⟩
      · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
    rw [this]; exact isCompact_Icc.image hc
  have heq : {c : ℝ | 0 ≤ c ∧ ∃ t, γ t = (0, c)} =
      Ici 0 ∩ (fun c : ℝ => ((0 : ℝ), c)) ⁻¹' range γ := by
    ext c; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage, mem_range]
  rw [heq]
  obtain ⟨R, hR⟩ := hΓ.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Ici.inter (hΓ.isClosed.preimage (continuous_const.prodMk continuous_id))) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, fun c hc => ?_⟩
  have := hR _ hc.2
  rw [Prod.norm_def] at this
  simpa using (le_max_right _ _).trans this

/-- **Symmetric point.** The highest point of a periodic orbit on the positive `y`-axis starts a
symmetric half-turn. -/
theorem exists_symmetric (H : Hyp f g p) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hnc : ∃ s t, γ s ≠ γ t) :
    ∃ M, 0 < M ∧ (∃ t, γ t = (0, M)) ∧ IsBeta f g M M := by
  obtain ⟨hγ', hper', hnc'⟩ := neg_periodic H hγ hper hnc
  -- positive hits `S` of `γ`, and of `-γ` (= negative hits `N` of `γ`)
  have key : ∀ {δ : ℝ → ℝ × ℝ}, IsFullSolution (h f g) δ → Function.Periodic δ T →
      (∃ s t, δ s ≠ δ t) → ∃ M, 0 < M ∧ (∃ t, δ t = (0, M)) ∧
        ∀ c, 0 ≤ c → (∃ t, δ t = (0, c)) → c ≤ M := by
    intro δ hδ hperδ hncδ
    set S := {c : ℝ | 0 ≤ c ∧ ∃ t, δ t = (0, c)}
    have hS := hits_compact hδ hT hperδ
    obtain ⟨c0, hc0, hhit0⟩ := exists_pos_hit H hδ hT hperδ hncδ
    have hne : S.Nonempty := ⟨c0, hc0.le, hhit0⟩
    have hM := hS.sSup_mem hne
    refine ⟨sSup S, ?_, hM.2, fun c hc hhit => le_csSup hS.bddAbove ⟨hc, hhit⟩⟩
    rcases hM.1.eq_or_lt with h0 | h0
    · obtain ⟨t, ht⟩ := hM.2
      exact absurd (by rw [ht, ← h0]; rfl) (full_ne_zero H hδ hncδ t)
    · exact h0
  obtain ⟨M, hM0, ⟨sM, hsM⟩, hMmax⟩ := key hγ hper hnc
  obtain ⟨M', hM'0, ⟨sM', hsM'⟩, hM'max⟩ := key hγ' hper' hnc'
  have hnegγ : ∀ {c : ℝ} {t : ℝ}, -γ t = (0, c) → γ t = (0, -c) := fun h => by
    rw [← neg_neg (γ _), h]; simp
  -- half-turns from `M` and `M'`
  obtain ⟨e, he0, he⟩ := exists_isBeta H hM0
  obtain ⟨e', he'0, he'⟩ := exists_isBeta H hM'0
  have heM' : e ≤ M' := by
    obtain ⟨t, ht⟩ := pos_to_neg H hγ hsM he
    exact hM'max e he0.le ⟨t, by simp [ht]⟩
  have he'M : e' ≤ M := by
    obtain ⟨t, ht⟩ := pos_to_neg H hγ' hsM' he'
    exact hMmax e' he'0.le ⟨t, by rw [hnegγ ht, neg_neg]⟩
  -- the hits are reached from the other axis
  obtain ⟨d0, hd0, ⟨td0, htd0⟩, hd0M⟩ := neg_to_pos H hγ' hT hper' hnc' hM0 (s := sM)
    (by simp [hsM])
  obtain ⟨c0, hc0, ⟨tc0, htc0⟩, hc0M'⟩ := neg_to_pos H hγ hT hper hnc hM'0 (s := sM')
    (hnegγ hsM')
  have h1 : M ≤ e' := isBeta_le H hd0 (hM'max d0 hd0.le ⟨td0, htd0⟩) hd0M he'
  have h2 : M' ≤ e := isBeta_le H hc0 (hMmax c0 hc0.le ⟨tc0, htc0⟩) hc0M' he
  have he_eq : e = M' := le_antisymm heM' h2
  have he'_eq : e' = M := le_antisymm he'M h1
  rw [he_eq] at he; rw [he'_eq] at he'
  rcases lt_trichotomy M M' with h | h | h
  · exact absurd (isBeta_lt H hM0 h he he') (not_lt.2 h.le)
  · exact ⟨M, hM0, ⟨sM, hsM⟩, h ▸ he⟩
  · exact absurd (isBeta_lt H hM'0 h he' he) (not_lt.2 h.le)

/-- **At most one periodic orbit.** -/
theorem periodic_unique (H : Hyp f g p) {γ1 γ2 : ℝ → ℝ × ℝ}
    (h1 : IsFullSolution (h f g) γ1) {T1 : ℝ} (hT1 : 0 < T1) (hper1 : Function.Periodic γ1 T1)
    (hnc1 : ∃ s t, γ1 s ≠ γ1 t)
    (h2 : IsFullSolution (h f g) γ2) {T2 : ℝ} (hT2 : 0 < T2) (hper2 : Function.Periodic γ2 T2)
    (hnc2 : ∃ s t, γ2 s ≠ γ2 t) : range γ1 = range γ2 := by
  obtain ⟨M1, hM1, ⟨s1, hs1⟩, hb1⟩ := exists_symmetric H h1 hT1 hper1 hnc1
  obtain ⟨M2, hM2, ⟨s2, hs2⟩, hb2⟩ := exists_symmetric H h2 hT2 hper2 hnc2
  have hM : M1 = M2 := symmetric_unique H hM1 hM2 hb1 hb2
  rw [hM] at hs1
  have hsh := full_eq_shift H h1 h2 (hs1.trans hs2.symm)
  ext P; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t - (s1 - s2), ?_⟩
    rw [hsh]; ring_nf
  · rintro ⟨t, rfl⟩
    exact ⟨t + (s1 - s2), (hsh t).symm⟩

/-- **Attraction.** Every forward orbit off the origin has the periodic orbit as ω-limit set. -/
theorem omegaLim_eq_of_periodic (H : Hyp f g p) {γ : ℝ → ℝ × ℝ}
    (hγ : IsFullSolution (h f g) γ) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hnc : ∃ s t, γ s ≠ γ t) {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution (h f g) x) (hx0 : x 0 ≠ 0) :
    omegaLim x = range γ := by
  obtain ⟨γ', hγ', ⟨T', hT', hper'⟩, hnc', hΩ⟩ := Lemma5.omegaLim_periodic H.hf H.hg H.hfe H.hgo
    H.hgp H.hFt H.hp H.hneg hx hx0
  rw [hΩ]; exact periodic_unique H hγ' hT' hper' hnc' hγ hT hper hnc

end TuriMath.LienardTheorem.Lemma6
