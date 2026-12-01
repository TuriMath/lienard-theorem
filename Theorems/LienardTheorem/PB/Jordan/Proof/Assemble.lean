import Theorems.LienardTheorem.PB.Jordan.Proof.Curve
import Theorems.LienardTheorem.PB.Jordan.Equiv

/-!
# Assembling the Jordan curve theorem in `ℂ`

* `setup_of_normalized`: a curve through `-1` and `1` whose points are within `2` of both
  satisfies the hypotheses `Setup` of the core argument.
* `bconc_of_core`: the core conclusion, plus frontiers, gives B's conclusion `BConc`.
* `jordan_complex`: every Jordan curve in `ℂ` (as a `1`-periodic map injective on `[0,1)`)
  satisfies `BConc`.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Complex Metric

variable {γ : ℝ → ℂ}

lemma diam_facts {z : ℂ} (h1 : ‖z - 1‖ ≤ 2) (h2 : ‖z + 1‖ ≤ 2) :
    |z.im| < 2 ∧ |z.re| ≤ 1 ∧ (|z.re| = 1 → z.im = 0) ∧ ‖z‖ ≤ 2 := by
  have e1 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 4 := by
    have : ‖z - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - 1)]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    nlinarith
  have e2 : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 4 := by
    have : ‖z + 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z + 1)]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at this
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · intro h
    rcases (abs_eq zero_le_one).1 h with h | h <;> rw [h] at e1 e2 <;> nlinarith
  · have : ‖z‖ ^ 2 ≤ 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]

/-- Sub-arcs inside a parameter window. -/
lemma subarc (hc : Continuous γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) {a b : ℝ}
    (hab : b - a ≤ 1) (hx : ∀ x ∈ γ '' Icc a b, x.re = 0 → x ≠ γ a ∧ x ≠ γ b) :
    ∀ x ∈ γ '' Icc a b, ∀ y ∈ γ '' Icc a b, x.re = 0 → y.re = 0 →
      ∃ S ⊆ γ '' Icc a b, IsCompact S ∧ JoinedIn S x y ∧ γ a ∉ S ∧ γ b ∉ S := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hu0 hv0
  have hu' : u ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
    · rintro rfl; exact (hx _ ⟨_, hu, rfl⟩ hu0).1 rfl
    · rintro rfl; exact (hx _ ⟨_, hu, rfl⟩ hu0).2 rfl
  have hv' : v ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩
    · rintro rfl; exact (hx _ ⟨_, hv, rfl⟩ hv0).1 rfl
    · rintro rfl; exact (hx _ ⟨_, hv, rfl⟩ hv0).2 rfl
  have hsub : uIcc u v ⊆ Ioo a b := by
    intro w hw
    rcases le_total u v with h | h
    · rw [uIcc_of_le h] at hw; exact ⟨hu'.1.trans_le hw.1, hw.2.trans_lt hv'.2⟩
    · rw [uIcc_of_ge h] at hw; exact ⟨hv'.1.trans_le hw.1, hw.2.trans_lt hu'.2⟩
  refine ⟨γ '' uIcc u v, image_mono (hsub.trans Ioo_subset_Icc_self), isCompact_uIcc.image hc,
    (((convex_uIcc u v).isPathConnected nonempty_uIcc).image hc).joinedIn _
      ⟨u, left_mem_uIcc, rfl⟩ _ ⟨v, right_mem_uIcc, rfl⟩, ?_, ?_⟩
  · rintro ⟨w, hw, h⟩; exact (not_mem_subarc hp hi hab (hsub hw)).1 h
  · rintro ⟨w, hw, h⟩; exact (not_mem_subarc hp hi hab (hsub hw)).2 h

theorem setup_of_normalized (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {tb : ℝ} (htb : tb ∈ Ioo 0 1) (h0 : γ 0 = -1) (h1 : γ tb = 1)
    (hdiam : ∀ t, ‖γ t - 1‖ ≤ 2 ∧ ‖γ t + 1‖ ≤ 2) :
    Setup (range γ) (γ '' Icc 0 tb) (γ '' Icc tb 1) := by
  have hγ1 : γ 1 = -1 := by rw [← h0]; simpa using hp 0
  have hfacts : ∀ z ∈ range γ,
      |z.im| < 2 ∧ |z.re| ≤ 1 ∧ (|z.re| = 1 → z.im = 0) ∧ ‖z‖ ≤ 2 := fun z hz => by
    obtain ⟨t, rfl⟩ := hz
    exact diam_facts (hdiam t).1 (hdiam t).2
  have hre0 : ∀ x : ℂ, x.re = 0 → x ≠ -1 ∧ x ≠ 1 := fun x h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  refine
    { union := ?_
      inter := ?_
      cpt₁ := isCompact_Icc.image hc
      cpt₂ := isCompact_Icc.image hc
      join₁ := ?_
      join₂ := ?_
      sub₁ := ?_
      sub₂ := ?_
      im_lt := fun z hz => (hfacts z hz).1
      re_le := fun z hz => (hfacts z hz).2.1
      re_eq := fun z hz => (hfacts z hz).2.2.1
      ball := fun z hz => by simpa using (hfacts z hz).2.2.2
      fr := fun z hz => by
        have h := frontier_component hc hp hi hz
        exact ⟨frontier_subset_closure (by rw [h]; exact ⟨0, h0⟩),
          frontier_subset_closure (by rw [h]; exact ⟨tb, h1⟩)⟩ }
  · rw [range_eq_image_Icc hp, ← image_union, Icc_union_Icc_eq_Icc htb.1.le htb.2.le]
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    obtain ⟨n, hn⟩ := periodic_eq hp hi hst
    have hn1 : 0 ≤ (n : ℝ) := by rw [← hn]; linarith [hs.2, ht.1]
    have hn2 : (n : ℝ) ≤ 1 := by rw [← hn]; linarith [hs.1, ht.2]
    have : n = 0 ∨ n = 1 := by
      have : 0 ≤ n := by exact_mod_cast hn1
      have : n ≤ 1 := by exact_mod_cast hn2
      omega
    rcases this with rfl | rfl
    · right
      have : t = s := by simpa [sub_eq_zero] using hn
      subst this
      rw [show t = tb from le_antisymm hs.2 ht.1, h1]
    · left
      have : s = 0 := by
        push_cast at hn; linarith [hs.1, ht.2]
      rw [this, h0]
  · have := (((convex_Icc (0 : ℝ) tb).isPathConnected (nonempty_Icc.2 htb.1.le)).image hc).joinedIn
      _ ⟨0, ⟨le_rfl, htb.1.le⟩, rfl⟩ _ ⟨tb, ⟨htb.1.le, le_rfl⟩, rfl⟩
    rwa [h0, h1] at this
  · have := (((convex_Icc tb (1 : ℝ)).isPathConnected (nonempty_Icc.2 htb.2.le)).image hc).joinedIn
      _ ⟨1, ⟨htb.2.le, le_rfl⟩, rfl⟩ _ ⟨tb, ⟨le_rfl, htb.2.le⟩, rfl⟩
    rwa [hγ1, h1] at this
  · have := subarc hc hp hi (a := 0) (b := tb) (by linarith [htb.2])
      (fun x _ hx => by rw [h0, h1]; exact hre0 x hx)
    rwa [h0, h1] at this
  · have := subarc hc hp hi (a := tb) (b := 1) (by linarith [htb.1])
      (fun x _ hx => by rw [h1, hγ1]; exact (hre0 x hx).symm)
    intro x hx y hy hx0 hy0
    obtain ⟨S, h1S, h2S, h3S, h4S, h5S⟩ := this x hx y hy hx0 hy0
    rw [h1] at h4S
    rw [hγ1] at h5S
    exact ⟨S, h1S, h2S, h3S, h5S, h4S⟩

theorem bconc_of_core {C : Set ℂ} (hCc : IsCompact C) (hball : C ⊆ closedBall 0 2)
    (hcore : CoreConclusion C) (hfr : ∀ z ∈ Cᶜ, frontier (connectedComponentIn Cᶜ z) = C) :
    BConc C := by
  obtain ⟨z₀, hz₀, hz₀V, hcov⟩ := hcore
  have hCo : IsOpen Cᶜ := hCc.isClosed.isOpen_compl
  set U := connectedComponentIn Cᶜ z₀
  set V := connectedComponentIn Cᶜ (3 : ℂ)
  have hout : (closedBall (0 : ℂ) 2)ᶜ ⊆ V :=
    compl_closedBall_subset_component (by norm_num) hball (by norm_num)
  have h3 : (3 : ℂ) ∈ Cᶜ := connectedComponentIn_subset _ _ (hout (by simp; norm_num))
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    apply hz₀V
    have : U = V := (connectedComponentIn_eq hyU).trans (connectedComponentIn_eq hyV).symm
    rw [← this]; exact mem_connectedComponentIn hz₀
  have hcup : U ∪ V = Cᶜ :=
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).antisymm
      (fun z hz => hcov z hz)
  have hmax : ∀ W : Set ℂ, IsConnected W → W ⊆ Cᶜ → W ⊆ U ∨ W ⊆ V := by
    intro W hW hWC
    obtain ⟨w, hw⟩ := hW.nonempty
    rcases hcov w (hWC hw) with h | h
    · left
      show W ⊆ connectedComponentIn Cᶜ z₀
      rw [connectedComponentIn_eq h]; exact hW.isPreconnected.subset_connectedComponentIn hw hWC
    · right
      show W ⊆ connectedComponentIn Cᶜ 3
      rw [connectedComponentIn_eq h]; exact hW.isPreconnected.subset_connectedComponentIn hw hWC
  refine ⟨U, V, hCo.connectedComponentIn, hCo.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hz₀, isConnected_connectedComponentIn_iff.2 h3,
    hdisj, hcup, hmax, ?_, ?_, hfr z₀ hz₀, hfr 3 h3, ?_⟩
  · -- `U` is bounded
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset (fun y hy => ?_)
    by_contra hyB
    exact Set.disjoint_left.1 hdisj hy (hout hyB)
  · -- `V` is not bounded
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    set w : ℂ := ((max R 2 + 1 : ℝ) : ℂ)
    have hw : ‖w‖ = max R 2 + 1 := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith [le_max_right R 2])
    have hw2 : w ∈ (closedBall (0 : ℂ) 2)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, hw, not_le]
      linarith [le_max_right R 2]
    have := hR (hout hw2)
    rw [mem_closedBall, dist_zero_right, hw] at this
    linarith [le_max_left R 2]
  · -- paths from one region to the other meet the curve
    intro f hf hends
    by_contra hno
    push Not at hno
    have hW : IsConnected (f '' Icc 0 1) :=
      (isConnected_Icc zero_le_one).image _ hf
    have hWC : f '' Icc 0 1 ⊆ Cᶜ := by rintro _ ⟨t, ht, rfl⟩; exact hno t ht
    have h0 : f 0 ∈ f '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h1 : f 1 ∈ f '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rcases hmax _ hW hWC with h | h <;> rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Set.disjoint_left.1 hdisj (h h1) hb
    · exact Set.disjoint_left.1 hdisj (h h0) ha
    · exact Set.disjoint_left.1 hdisj ha (h h0)
    · exact Set.disjoint_left.1 hdisj hb (h h1)

/-- **Jordan curve theorem for normalised curves.** -/
theorem jordan_normalized (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {tb : ℝ} (htb : tb ∈ Ioo 0 1) (h0 : γ 0 = -1) (h1 : γ tb = 1)
    (hdiam : ∀ t, ‖γ t - 1‖ ≤ 2 ∧ ‖γ t + 1‖ ≤ 2) : BConc (range γ) := by
  have S := setup_of_normalized hc hp hi htb h0 h1 hdiam
  exact bconc_of_core (isCompact_range_periodic hc hp) S.ball (core S)
    (fun z hz => frontier_component hc hp hi hz)

end TuriMath.JordanCurveTheorem.Aux
