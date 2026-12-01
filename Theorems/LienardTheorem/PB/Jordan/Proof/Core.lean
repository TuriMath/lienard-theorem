import Theorems.LienardTheorem.PB.Jordan.Proof.Sets
import Theorems.LienardTheorem.PB.Jordan.Proof.Basic

/-!
# The core of the Jordan curve theorem (Maehara's argument)

The curve `C` is split into two arcs `K₁`, `K₂` from `-1` to `1`, and lies in the strip
`|Im| < 2`, in `|Re| ≤ 1`, touching `|Re| = 1` only at `±1`. With `V` the component of `3`
(the outside), we find `z₀` off `C` with `z₀ ∉ V`, and show every point off `C` lies in the
component of `z₀` or in `V`. All path arguments go through `crossing_sets`.

Reference: R. Maehara, *The Jordan curve theorem via the Brouwer fixed point theorem*,
Amer. Math. Monthly 91 (1984); here the crossing lemma replaces Brouwer.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Complex Metric

/-- The hypotheses of the core argument. -/
structure Setup (C K₁ K₂ : Set ℂ) : Prop where
  union : C = K₁ ∪ K₂
  inter : ∀ z, z ∈ K₁ → z ∈ K₂ → z = -1 ∨ z = 1
  cpt₁ : IsCompact K₁
  cpt₂ : IsCompact K₂
  join₁ : JoinedIn K₁ (-1) 1
  join₂ : JoinedIn K₂ (-1) 1
  sub₁ : ∀ x ∈ K₁, ∀ y ∈ K₁, x.re = 0 → y.re = 0 →
    ∃ S ⊆ K₁, IsCompact S ∧ JoinedIn S x y ∧ (-1 : ℂ) ∉ S ∧ (1 : ℂ) ∉ S
  sub₂ : ∀ x ∈ K₂, ∀ y ∈ K₂, x.re = 0 → y.re = 0 →
    ∃ S ⊆ K₂, IsCompact S ∧ JoinedIn S x y ∧ (-1 : ℂ) ∉ S ∧ (1 : ℂ) ∉ S
  im_lt : ∀ z ∈ C, |z.im| < 2
  re_le : ∀ z ∈ C, |z.re| ≤ 1
  re_eq : ∀ z ∈ C, |z.re| = 1 → z.im = 0
  ball : C ⊆ closedBall 0 2
  fr : ∀ z ∈ Cᶜ, (-1 : ℂ) ∈ closure (connectedComponentIn Cᶜ z) ∧
    (1 : ℂ) ∈ closure (connectedComponentIn Cᶜ z)

lemma Setup.swap {C K₁ K₂ : Set ℂ} (S : Setup C K₁ K₂) : Setup C K₂ K₁ where
  union := S.union.trans (union_comm _ _)
  inter z h2 h1 := S.inter z h1 h2
  cpt₁ := S.cpt₂
  cpt₂ := S.cpt₁
  join₁ := S.join₂
  join₂ := S.join₁
  sub₁ := S.sub₂
  sub₂ := S.sub₁
  im_lt := S.im_lt
  re_le := S.re_le
  re_eq := S.re_eq
  ball := S.ball
  fr := S.fr

/-- The conclusion of the core argument. -/
def CoreConclusion (C : Set ℂ) : Prop :=
  ∃ z₀ ∈ Cᶜ, z₀ ∉ connectedComponentIn Cᶜ (3 : ℂ) ∧
    ∀ z ∈ Cᶜ, z ∈ connectedComponentIn Cᶜ z₀ ∨ z ∈ connectedComponentIn Cᶜ (3 : ℂ)

/-- Points of the imaginary axis. -/
lemma im_axis (y : ℝ) : ((0 : ℝ) : ℂ) + y * I = y * I := by simp

lemma eq_of_re0 {z w : ℂ} (hz : z.re = 0) (hw : w.re = 0) (h : z.im = w.im) : z = w :=
  Complex.ext (hz.trans hw.symm) h

lemma axis_pt {z : ℂ} (h : z.re = 0) : ((0 : ℝ) : ℂ) + (z.im : ℂ) * I = z :=
  Complex.ext (by simp [h]) (by simp)

lemma norm_axis (y : ℝ) : ‖((0 : ℝ) : ℂ) + (y : ℂ) * I‖ = |y| := by simp

theorem core_up {C K₁ K₂ : Set ℂ} (S : Setup C K₁ K₂) {m : ℂ} (hm₁ : m ∈ K₁) (hm₀ : m.re = 0)
    (hmax : ∀ z ∈ C, z.re = 0 → z.im ≤ m.im) : CoreConclusion C := by
  have hC : IsCompact C := S.union ▸ S.cpt₁.union S.cpt₂
  have hCo : IsOpen Cᶜ := hC.isClosed.isOpen_compl
  have hK₁C : K₁ ⊆ C := S.union ▸ subset_union_left
  have hK₂C : K₂ ⊆ C := S.union ▸ subset_union_right
  have hpm : ∀ z : ℂ, z.re = 0 → z ≠ -1 ∧ z ≠ 1 := fun z h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have notK₂ : ∀ z ∈ K₁, z.re = 0 → z ∉ K₂ := fun z h1 h0 h2 => by
    rcases S.inter z h1 h2 with e | e
    · exact (hpm z h0).1 e
    · exact (hpm z h0).2 e
  have him : ∀ z ∈ C, -2 ≤ z.im ∧ z.im ≤ 2 := fun z hz =>
    ⟨(abs_le.1 (S.im_lt z hz).le).1, (abs_le.1 (S.im_lt z hz).le).2⟩
  set V := connectedComponentIn Cᶜ (3 : ℂ)
  have hout : (closedBall (0 : ℂ) 2)ᶜ ⊆ V :=
    compl_closedBall_subset_component (by norm_num) S.ball (by norm_num)
  have hV : ∀ w : ℂ, 2 < ‖w‖ → w ∈ V := fun w hw => hout (by simpa using hw)
  have intoComp : ∀ (P : Set ℂ) (x w : ℂ), IsPreconnected P → P ⊆ Cᶜ → w ∈ P →
      w ∈ connectedComponentIn Cᶜ x → P ⊆ connectedComponentIn Cᶜ x := by
    intro P x w hP hPC hw hwV
    rw [connectedComponentIn_eq hwV]
    exact hP.subset_connectedComponentIn hw hPC
  have hre0 : IsClosed {z : ℂ | z.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  set top : ℂ := ((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * I
  set bot : ℂ := ((0 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * I
  have htop : 2 ≤ top.im := by simp [top]
  have hbot : bot.im ≤ -2 := by simp [bot]
  -- Step 2: `p`, the lowest point of `K₁` on the axis
  obtain ⟨p, ⟨hp₁, hp₀⟩, hpmin⟩ := (S.cpt₁.inter_right hre0).exists_isMinOn ⟨m, hm₁, hm₀⟩
    Complex.continuous_im.continuousOn
  have hpmin' : ∀ z ∈ K₁, z.re = 0 → p.im ≤ z.im := fun z hz h0 => hpmin ⟨hz, h0⟩
  have hpm_im : p.im ≤ m.im := hmax p (hK₁C hp₁) hp₀
  obtain ⟨Smp, hSmpK, hSmpc, hSmpj, hSmp1, hSmp2⟩ := S.sub₁ m hm₁ p hp₁ hm₀ hp₀
  have hm2 : m.im ≤ 2 := (him m (hK₁C hm₁)).2
  have hp2 : -2 ≤ p.im := (him p (hK₁C hp₁)).1
  have jTop : JoinedIn (vs 0 m.im 2) top m := by
    have := joinedIn_vs (x := 0) hm2
    rwa [axis_pt hm₀] at this
  have topC : ∀ z ∈ vs 0 m.im 2, z ∈ C → z = m := fun z hz hzC => by
    obtain ⟨h0, h1, -⟩ := mem_vs.1 hz
    exact eq_of_re0 h0 hm₀ (le_antisymm (hmax z hzC h0) h1)
  have SmpK₂ : ∀ z ∈ Smp, z ∉ K₂ := fun z hz h2 => by
    rcases S.inter z (hSmpK hz) h2 with e | e
    · exact hSmp1 (e ▸ hz)
    · exact hSmp2 (e ▸ hz)
  have reS : ∀ (T : Set ℂ), T ⊆ C → ∀ z ∈ T, |z.re| ≤ 1 := fun T hT z hz => S.re_le z (hT hz)
  have revs : ∀ b a : ℝ, ∀ z ∈ vs 0 b a, |z.re| ≤ 1 := fun b a z hz => by
    rw [(mem_vs.1 hz).1]; simp
  -- Step 3: `K₂` meets the axis below `p`
  have hlow : (K₂ ∩ {z : ℂ | z.re = 0 ∧ z.im ≤ p.im}).Nonempty := by
    by_contra hne
    have jBot : JoinedIn (vs 0 (-2) p.im) p bot := by
      have := joinedIn_vs (x := 0) hp2
      rwa [axis_pt hp₀] at this
    set P := vs 0 m.im 2 ∪ Smp ∪ vs 0 (-2) p.im
    have hPj : JoinedIn P top bot :=
      ((jTop.mono (by intro z hz; simp [P, hz])).trans (hSmpj.mono (by intro z hz; simp [P, hz]))).trans
        (jBot.mono (by intro z hz; simp [P, hz]))
    obtain ⟨z, hz2, hzP⟩ := crossing_sets S.join₂ hPj (by simp) (by simp) htop hbot
      (fun z hz => (S.im_lt z (hK₂C hz)).le)
      (fun z hz => by
        rcases hz with (hz | hz) | hz
        · exact revs _ _ z hz
        · exact reS _ (hSmpK.trans hK₁C) z hz
        · exact revs _ _ z hz)
    rcases hzP with (hz | hz) | hz
    · exact notK₂ m hm₁ hm₀ (topC z hz (hK₂C hz2) ▸ hz2)
    · exact SmpK₂ z hz hz2
    · obtain ⟨h0, -, h2⟩ := mem_vs.1 hz
      exact hne ⟨z, hz2, h0, h2⟩
  obtain ⟨q, ⟨hq₂, hq₀, hqp⟩, hqmax⟩ := (S.cpt₂.inter_right (hre0.inter
      (isClosed_le Complex.continuous_im continuous_const))).exists_isMaxOn hlow
      Complex.continuous_im.continuousOn
  have hqmax' : ∀ z ∈ K₂, z.re = 0 → z.im ≤ p.im → z.im ≤ q.im := fun z hz h0 h1 =>
    hqmax ⟨hz, h0, h1⟩
  obtain ⟨r, ⟨hr₂, hr₀⟩, hrmin⟩ := (S.cpt₂.inter_right hre0).exists_isMinOn ⟨q, hq₂, hq₀⟩
    Complex.continuous_im.continuousOn
  have hrmin' : ∀ z ∈ K₂, z.re = 0 → r.im ≤ z.im := fun z hz h0 => hrmin ⟨hz, h0⟩
  have hrq : r.im ≤ q.im := hrmin' q hq₂ hq₀
  have hqp' : q.im < p.im := lt_of_le_of_ne hqp (fun h =>
    notK₂ p hp₁ hp₀ (eq_of_re0 hq₀ hp₀ h ▸ hq₂))
  have hq2 : -2 ≤ q.im := (him q (hK₂C hq₂)).1
  have hr2 : -2 ≤ r.im := (him r (hK₂C hr₂)).1
  -- Step 4: the point `z₀` between `q` and `p`, and the three parts of the axis
  set y₀ := (p.im + q.im) / 2
  set z₀ : ℂ := ((0 : ℝ) : ℂ) + (y₀ : ℂ) * I
  have hz₀re : z₀.re = 0 := by simp [z₀]
  have hz₀im : z₀.im = y₀ := by simp [z₀]
  have Mid_sub : vset 0 (Ioo q.im p.im) ⊆ Cᶜ := by
    intro z hz hzC
    obtain ⟨h0, h1, h2⟩ := mem_vset.1 hz
    rw [S.union] at hzC
    rcases hzC with h | h
    · linarith [hpmin' z h h0]
    · linarith [hqmax' z h h0 h2.le]
  have hz₀Mid : z₀ ∈ vset 0 (Ioo q.im p.im) :=
    vset_mem_self _ _ ⟨by simp only [y₀]; linarith, by simp only [y₀]; linarith⟩
  have hz₀C : z₀ ∈ Cᶜ := Mid_sub hz₀Mid
  set U := connectedComponentIn Cᶜ z₀
  have MidU : vset 0 (Ioo q.im p.im) ⊆ U :=
    (isPreconnected_vset isPreconnected_Ioo).subset_connectedComponentIn hz₀Mid Mid_sub
  have Up_sub : vset 0 (Ioc m.im 3) ⊆ Cᶜ := by
    intro z hz hzC
    obtain ⟨h0, h1, -⟩ := mem_vset.1 hz
    linarith [hmax z hzC h0]
  have UpV : vset 0 (Ioc m.im 3) ⊆ V :=
    intoComp _ _ _ (isPreconnected_vset isPreconnected_Ioc) Up_sub
      (vset_mem_self 0 3 ⟨by linarith, le_rfl⟩) (hV _ (by rw [norm_axis]; norm_num))
  have Lo_sub : vset 0 (Ico (-3) r.im) ⊆ Cᶜ := by
    intro z hz hzC
    obtain ⟨h0, -, h2⟩ := mem_vset.1 hz
    rw [S.union] at hzC
    rcases hzC with h | h
    · linarith [hpmin' z h h0]
    · linarith [hrmin' z h h0]
  have LoV : vset 0 (Ico (-3) r.im) ⊆ V :=
    intoComp _ _ _ (isPreconnected_vset isPreconnected_Ico) Lo_sub
      (vset_mem_self 0 (-3) ⟨le_rfl, by linarith⟩) (hV _ (by rw [norm_axis]; norm_num))
  have jpz₀ : JoinedIn (vs 0 y₀ p.im) p z₀ := by
    have := joinedIn_vs (x := 0) (show y₀ ≤ p.im by simp only [y₀]; linarith)
    rwa [axis_pt hp₀] at this
  have hm1C : (-1 : ℂ) ∈ C := hK₁C S.join₁.mem.1
  have h1C : (1 : ℂ) ∈ C := hK₁C S.join₁.mem.2
  -- Step 5: `z₀` is not in the outer component
  have hz₀V : z₀ ∉ V := by
    intro hz₀V
    have hVo : IsOpen V := hCo.connectedComponentIn
    have h3V : (3 : ℂ) ∈ V := hV 3 (by norm_num)
    have hVp : IsPathConnected V :=
      hVo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2
        (connectedComponentIn_subset _ _ h3V))
    have hJ := hVp.joinedIn z₀ hz₀V 3 h3V
    set δ := hJ.somePath
    set d : ℝ → ℂ := fun t => δ.extend t
    have hdc : Continuous d := δ.continuous_extend
    have hdV : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ V := fun t ht => by
      simp only [d]; rw [Path.extend_apply _ ht]; exact hJ.somePath_mem _
    set Sx := Icc (0 : ℝ) 1 ∩ {t | 1 ≤ |(d t).re|}
    have hSc : IsClosed Sx := isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop))
    have h1S : (1 : ℝ) ∈ Sx := ⟨right_mem_Icc.2 zero_le_one, by simp [d]⟩
    have hSbdd : BddBelow Sx := ⟨0, fun t ht => ht.1.1⟩
    set τ := sInf Sx
    have hτS : τ ∈ Sx := hSc.csInf_mem ⟨1, h1S⟩ hSbdd
    have hbefore : ∀ t ∈ Icc (0 : ℝ) 1, t < τ → |(d t).re| < 1 := fun t ht htτ => by
      by_contra h
      push Not at h
      exact absurd (csInf_le hSbdd ⟨ht, h⟩) (not_le.2 htτ)
    have hτpos : 0 < τ := by
      rcases hτS.1.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h2 := hτS.2
        have hd0 : d 0 = z₀ := by simp [d]
        rw [← h] at h2
        simp only [mem_ofPred_eq, hd0, hz₀re, abs_zero] at h2
        norm_num at h2
    have hre_le : ∀ t ∈ Icc 0 τ, |(d t).re| ≤ 1 := by
      have hcl : IsClosed {t : ℝ | |(d t).re| ≤ 1} := isClosed_le (by fun_prop) continuous_const
      have hsub : Ico 0 τ ⊆ {t : ℝ | |(d t).re| ≤ 1} := fun t ht =>
        (hbefore t ⟨ht.1, ht.2.le.trans hτS.1.2⟩ ht.2).le
      have := hcl.closure_subset_iff.2 hsub
      intro t ht
      apply this
      have hcl' : closure (Ico (0 : ℝ) τ) = Icc 0 τ := closure_Ico hτpos.ne
      exact hcl' ▸ ht
    set e := d τ
    have heV : e ∈ V := hdV τ hτS.1
    have he1 : |e.re| = 1 := le_antisymm (hre_le τ ⟨hτpos.le, le_rfl⟩) hτS.2
    have heC : e ∈ Cᶜ := connectedComponentIn_subset _ _ heV
    have heim : e.im ≠ 0 := by
      intro h
      rcases (abs_eq zero_le_one).1 he1 with h' | h'
      · exact heC (by convert h1C using 1; exact Complex.ext (by simp [h']) (by simp [h]))
      · exact heC (by convert hm1C using 1; exact Complex.ext (by simp [h']) (by simp [h]))
    set A := d '' Icc 0 τ
    have hAj : JoinedIn A z₀ e :=
      (((convex_Icc 0 τ).isPathConnected (nonempty_Icc.2 hτpos.le)).image hdc).joinedIn _
        ⟨0, ⟨le_rfl, hτpos.le⟩, by simp [d]⟩ _ ⟨τ, ⟨hτpos.le, le_rfl⟩, rfl⟩
    have hAC : A ⊆ Cᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact connectedComponentIn_subset _ _ (hdV t ⟨ht.1, ht.2.trans hτS.1.2⟩)
    have hAre : ∀ z ∈ A, |z.re| ≤ 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact hre_le t ht
    rcases lt_or_gt_of_ne heim with hneg | hpos
    · -- the exit is below the real axis: run down to the bottom, avoiding `K₂`
      set B := vs e.re (min e.im (-2)) e.im
      have hBj : JoinedIn B e (((e.re : ℝ) : ℂ) + ((min e.im (-2) : ℝ) : ℂ) * I) := by
        have := joinedIn_vs (x := e.re) (min_le_left e.im (-2))
        rwa [← re_im_eq e] at this
      have hBC : B ⊆ Cᶜ := by
        intro z hz hzC
        obtain ⟨h0, -, h2⟩ := mem_vs.1 hz
        have := S.re_eq z hzC (h0 ▸ he1)
        linarith
      have hBre : ∀ z ∈ B, |z.re| ≤ 1 := fun z hz => by rw [(mem_vs.1 hz).1, he1]
      set P := vs 0 m.im 2 ∪ Smp ∪ vs 0 y₀ p.im ∪ A ∪ B
      have hPj : JoinedIn P top _ :=
        ((((jTop.mono (by intro z hz; simp [P, hz])).trans
          (hSmpj.mono (by intro z hz; simp [P, hz]))).trans
          (jpz₀.mono (by intro z hz; simp [P, hz]))).trans
          (hAj.mono (by intro z hz; simp [P, hz]))).trans
          (hBj.mono (by intro z hz; simp [P, hz]))
      obtain ⟨z, hz2, hzP⟩ := crossing_sets S.join₂ hPj (by simp) (by simp) htop
        (by simp)
        (fun z hz => (S.im_lt z (hK₂C hz)).le)
        (fun z hz => by
          rcases hz with (((hz | hz) | hz) | hz) | hz
          · exact revs _ _ z hz
          · exact reS _ (hSmpK.trans hK₁C) z hz
          · exact revs _ _ z hz
          · exact hAre z hz
          · exact hBre z hz)
      rcases hzP with (((hz | hz) | hz) | hz) | hz
      · exact notK₂ m hm₁ hm₀ (topC z hz (hK₂C hz2) ▸ hz2)
      · exact SmpK₂ z hz hz2
      · obtain ⟨h0, h1, h2⟩ := mem_vs.1 hz
        have := hqmax' z hz2 h0 h2
        simp only [y₀] at h1
        linarith
      · exact hAC hz (hK₂C hz2)
      · exact hBC hz (hK₂C hz2)
    · -- the exit is above the real axis: run up to the top, avoiding `K₁`
      set Tt := vs e.re e.im (max e.im 2)
      have hTj : JoinedIn Tt (((e.re : ℝ) : ℂ) + ((max e.im 2 : ℝ) : ℂ) * I) e := by
        have := joinedIn_vs (x := e.re) (le_max_left e.im 2)
        rwa [← re_im_eq e] at this
      have hTC : Tt ⊆ Cᶜ := by
        intro z hz hzC
        obtain ⟨h0, h1, -⟩ := mem_vs.1 hz
        have := S.re_eq z hzC (h0 ▸ he1)
        linarith
      have hTre : ∀ z ∈ Tt, |z.re| ≤ 1 := fun z hz => by rw [(mem_vs.1 hz).1, he1]
      have jz₀bot : JoinedIn (vs 0 (-2) y₀) z₀ bot :=
        joinedIn_vs (x := 0) (show -2 ≤ y₀ by simp only [y₀]; linarith)
      set P := Tt ∪ A ∪ vs 0 (-2) y₀
      have hPj : JoinedIn P _ bot :=
        ((hTj.mono (by intro z hz; simp [P, hz])).trans
          (hAj.symm.mono (by intro z hz; simp [P, hz]))).trans
          (jz₀bot.mono (by intro z hz; simp [P, hz]))
      obtain ⟨z, hz1, hzP⟩ := crossing_sets S.join₁ hPj (by simp) (by simp)
        (by simp) hbot
        (fun z hz => (S.im_lt z (hK₁C hz)).le)
        (fun z hz => by
          rcases hz with (hz | hz) | hz
          · exact hTre z hz
          · exact hAre z hz
          · exact revs _ _ z hz)
      rcases hzP with (hz | hz) | hz
      · exact hTC hz (hK₁C hz1)
      · exact hAC hz (hK₁C hz1)
      · obtain ⟨h0, -, h2⟩ := mem_vs.1 hz
        have := hpmin' z hz1 h0
        simp only [y₀] at h2
        linarith
  -- Step 6: there is no third component
  refine ⟨z₀, hz₀C, hz₀V, fun z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  set W := connectedComponentIn Cᶜ z
  have hzW : z ∈ W := mem_connectedComponentIn hz
  have hWC : W ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hWU : ∀ y ∈ W, y ∉ U := fun y hyW hyU => hcon.1 (by
    rw [connectedComponentIn_eq hyU, ← connectedComponentIn_eq hyW]; exact hzW)
  have hWV : ∀ y ∈ W, y ∉ V := fun y hyW hyV => hcon.2 (by
    rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hyW]; exact hzW)
  -- the barrier `Γ` from top to bottom: axis, arc of `K₁`, axis, arc of `K₂`, axis
  obtain ⟨Sqr, hSqrK, hSqrc, hSqrj, hSqr1, hSqr2⟩ := S.sub₂ q hq₂ r hr₂ hq₀ hr₀
  have jpq : JoinedIn (vs 0 q.im p.im) p q := by
    have := joinedIn_vs (x := 0) hqp
    rwa [axis_pt hp₀, axis_pt hq₀] at this
  have jrb : JoinedIn (vs 0 (-2) r.im) r bot := by
    have := joinedIn_vs (x := 0) hr2
    rwa [axis_pt hr₀] at this
  set Γ := vs 0 m.im 2 ∪ Smp ∪ vs 0 q.im p.im ∪ Sqr ∪ vs 0 (-2) r.im
  have hΓj : JoinedIn Γ top bot :=
    ((((jTop.mono (by intro z hz; simp [Γ, hz])).trans
      (hSmpj.mono (by intro z hz; simp [Γ, hz]))).trans
      (jpq.mono (by intro z hz; simp [Γ, hz]))).trans
      (hSqrj.mono (by intro z hz; simp [Γ, hz]))).trans
      (jrb.mono (by intro z hz; simp [Γ, hz]))
  have hΓre : ∀ z ∈ Γ, |z.re| ≤ 1 := by
    intro z hz
    rcases hz with (((hz | hz) | hz) | hz) | hz
    · exact revs _ _ z hz
    · exact reS _ (hSmpK.trans hK₁C) z hz
    · exact revs _ _ z hz
    · exact reS _ (hSqrK.trans hK₂C) z hz
    · exact revs _ _ z hz
  have hΓc : IsClosed Γ :=
    (((((isCompact_vs _ _ _).union hSmpc).union (isCompact_vs _ _ _)).union hSqrc).union
      (isCompact_vs _ _ _)).isClosed
  have hΓpm : ∀ c : ℂ, c.re ≠ 0 → c ∉ Smp → c ∉ Sqr → c ∉ Γ := by
    intro c hc h1 h2 hcΓ
    rcases hcΓ with (((h | h) | h) | h) | h
    · exact hc (mem_vs.1 h).1
    · exact h1 h
    · exact hc (mem_vs.1 h).1
    · exact h2 h
    · exact hc (mem_vs.1 h).1
  have hΓm1 : (-1 : ℂ) ∉ Γ := hΓpm _ (by simp) hSmp1 hSqr1
  have hΓ1 : (1 : ℂ) ∉ Γ := hΓpm _ (by simp) hSmp2 hSqr2
  -- `W` misses `Γ`
  have hWΓ : ∀ y ∈ W, y ∉ Γ := by
    intro y hyW hyΓ
    have hyC := hWC hyW
    rcases hyΓ with (((h | h) | h) | h) | h
    · obtain ⟨h0, h1, h2⟩ := mem_vs.1 h
      rcases h1.lt_or_eq with h1 | h1
      · exact hWV y hyW (UpV (mem_vset.2 ⟨h0, h1, by linarith⟩))
      · exact hyC (eq_of_re0 h0 hm₀ h1.symm ▸ hK₁C hm₁)
    · exact hyC (hK₁C (hSmpK h))
    · obtain ⟨h0, h1, h2⟩ := mem_vs.1 h
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact hWU y hyW (MidU (mem_vset.2 ⟨h0, h1, h2⟩))
        · exact hyC (eq_of_re0 h0 hp₀ h2 ▸ hK₁C hp₁)
      · exact hyC (eq_of_re0 h0 hq₀ h1.symm ▸ hK₂C hq₂)
    · exact hyC (hK₂C (hSqrK h))
    · obtain ⟨h0, h1, h2⟩ := mem_vs.1 h
      rcases h2.lt_or_eq with h2 | h2
      · exact hWV y hyW (LoV (mem_vset.2 ⟨h0, by linarith, h2⟩))
      · exact hyC (eq_of_re0 h0 hr₀ h2 ▸ hK₂C hr₂)
  -- `W` stays in the strip `|Im| ≤ 2`
  have hWim : ∀ y ∈ W, |y.im| ≤ 2 := by
    intro y hyW
    by_contra hy
    push Not at hy
    rcases lt_abs.1 hy with hy | hy
    · have hH : IsPreconnected {w : ℂ | 2 < w.im} :=
        ((convex_Ioi (2 : ℝ)).is_linear_preimage Complex.imLm.isLinear).isPreconnected
      have hHC : {w : ℂ | 2 < w.im} ⊆ Cᶜ := fun w hw hwC => by
        have := (abs_le.1 (S.im_lt w hwC).le).2; simp only [mem_ofPred_eq] at hw; linarith
      have := intoComp _ _ _ hH hHC (show ((0 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I ∈ {w : ℂ | 2 < w.im}
        by simp; norm_num) (hV _ (by rw [norm_axis]; norm_num))
      exact hWV y hyW (this hy)
    · have hH : IsPreconnected {w : ℂ | w.im < -2} :=
        ((convex_Iio (-2 : ℝ)).is_linear_preimage Complex.imLm.isLinear).isPreconnected
      have hHC : {w : ℂ | w.im < -2} ⊆ Cᶜ := fun w hw hwC => by
        have := (abs_le.1 (S.im_lt w hwC).le).1; simp only [mem_ofPred_eq] at hw; linarith
      have := intoComp _ _ _ hH hHC (show ((0 : ℝ) : ℂ) + ((-3 : ℝ) : ℂ) * I ∈ {w : ℂ | w.im < -2}
        by simp; norm_num) (hV _ (by rw [norm_axis]; norm_num))
      exact hWV y hyW (this (by simp only [mem_ofPred_eq]; linarith))
  -- small balls around `±1` miss `Γ`
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hΓc.isOpen_compl (-1) hΓm1
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 hΓc.isOpen_compl 1 hΓ1
  set ε := min (min ε₁ ε₂) 1
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) one_pos
  obtain ⟨w₁, hw₁W, hw₁⟩ := Metric.mem_closure_iff.1 (S.fr z hz).1 ε hε
  obtain ⟨w₂, hw₂W, hw₂⟩ := Metric.mem_closure_iff.1 (S.fr z hz).2 ε hε
  have seg₁ : segment ℝ (-1) w₁ ⊆ ball (-1) ε :=
    (convex_ball _ _).segment_subset (mem_ball_self hε) (by rwa [mem_ball, dist_comm])
  have seg₂ : segment ℝ w₂ 1 ⊆ ball 1 ε :=
    (convex_ball _ _).segment_subset (by rwa [mem_ball, dist_comm]) (mem_ball_self hε)
  have hball_im : ∀ (c y : ℂ), c.im = 0 → y ∈ ball c ε → |y.im| ≤ 2 := by
    intro c y hc hy
    rw [mem_ball, dist_eq_norm] at hy
    have := Complex.abs_im_le_norm (y - c)
    rw [Complex.sub_im, hc, sub_zero] at this
    have : ε ≤ 1 := min_le_right _ _
    linarith
  have hWp : IsPathConnected W :=
    hCo.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hz)
  set P := segment ℝ (-1) w₁ ∪ W ∪ segment ℝ w₂ 1
  have hPj : JoinedIn P (-1) 1 :=
    (((joinedIn_segment _ _).mono (by intro y hy; simp [P, hy])).trans
      ((hWp.joinedIn w₁ hw₁W w₂ hw₂W).mono (by intro y hy; simp [P, hy]))).trans
      ((joinedIn_segment _ _).mono (by intro y hy; simp [P, hy]))
  obtain ⟨y, hyP, hyΓ⟩ := crossing_sets hPj hΓj (by simp) (by simp) htop hbot
    (fun y hy => by
      rcases hy with (hy | hy) | hy
      · exact hball_im (-1) y (by simp) (seg₁ hy)
      · exact hWim y hy
      · exact hball_im 1 y (by simp) (seg₂ hy))
    hΓre
  rcases hyP with (hy | hy) | hy
  · exact hb₁ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (seg₁ hy)) hyΓ
  · exact hWΓ y hy hyΓ
  · exact hb₂ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (seg₂ hy)) hyΓ

theorem core {C K₁ K₂ : Set ℂ} (S : Setup C K₁ K₂) : CoreConclusion C := by
  have hC : IsCompact C := S.union ▸ S.cpt₁.union S.cpt₂
  -- the imaginary axis meets the curve
  have hmeet : (K₁ ∩ vs 0 (-2) 2).Nonempty := by
    have h := crossing_sets S.join₁ (joinedIn_vs (x := 0) (by norm_num : (-2 : ℝ) ≤ 2))
      (by simp) (by simp) (by simp) (by simp)
      (fun z hz => (S.im_lt z (S.union ▸ Or.inl hz)).le)
      (fun z hz => by rw [(mem_vs.1 hz).1]; simp)
    exact h
  set T := C ∩ {z : ℂ | z.re = 0}
  have hT : IsCompact T := hC.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hTne : T.Nonempty := ⟨z, S.union ▸ Or.inl hz1, (mem_vs.1 hz2).1⟩
  obtain ⟨m, ⟨hmC, hm₀⟩, hmmax⟩ := hT.exists_isMaxOn hTne Complex.continuous_im.continuousOn
  have hmax : ∀ z ∈ C, z.re = 0 → z.im ≤ m.im := fun z hz h0 => hmmax ⟨hz, h0⟩
  rcases (S.union ▸ hmC : m ∈ K₁ ∪ K₂) with h | h
  · exact core_up S h hm₀ hmax
  · exact core_up S.swap h hm₀ hmax

end TuriMath.JordanCurveTheorem.Aux
