import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Lemmas.Basics
import Theorems.LienardTheorem.Lemmas.Existence
import Theorems.LienardTheorem.Lemmas.OriginRepeller
import Theorems.LienardTheorem.Lemmas.PBBridge

/-!
# Lemma 5 (part 1): a limit cycle exists

* `omegaLim_periodic`: the ω-limit set of every forward orbit off the origin is a non-constant
  periodic orbit (Lemmas 1, 3, 4).
* `eq_zero_of_periodic_small`: a periodic solution through a point with `V < G(p)` is the
  equilibrium. So points with `0 < V < G(p)` lie on no periodic orbit.
* `exists_limitCycle`: the system has a limit cycle (the ω-limit set of `(0, ε)`, small `ε`).
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma5

open TuriMath.LienardTheorem.A
open TuriMath.LienardTheorem.Lemma4 (V bigG)

variable {f g : ℝ → ℝ}

theorem omegaLim_periodic (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    (hFt : Tendsto (bigF f) atTop atTop)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0)
    {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution (h f g) x) (hx0 : x 0 ≠ 0) :
    ∃ γ : ℝ → ℝ × ℝ, IsFullSolution (h f g) γ ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
      (∃ s t : ℝ, γ s ≠ γ t) ∧ omegaLim x = range γ := by
  obtain ⟨R, hR⟩ := Lemma3.forward_solution_bounded hf.continuous hg.continuous hfe hgo hgp hFt hx
  have hb : Bornology.IsBounded (x '' Ici 0) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨R, by rintro _ ⟨t, ht, rfl⟩; exact hR t ht⟩
  refine Lemma1.periodic_of_bounded_no_equilibria (Lemma2.h_contDiff hf hg) hx hb ?_
  intro q hq hq0
  have : q = 0 := (Lemma2.h_eq_zero_iff hfe hgo hgp).1 hq0
  subst this
  exact Lemma4.origin_not_mem_omegaLim hg hfe hgo hgp hp hF hx hx0 hq

/-- Derivative of `V` along a full solution. -/
lemma V_hasDerivAt (hg : Continuous g) {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) (t : ℝ) :
    HasDerivAt (fun s => V g (γ s)) (-(g (γ t).1 * bigF f (γ t).1)) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have h3 := (Lemma4.bigG_hasDerivAt hg (γ t).1).comp t h1
  have h4 := (h2.pow 2).div_const 2
  have h5 := h3.add h4
  refine h5.congr_deriv ?_
  simp only [h, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp]
  norm_num
  ring

/-- A periodic solution through a point with `V < G(p)` is the equilibrium at the origin. -/
theorem eq_zero_of_periodic_small (hg : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0)
    {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution (h f g) γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hsmall : V g (γ 0) < bigG g p) : ∀ t, γ t = 0 := by
  have hgc : Continuous g := hg.continuous
  -- forward solution started at time `c`
  have hfwd : ∀ c : ℝ, IsForwardSolution (h f g) (fun s => γ (s + c)) := by
    intro c t _
    exact (hγ (t + c)).comp_add_const t c |>.hasDerivWithinAt
  set φ : ℝ → ℝ := fun s => V g (γ s) with hφ
  -- `φ t ≥ φ 0` for `t ≥ 0`
  have hlow : ∀ t, 0 ≤ t → φ 0 ≤ φ t := by
    intro t ht
    have := Lemma4.V_ge_min hg hfe hgo hgp hp hF (hfwd 0) t ht
    simp only [add_zero] at this
    rwa [min_eq_left hsmall.le] at this
  -- `φ t ≤ φ 0` for all `t`
  have hup : ∀ t, φ t ≤ φ 0 := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ n * T := by
      obtain ⟨n, hn⟩ := Archimedean.arch t hT
      exact ⟨n, by simpa [nsmul_eq_mul] using hn⟩
    have h1 := Lemma4.V_ge_min hg hfe hgo hgp hp hF (hfwd t) (n * T - t) (by linarith)
    simp only [zero_add, sub_add_cancel] at h1
    have h2 : γ (n * T) = γ 0 := by simpa using hper.nat_mul_eq n
    rw [h2] at h1
    by_contra hlt
    rw [not_le] at hlt
    rcases le_total (V g (γ t)) (bigG g p) with h3 | h3
    · rw [min_eq_left h3] at h1; exact absurd h1 (not_le.2 hlt)
    · rw [min_eq_right h3] at h1; exact absurd h1 (not_le.2 hsmall)
  -- so `φ` is constant on `t ≥ 0`, and also for all `t` by periodicity
  have hconst : ∀ t, φ t = φ 0 := by
    intro t
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
    have : φ t = φ y := by simp only [hφ, hty]
    rw [this]; exact le_antisymm (hup y) (hlow y hy.1)
  -- derivative zero, so `g x F x = 0`, so `x = 0`
  have hx0 : ∀ t, (γ t).1 = 0 := by
    intro t
    have hd := V_hasDerivAt hgc hγ t
    have hd0 : HasDerivAt φ 0 t := by
      have : φ = fun _ => φ 0 := funext hconst
      rw [this]; exact hasDerivAt_const _ _
    have hz : g (γ t).1 * bigF f (γ t).1 = 0 := by
      have := hd.unique hd0; linarith
    have hlt : |(γ t).1| < p := by
      apply Lemma4.abs_lt_of_V_lt hgc hgp hgo hp
      show φ t < bigG g p
      rw [hconst t]; exact hsmall
    rcases mul_eq_zero.1 hz with h1 | h1
    · exact (Lemma2.g_eq_zero_iff hgo hgp).1 h1
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have := hF (-(γ t).1) (by linarith) (by rw [abs_of_neg hneg] at hlt; linarith)
        rw [Lemma4.bigF_odd hfe, h1] at this; simp at this
      · have := hF (γ t).1 hpos (by rw [abs_of_pos hpos] at hlt; exact hlt)
        rw [h1] at this; exact lt_irrefl _ this
  -- then `y = ẋ = 0`
  intro t
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
  have hd0 : HasDerivAt (fun s => (γ s).1) 0 t := by
    have : (fun s => (γ s).1) = fun _ => (0 : ℝ) := funext hx0
    rw [this]; exact hasDerivAt_const _ _
  have := hd.unique hd0
  simp only [h, ContinuousLinearMap.coe_fst', hx0 t, Lemma2.bigF_zero, sub_zero] at this
  exact Prod.ext (hx0 t) this

/-- **Lemma 5 (existence).** The Liénard system has a limit cycle. -/
theorem exists_limitCycle (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    (hFt : Tendsto (bigF f) atTop atTop)
    {p : ℝ} (hp : 0 < p) (hF : ∀ x : ℝ, 0 < x → x < p → bigF f x < 0) :
    ∃ Γ, IsLimitCycle (h f g) Γ := by
  have hgc : Continuous g := hg.continuous
  have hGp : 0 < bigG g p := Lemma4.bigG_pos hgc hgp hgo hp.ne'
  set ε := Real.sqrt (bigG g p) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 hGp
  set z : ℝ × ℝ := (0, ε) with hz
  have hz0 : z ≠ 0 := fun h0 => hε0.ne' (congrArg Prod.snd h0)
  have hVz : V g z < bigG g p := by
    have hG0 : bigG g 0 = 0 := by simp [bigG]
    simp only [V, hz, hG0, zero_add]
    rw [Real.sq_sqrt hGp.le]; linarith
  obtain ⟨x, hx, hx0⟩ := Lemma3.exists_forward_solution hf.continuous hg hfe hgo hgp hFt z
  obtain ⟨γ, hγ, ⟨T, hT, hper⟩, hnc, hΩ⟩ :=
    omegaLim_periodic hf hg hfe hgo hgp hFt hp hF hx (hx0 ▸ hz0)
  refine ⟨range γ, ⟨γ, hγ, ⟨T, hT, hper⟩, hnc, rfl⟩, Or.inl ⟨x, hx, ?_, hΩ⟩⟩
  rintro ⟨s, hs⟩
  -- the shifted orbit through `z` is periodic, hence the equilibrium
  have hγ' : IsFullSolution (h f g) (fun t => γ (t + s)) := fun t => by
    exact (hγ (t + s)).comp_add_const t s
  have hper' : Function.Periodic (fun t => γ (t + s)) T := fun t => by
    simp only [add_right_comm t T s]; exact hper _
  have := eq_zero_of_periodic_small hg hfe hgo hgp hp hF hγ' hT hper'
    (by simp only [zero_add, hs, hx0]; exact hVz) 0
  simp only [zero_add, hs, hx0] at this
  exact hz0 this

end TuriMath.LienardTheorem.Lemma5
