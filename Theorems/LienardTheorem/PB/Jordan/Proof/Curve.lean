import Theorems.LienardTheorem.PB.Jordan.Proof.Arc
import Theorems.LienardTheorem.PB.Jordan.Proof.Core

/-!
# Periodic parametrisations of a Jordan curve (proof of the Jordan curve theorem)

`γ : ℝ → ℂ` continuous, `1`-periodic and injective on `[0,1)`.
* `periodic_eq`: `γ s = γ t` only if `s - t ∈ ℤ`.
* `frontier_component`: every component of the complement has the whole curve as frontier
  (using `arc_compl_isConnected`).
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Complex Metric

variable {γ : ℝ → ℂ}

lemma periodic_fract (hp : Function.Periodic γ 1) (t : ℝ) : γ (Int.fract t) = γ t := by
  rw [Int.fract, show t - ⌊t⌋ = t - (⌊t⌋ : ℤ) * (1 : ℝ) by ring]
  exact hp.sub_int_mul_eq _

lemma periodic_eq (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) {s t : ℝ}
    (h : γ s = γ t) : ∃ n : ℤ, s - t = n := by
  have := hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    (by rw [periodic_fract hp, periodic_fract hp, h])
  refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
  have hs := Int.floor_add_fract s
  have ht := Int.floor_add_fract t
  push_cast
  linarith

/-- An integer strictly between `-1` and `1` is `0`. -/
lemma int_eq_zero_of_abs_lt {n : ℤ} (h1 : -1 < (n : ℝ)) (h2 : (n : ℝ) < 1) : n = 0 := by
  have : -1 < n := by exact_mod_cast h1
  have : n < 1 := by exact_mod_cast h2
  omega

lemma range_eq_image_Icc (hp : Function.Periodic γ 1) : range γ = γ '' Icc 0 1 := by
  refine (image_subset_range _ _).antisymm' ?_ |>.symm.symm
  rintro _ ⟨t, rfl⟩
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, periodic_fract hp t⟩

lemma isCompact_range_periodic (hc : Continuous γ) (hp : Function.Periodic γ 1) :
    IsCompact (range γ) := by
  rw [range_eq_image_Icc hp]; exact isCompact_Icc.image hc

/-- A sub-arc `γ '' [u,v]` of a parameter window `(a, b)` of length at most `1` misses `γ a`
and `γ b`. -/
lemma not_mem_subarc (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) {a b w : ℝ}
    (hab : b - a ≤ 1) (hw : w ∈ Ioo a b) : γ w ≠ γ a ∧ γ w ≠ γ b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := periodic_eq hp hi h
    have := int_eq_zero_of_abs_lt (n := n) (by linarith [hw.1, hw.2]) (by linarith [hw.1, hw.2])
    subst this; simp at hn; linarith [hw.1]
  · intro h
    obtain ⟨n, hn⟩ := periodic_eq hp hi h
    have := int_eq_zero_of_abs_lt (n := n) (by linarith [hw.1, hw.2]) (by linarith [hw.1, hw.2])
    subst this; simp at hn; linarith [hw.2]

/-- **Every component of the complement of the curve has the whole curve as its frontier.** -/
theorem frontier_component (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) {z : ℂ} (hz : z ∈ (range γ)ᶜ) :
    frontier (connectedComponentIn (range γ)ᶜ z) = range γ := by
  set C := range γ
  set O := connectedComponentIn Cᶜ z
  have hCc : IsCompact C := isCompact_range_periodic hc hp
  have hCo : IsOpen Cᶜ := hCc.isClosed.isOpen_compl
  have hfrC : frontier O ⊆ C := by
    have := frontier_connectedComponentIn_subset hCo z
    rwa [compl_compl] at this
  refine hfrC.antisymm ?_
  rintro _ ⟨t₀, rfl⟩
  by_contra hc0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_frontier.isOpen_compl _ hc0
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hc t₀ ε hε
  set d := min (δ / 2) (1 / 4)
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd4 : d ≤ 1 / 4 := min_le_right _ _
  set α : ℝ → ℂ := fun s => γ (t₀ + d + s * (1 - 2 * d))
  have hαc : Continuous α := by fun_prop
  have hαi : InjOn α (Icc 0 1) := by
    intro s hs s' hs' h
    obtain ⟨n, hn⟩ := periodic_eq hp hi h
    have hk : (s - s') * (1 - 2 * d) = n := by linarith
    have h1 : -1 < (n : ℝ) := by
      rw [← hk]; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
    have h2 : (n : ℝ) < 1 := by
      rw [← hk]; nlinarith [hs.1, hs.2, hs'.1, hs'.2]
    have := int_eq_zero_of_abs_lt h1 h2
    subst this
    have : (s - s') * (1 - 2 * d) = 0 := by simpa using hk
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  set A := α '' Icc 0 1
  have hAconn := arc_compl_isConnected α hαc.continuousOn hαi
  have hAC : A ⊆ C := by rintro _ ⟨s, -, rfl⟩; exact ⟨_, rfl⟩
  -- the frontier of `O` lies on the arc
  have hfrA : frontier O ⊆ A := by
    intro x hx
    obtain ⟨t, rfl⟩ := hfrC hx
    set u := t - ⌊t - (t₀ - d)⌋
    have hu1 : t₀ - d ≤ u := by
      have := Int.floor_le (t - (t₀ - d)); simp only [u]; linarith
    have hu2 : u < t₀ - d + 1 := by
      have := Int.lt_floor_add_one (t - (t₀ - d)); simp only [u]; linarith
    have hγu : γ u = γ t := by
      simp only [u]
      rw [show t - ⌊t - (t₀ - d)⌋ = t - ((⌊t - (t₀ - d)⌋ : ℤ) : ℝ) * (1 : ℝ) by ring]
      exact hp.sub_int_mul_eq _
    by_cases hu3 : u < t₀ + d
    · exfalso
      have : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact hball (hcont u this) (hγu ▸ hx)
    · push Not at hu3
      refine ⟨(u - t₀ - d) / (1 - 2 * d), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith
      · simp only [α]
        rw [div_mul_cancel₀ _ (by linarith : (1 - 2 * d) ≠ 0), ← hγu]
        congr 1; ring
  have hcA : γ t₀ ∉ A := by
    rintro ⟨s, hs, h⟩
    obtain ⟨n, hn⟩ := periodic_eq hp hi h
    have h1 : -1 < (n : ℝ) := by rw [← hn]; nlinarith [hs.1, hs.2]
    have h2 : (n : ℝ) < 1 := by rw [← hn]; nlinarith [hs.1, hs.2]
    have := int_eq_zero_of_abs_lt h1 h2
    subst this
    simp at hn
    nlinarith [hs.1, hs.2]
  have hOo : IsOpen O := hCo.connectedComponentIn
  have hzO : z ∈ O := mem_connectedComponentIn hz
  have hOA : O ⊆ Aᶜ := fun y hy hyA => connectedComponentIn_subset _ _ hy (hAC hyA)
  rcases hAconn.isPreconnected.subset_or_subset hOo isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun y hy hy' => hy' (subset_closure hy))
      (fun y hy => by
        by_cases hyc : y ∈ closure O
        · left
          rw [closure_eq_self_union_frontier] at hyc
          rcases hyc with h | h
          · exact h
          · exact absurd (hfrA h) hy
        · right; exact hyc) with h | h
  · exact connectedComponentIn_subset _ _ (h hcA) ⟨t₀, rfl⟩
  · exact h (hOA hzO) (subset_closure hzO)

end TuriMath.JordanCurveTheorem.Aux
