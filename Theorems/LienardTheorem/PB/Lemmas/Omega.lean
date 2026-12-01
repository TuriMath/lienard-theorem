import Mathlib
import Theorems.LienardTheorem.PB.Statement
import Theorems.LienardTheorem.PB.Lemmas.Sol
import Theorems.LienardTheorem.PB.Lemmas.ContDep
import Theorems.LienardTheorem.PB.Lemmas.Exist
import Theorems.LienardTheorem.PB.Lemmas.Global

/-!
# Lemma 1, part 5: ω-limit sets are invariant; full solutions through ω-points
(TuriMath/poincare-bendixson-theorem#4)

Setting of statement A: `F : ℝ × ℝ → ℝ × ℝ` is `C¹` on the open `U`, `x` is a forward solution.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology Metric
open TuriMath.PoincareBendixson.A

/-- A forward solution solves `x' = F x` on `[0, ∞)` in the sense of `IsSolOn`. -/
theorem IsForwardSolution.isSolOn {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ → ℝ × ℝ}
    (hx : IsForwardSolution F U x) : IsSolOn F x (Ici 0) :=
  fun t ht => (hx t ht).2

/-- **Invariance of the ω-limit set**: a solution on `[a,b]` inside `U` that passes through the
ω-limit set at one time stays in the ω-limit set. -/
theorem omegaLim_invariant {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ → ℝ × ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx : IsForwardSolution F U x)
    {y : ℝ → ℝ × ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hy : IsSolOn F y (Icc a b))
    (hyU : ∀ t ∈ Icc a b, y t ∈ U) (h0 : y t₀ ∈ omegaLim x) :
    ∀ t ∈ Icc a b, y t ∈ omegaLim x := by
  intro t ht
  rw [mem_omegaLim_iff, mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨δ, hδ, H⟩ := IsSolOn.continuous_dependence_at hU hF ht₀ hy hyU hε
  have h0' := (mem_omegaLim_iff _ _).1 h0
  rw [mapClusterPt_iff_frequently] at h0'
  have hfreq := h0' (ball (y t₀) δ) (ball_mem_nhds _ hδ)
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨τ, hτ, hτb⟩ := hfreq (max (t₀ - a) (N + t₀ - t))
  have hτ1 : t₀ - a ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : N + t₀ - t ≤ τ := (le_max_right _ _).trans hτ
  refine ⟨τ + t - t₀, by linarith, hεs ?_⟩
  -- the translated solution
  have hz : IsSolOn F (fun r => x (r - (t₀ - τ))) (Icc a b) := by
    have := (IsForwardSolution.isSolOn hx).shift (t₀ - τ)
    refine this.mono ?_
    intro r hr
    simp only [mem_preimage, mem_Ici]
    linarith [hr.1]
  have := H _ hz (by simpa using hτb) t ht
  have e : t - (t₀ - τ) = τ + t - t₀ := by ring
  simp only [e] at this
  rwa [mem_ball]

/-- If a curve lies in a closed set, so do its ω-limit and α-limit sets. -/
theorem omegaLim_subset_of_forall_mem {γ : ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (h : ∀ t, γ t ∈ K) : omegaLim γ ⊆ K ∧ alphaLim γ ⊆ K := by
  constructor
  · intro p hp
    rw [mem_omegaLim_iff, mapClusterPt_iff_frequently] at hp
    rw [← hK.closure_eq, mem_closure_iff_nhds]
    intro s hs
    obtain ⟨t, ht⟩ := (hp s hs).exists
    exact ⟨γ t, ht, h t⟩
  · intro p hp
    rw [mem_alphaLim_iff, mapClusterPt_iff_frequently] at hp
    rw [← hK.closure_eq, mem_closure_iff_nhds]
    intro s hs
    obtain ⟨t, ht⟩ := (hp s hs).exists
    exact ⟨γ t, ht, h t⟩

/-- **Full solutions through ω-points.** If the ω-limit set of a forward solution is compact and
contained in `U`, then through each of its points there is a full solution, lying entirely in the
ω-limit set (so its α- and ω-limit sets are contained in it too). -/
theorem exists_full_solution_of_mem_omegaLim {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {x : ℝ → ℝ × ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx : IsForwardSolution F U x)
    (hcomp : IsCompact (omegaLim x)) (hsub : omegaLim x ⊆ U) {q : ℝ × ℝ} (hq : q ∈ omegaLim x) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧ IsFullSolution F U γ ∧ (∀ t, γ t ∈ omegaLim x) ∧
      alphaLim γ ⊆ omegaLim x ∧ omegaLim γ ⊆ omegaLim x := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local_solution hU hF hcomp hsub
  have hlocΩ : ∀ p ∈ omegaLim x, ∃ y : ℝ → ℝ × ℝ, y 0 = p ∧ IsSolOn F y (Icc (-ε) ε) ∧
      ∀ t ∈ Icc (-ε) ε, y t ∈ omegaLim x := by
    intro p hp
    obtain ⟨y, hy0, hy, hyU⟩ := hloc p hp
    exact ⟨y, hy0, hy, omegaLim_invariant hU hF hx
      (t₀ := 0) ⟨by linarith, hε.le⟩ hy hyU (by rw [hy0]; exact hp)⟩
  have hF' : ContDiffOn ℝ 1 (fun z => -F z) U := hF.neg
  have hP : ∃ ε > 0, ∀ p ∈ omegaLim x, ∃ y : ℝ → ℝ × ℝ, y 0 = p ∧ IsSolOn F y (Icc 0 ε) ∧
      ∀ t ∈ Icc 0 ε, y t ∈ omegaLim x := by
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨y, hy0, hy, hyΩ⟩ := hlocΩ p hp
    exact ⟨y, hy0, hy.mono (Icc_subset_Icc_left (by linarith)),
      fun t ht => hyΩ t ⟨by linarith [ht.1], ht.2⟩⟩
  have hN : ∃ ε > 0, ∀ p ∈ omegaLim x, ∃ y : ℝ → ℝ × ℝ, y 0 = p ∧
      IsSolOn (fun z => -F z) y (Icc 0 ε) ∧ ∀ t ∈ Icc 0 ε, y t ∈ omegaLim x := by
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨y, hy0, hy, hyΩ⟩ := hlocΩ p hp
    have h1 := hy.neg
    rw [preimage_neg_Icc, neg_neg] at h1
    refine ⟨fun t => y (-t), by simpa using hy0,
      h1.mono (Icc_subset_Icc_left (by linarith)), fun t ht => hyΩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have uniq : ∀ (G : ℝ × ℝ → ℝ × ℝ), ContDiffOn ℝ 1 G U → ∀ (T : ℝ) (y z : ℝ → ℝ × ℝ),
      IsSolOn G y (Icc 0 T) → IsSolOn G z (Icc 0 T) → (∀ t ∈ Icc 0 T, y t ∈ omegaLim x) →
      y 0 = z 0 → EqOn y z (Icc 0 T) := by
    intro G hG T y z hy hz hyΩ h0
    by_cases hT : 0 ≤ T
    · exact (IsSolOn.eqOn_of_eq hU hG (t₀ := 0) ⟨le_rfl, hT⟩ hy
        (fun t ht => hsub (hyΩ t ht)) hz h0.symm).symm
    · intro t ht; exact absurd (ht.1.trans ht.2) hT
  obtain ⟨γ, hγ0, hγΩ, hγd⟩ := exists_full_global hP (uniq F hF) hN (uniq _ hF') hq
  have hcl := omegaLim_subset_of_forall_mem hcomp.isClosed hγΩ
  exact ⟨γ, hγ0, fun t => ⟨hsub (hγΩ t), hγd t⟩, hγΩ, hcl.2, hcl.1⟩

end TuriMath.PoincareBendixson.Lemmas
