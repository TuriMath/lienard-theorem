import Mathlib
import Theorems.LienardTheorem.PB.Statement

/-!
# Lemma 4, part 1: connectedness of compact ω-limit sets (TuriMath/poincare-bendixson-theorem#7)

If `y` is continuous on `[0, ∞)` and its ω-limit set is non-empty and compact, then it is connected.
(No boundedness of the orbit is needed: the separating set `{z | infDist z A = δ/2}` is compact.)
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology Metric
open TuriMath.PoincareBendixson.A

/-- Compact ω-limit sets of curves continuous on `[0,∞)` are preconnected. -/
theorem isPreconnected_omegaLim {y : ℝ → ℝ × ℝ} (hy : ContinuousOn y (Ici 0))
    (hc : IsCompact (omegaLim y)) : IsPreconnected (omegaLim y) := by
  set Ω := omegaLim y with hΩ
  intro u v hu hv hsub ⟨a, haΩ, hau⟩ ⟨b, hbΩ, hbv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : ∀ z ∈ Ω, z ∈ u → z ∉ v := fun z hz h1 h2 => by
    have : z ∈ Ω ∩ (u ∩ v) := ⟨hz, h1, h2⟩
    rw [hne] at this; exact this
  -- the two pieces
  set A := Ω ∩ u with hA
  set B := Ω ∩ v with hB
  have hAc : IsCompact A := by
    have : A = Ω ∩ vᶜ := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, hdisj z h1 h2⟩
      · rintro ⟨h1, h2⟩
        rcases hsub h1 with h | h
        · exact ⟨h1, h⟩
        · exact absurd h h2
    rw [this]; exact hc.inter_right hv.isClosed_compl
  have hBc : IsCompact B := by
    have : B = Ω ∩ uᶜ := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hdisj z h1 h h2⟩
      · rintro ⟨h1, h2⟩
        rcases hsub h1 with h | h
        · exact absurd h h2
        · exact ⟨h1, h⟩
    rw [this]; exact hc.inter_right hu.isClosed_compl
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2⟩ ⟨_, h3⟩; exact hdisj z h1 h2 h3
  obtain ⟨δ, hδ, hd⟩ := hAB.exists_thickenings hAc hBc.isClosed
  have hAne : A.Nonempty := ⟨a, haΩ, hau⟩
  have hBne : B.Nonempty := ⟨b, hbΩ, hbv⟩
  -- distance to `A`
  set f : ℝ × ℝ → ℝ := fun z => infDist z A with hf
  have hfc : Continuous f := continuous_infDist_pt A
  have hBf : ∀ z ∈ B, δ ≤ f z := by
    intro z hz
    have hz' : z ∉ thickening δ A := fun h =>
      (Set.disjoint_left.1 hd h) (mem_thickening_iff.2 ⟨z, hz, by simpa using hδ⟩)
    refine (Metric.le_infDist hAne).2 fun a ha => ?_
    by_contra hlt
    exact hz' (mem_thickening_iff.2 ⟨a, ha, not_le.1 hlt⟩)
  -- the separating compact set
  set C : Set (ℝ × ℝ) := {z | f z = δ / 2} with hC
  have hCc : IsCompact C := by
    have hcl : IsClosed C := isClosed_eq hfc continuous_const
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).1 hAc.isBounded
    refine Metric.isCompact_of_isClosed_isBounded hcl ((isBounded_iff_subset_closedBall a).2
      ⟨δ / 2 + R, fun z hz => ?_⟩)
    obtain ⟨a', ha', he⟩ := hAc.exists_infDist_eq_dist hAne z
    have h1 : dist z a' = δ / 2 := by rw [← he]; exact hz
    have h2 : dist a' a ≤ R := mem_closedBall.1 (hR ha')
    rw [mem_closedBall]
    calc dist z a ≤ dist z a' + dist a' a := dist_triangle _ _ _
      _ ≤ δ / 2 + R := by linarith
  -- `C` misses `Ω`
  have hCΩ : ∀ z ∈ C, z ∉ Ω := by
    intro z hz hzΩ
    rcases hsub hzΩ with h | h
    · have : f z = 0 := (Metric.infDist_zero_of_mem (⟨hzΩ, h⟩ : z ∈ A))
      have hz' : f z = δ / 2 := hz
      linarith
    · have := hBf z ⟨hzΩ, h⟩
      have hz' : f z = δ / 2 := hz
      linarith
  -- the orbit meets `C` arbitrarily late
  have hfreq : ∃ᶠ t in atTop, y t ∈ C := by
    rw [Filter.frequently_atTop]
    intro T
    have hcA := (mem_omegaLim_iff y a).1 haΩ
    have hcB := (mem_omegaLim_iff y b).1 hbΩ
    rw [mapClusterPt_iff_frequently] at hcA hcB
    have hA1 := hcA (ball a (δ / 4)) (ball_mem_nhds _ (by linarith))
    have hB1 := hcB (ball b (δ / 4)) (ball_mem_nhds _ (by linarith))
    rw [Filter.frequently_atTop] at hA1 hB1
    obtain ⟨t₁, ht₁, h₁⟩ := hA1 (max T 0)
    obtain ⟨t₂, ht₂, h₂⟩ := hB1 t₁
    have ht₁0 : 0 ≤ t₁ := (le_max_right T 0).trans ht₁
    have hf1 : f (y t₁) < δ / 2 := by
      have h1 : f (y t₁) ≤ dist (y t₁) a := Metric.infDist_le_dist_of_mem (⟨haΩ, hau⟩ : a ∈ A)
      have h2 : dist (y t₁) a < δ / 4 := mem_ball.1 h₁
      linarith
    have hf2 : δ / 2 < f (y t₂) := by
      have h1 : f b ≤ f (y t₂) + dist b (y t₂) := Metric.infDist_le_infDist_add_dist
      have h2 : dist (y t₂) b < δ / 4 := mem_ball.1 h₂
      have h3 := hBf b ⟨hbΩ, hbv⟩
      rw [dist_comm] at h1
      linarith
    have hcont : ContinuousOn (fun t => f (y t)) (Icc t₁ t₂) :=
      hfc.comp_continuousOn (hy.mono fun t ht => le_trans ht₁0 ht.1)
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc ht₂ hcont ⟨hf1.le, hf2.le⟩
    exact ⟨t, (le_max_left T 0).trans ht₁ |>.trans ht.1, hft⟩
  obtain ⟨p, hpC, hpcl⟩ := hCc.exists_mapClusterPt_of_frequently hfreq
  exact hCΩ p hpC ((mem_omegaLim_iff y p).2 hpcl)

/-- Same for the α-limit set of a curve continuous on `(-∞, 0]`. -/
theorem alphaLim_eq_omegaLim_neg (γ : ℝ → ℝ × ℝ) :
    alphaLim γ = omegaLim (fun t => γ (-t)) := by
  ext p
  rw [mem_alphaLim_iff, mem_omegaLim_iff, mapClusterPt_iff_frequently, mapClusterPt_iff_frequently]
  refine forall₂_congr fun s hs => ?_
  rw [Filter.frequently_atBot, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨b, hb, hs'⟩ := h (-N)
    exact ⟨-b, by linarith, by simpa using hs'⟩
  · intro h N
    obtain ⟨b, hb, hs'⟩ := h (-N)
    exact ⟨-b, by linarith, hs'⟩

/-- A non-empty subset of a finite set that is preconnected is a point. -/
theorem eq_singleton_of_preconnected_finite {s T : Set (ℝ × ℝ)} (hT : T.Finite) (hs : s ⊆ T)
    (hne : s.Nonempty) (hpc : IsPreconnected s) : ∃ p, s = {p} := by
  have hsub : s.Subsingleton :=
    (hT.subset hs).countable.isTotallyDisconnected s (subset_refl s) hpc
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hsub.eq_singleton_of_mem hp⟩

end TuriMath.PoincareBendixson.Lemmas
