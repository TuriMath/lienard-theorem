import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.PB.Main

/-!
# Lemma 1 (Poincaré–Bendixson, periodic case)

The Poincaré–Bendixson development (C¹ flow theory, flow box, transversal sections, the Jordan curve
theorem, and the verified theorem `TuriMath.PoincareBendixson.main`) is ported from
`TuriMath/poincare-bendixson-theorem` under `Theorems/LienardTheorem/PB/`.

Here we derive the form needed for Liénard's theorem: a bounded forward orbit of a `C¹` planar
field `V` whose ω-limit set contains no equilibrium has a periodic orbit as ω-limit set.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma1

open TuriMath.LienardTheorem.A

theorem omegaLim_eq_PB (x : ℝ → ℝ × ℝ) :
    omegaLim x = TuriMath.PoincareBendixson.A.omegaLim x := rfl

theorem alphaLim_eq_PB (x : ℝ → ℝ × ℝ) :
    alphaLim x = TuriMath.PoincareBendixson.A.alphaLim x := rfl

/-- A bounded forward orbit has non-empty compact ω-limit set. -/
theorem omegaLim_nonempty_isCompact {x : ℝ → ℝ × ℝ} (hb : Bornology.IsBounded (x '' Ici 0)) :
    (omegaLim x).Nonempty ∧ IsCompact (omegaLim x) := by
  have hK : IsCompact (closure (x '' Ici 0)) := hb.isCompact_closure
  have hev : ∀ᶠ t in atTop, x t ∈ closure (x '' Ici 0) :=
    (eventually_ge_atTop 0).mono fun t ht => subset_closure ⟨t, ht, rfl⟩
  have hle : map x atTop ≤ 𝓟 (closure (x '' Ici 0)) := le_principal_iff.2 hev
  have hle0 : map x atTop ≤ 𝓟 (x '' Ici 0) :=
    le_principal_iff.2 ((eventually_ge_atTop 0).mono fun t ht => ⟨t, ht, rfl⟩)
  have hmem : ∀ p, MapClusterPt p atTop x → p ∈ closure (x '' Ici 0) := fun p hp =>
    mem_closure_iff_clusterPt.2 (ClusterPt.mono hp hle0)
  obtain ⟨p, -, hp⟩ := hK hle
  refine ⟨⟨p, (mem_omegaLim_iff x p).2 hp⟩, ?_⟩
  refine hK.of_isClosed_subset (isClosed_omegaLimit _ _ _) fun q hq => hmem q ((mem_omegaLim_iff x q).1 hq)

/-- **Poincaré–Bendixson, periodic case.** -/
theorem periodic_of_bounded_no_equilibria {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution V x) (hb : Bornology.IsBounded (x '' Ici 0))
    (hne : ∀ p ∈ omegaLim x, V p ≠ 0) :
    ∃ γ : ℝ → ℝ × ℝ, IsFullSolution V γ ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
      (∃ s t : ℝ, γ s ≠ γ t) ∧ omegaLim x = range γ := by
  obtain ⟨hn, hc⟩ := omegaLim_nonempty_isCompact hb
  have hPB := TuriMath.PoincareBendixson.main (univ) V x isOpen_univ hV.contDiffOn
    (fun t ht => ⟨mem_univ _, hx t ht⟩) hn hc (subset_univ _)
    (by
      have : {p | p ∈ omegaLim x ∧ V p = 0} = ∅ :=
        eq_empty_of_forall_notMem fun p hp => hne p hp.1 hp.2
      rw [show {p | p ∈ TuriMath.PoincareBendixson.A.omegaLim x ∧ V p = 0} = ∅ from this]
      exact finite_empty)
  rcases hPB with ⟨p, hp, hpe⟩ | ⟨γ, hγ, hT, hnc, hΩ⟩ | ⟨-, E, O, hE, hEz, hO, hΩ⟩
  · exact absurd hp (hne p (by rw [omegaLim_eq_PB, hpe]; rfl))
  · exact ⟨γ, fun t => (hγ t).2, hT, hnc, hΩ⟩
  · obtain ⟨q, hq⟩ := hn
    have hq' : q ∈ E ∪ ⋃ γ ∈ O, range γ := by rw [← hΩ]; exact hq
    rcases hq' with hqE | hqO
    · have hqΩ : q ∈ omegaLim x := hq
      exact absurd (hEz q hqE) (hne q hqΩ)
    · obtain ⟨γ, hγ, -⟩ := mem_iUnion₂.1 hqO
      obtain ⟨-, e₁, he₁, -⟩ := hO γ hγ
      have : e₁ ∈ omegaLim x := by
        change e₁ ∈ TuriMath.PoincareBendixson.A.omegaLim x
        rw [hΩ]; exact Or.inl he₁
      exact absurd (hEz e₁ he₁) (hne e₁ this)

end TuriMath.LienardTheorem.Lemma1
