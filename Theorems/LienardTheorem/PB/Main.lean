import Mathlib
import Theorems.LienardTheorem.PB.Statement
import Theorems.LienardTheorem.PB.Lemmas.Omega
import Theorems.LienardTheorem.PB.Lemmas.Conn
import Theorems.LienardTheorem.PB.Lemmas.Periodic

/-!
# Poincaré–Bendixson theorem: the proof (Euler, TuriMath/poincare-bendixson-theorem#1, #7)

Assembly of Lemmas 1–3 (flow theory, flow box and sections, Jordan monotonicity; all under
`Theorems/LienardTheorem/PB/Lemmas/`) and Lemma 4 (`Lemmas/Conn`, `Lemmas/Section`,
`Lemmas/Periodic`).

Outline, with `Ω = ω(x)`:
* `Ω` is connected (`isPreconnected_omegaLim`: a separating compact level set of the distance to a
  piece is crossed infinitely often, so it would contain a cluster point outside `Ω`).
* If some non-constant periodic full solution lies in `Ω`, then `Ω` is its orbit (open-and-closed in
  the connected `Ω`; openness uses the section lemma `Ω ∩ section ⊆ {one point}`).
* Otherwise, if all points of `Ω` are fixed, finiteness and connectedness give a single point.
* Otherwise through each regular point of `Ω` there is a full solution in `Ω`; a regular point in
  its ω- or α-limit would make it periodic, so both limits consist of fixed points, are connected
  and finite, hence single fixed points.
-/

namespace TuriMath.PoincareBendixson

open Set Filter
open TuriMath.PoincareBendixson.Lemmas

theorem main : A.Statement := by
  intro U F x hU hF hx hne hcomp hsub hfin
  set Ω := A.omegaLim x with hΩ
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).2.continuousWithinAt
  have hconn : IsPreconnected Ω := isPreconnected_omegaLim hxc hcomp
  by_cases hper : ∃ γ : ℝ → ℝ × ℝ, A.IsFullSolution F U γ ∧ (∀ t, γ t ∈ Ω) ∧
      (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ s t : ℝ, γ s ≠ γ t
  · -- a periodic orbit
    obtain ⟨γ, hγ, hγΩ, ⟨T, hT, hTp⟩, hnc⟩ := hper
    exact Or.inr (Or.inl ⟨γ, hγ, ⟨T, hT, hTp⟩, hnc,
      omegaLim_eq_range_of_periodic hU hF hx hcomp hsub hγ hγΩ hT hTp hnc⟩)
  by_cases hreg : ∀ q ∈ Ω, F q = 0
  · -- a fixed point
    obtain ⟨p, hp⟩ := eq_singleton_of_preconnected_finite hfin
      (fun q hq => ⟨hq, hreg q hq⟩) hne hconn
    exact Or.inl ⟨p, hreg p (hp ▸ rfl), hp⟩
  · -- connecting orbits
    refine Or.inr (Or.inr ⟨⟨hne, hconn⟩, {p | p ∈ Ω ∧ F p = 0},
      {γ | A.IsFullSolution F U γ ∧ (∀ t, γ t ∈ Ω) ∧
        ∃ e₁ ∈ {p | p ∈ Ω ∧ F p = 0}, ∃ e₂ ∈ {p | p ∈ Ω ∧ F p = 0},
          A.alphaLim γ = {e₁} ∧ A.omegaLim γ = {e₂}},
      hfin, fun e he => he.2, fun γ hγ => ⟨hγ.1, hγ.2.2⟩, ?_⟩)
    ext q
    constructor
    · intro hq
      by_cases hFq : F q = 0
      · exact Or.inl ⟨hq, hFq⟩
      · obtain ⟨γ, hγ0, hγ, hγΩ, -, -⟩ :=
          exists_full_solution_of_mem_omegaLim hU hF hx hcomp hsub hq
        refine Or.inr (mem_iUnion₂.2 ⟨γ, ⟨hγ, hγΩ, ?_⟩, ⟨0, hγ0⟩⟩)
        exact ends_of_no_periodic hU hF hx hcomp hsub hfin hper hγ hγΩ
    · rintro (⟨hq, -⟩ | hq)
      · exact hq
      · obtain ⟨γ, ⟨-, hγΩ, -⟩, t, rfl⟩ := mem_iUnion₂.1 hq
        exact hγΩ t

end TuriMath.PoincareBendixson
