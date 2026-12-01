import Theorems.LienardTheorem.PB.Jordan.Proof.Log
import Theorems.LienardTheorem.PB.Jordan.Proof.Basic

/-!
# An arc does not separate the plane (proof of the Jordan curve theorem, part 3)

`arc_compl_isConnected`: the complement of an arc `α '' [0,1]` (`α` continuous and injective on
`[0,1]`) is connected. Proof (Borsuk): by Tietze the arc is a retract `r` of `ℂ`. If a point `z₀`
off the arc were not in the outer component, its component `O` would be bounded with frontier on
the arc, and `r` on `O`, the identity elsewhere, would be a map of the plane missing `z₀` that is
the identity on a large circle around `z₀`, contradicting `no_retraction`.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Metric

/-- An arc is a retract of the plane. -/
theorem exists_retraction_arc (α : ℝ → ℂ) (hα : ContinuousOn α (Icc 0 1))
    (hinj : InjOn α (Icc 0 1)) :
    ∃ r : ℂ → ℂ, Continuous r ∧ (∀ z, r z ∈ α '' Icc 0 1) ∧ ∀ z ∈ α '' Icc 0 1, r z = z := by
  set A := α '' Icc (0 : ℝ) 1
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hα
  let e : Icc (0 : ℝ) 1 ≃ A := Equiv.ofBijective (fun t => ⟨α t, mem_image_of_mem α t.2⟩)
    ⟨fun s t h => Subtype.ext (hinj s.2 t.2 (congrArg Subtype.val h)),
     fun ⟨a, t, ht, hta⟩ => ⟨⟨t, ht⟩, Subtype.ext hta⟩⟩
  have hec : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 hα).subtype_mk _
  let h := hec.homeoOfEquivCompactToT2 (f := e)
  let β : C(A, ℝ) := ⟨fun a => (h.symm a : ℝ), continuous_subtype_val.comp h.symm.continuous⟩
  obtain ⟨E, hEt, hEr⟩ := β.exists_restrict_eq_forall_mem_of_closed (t := Icc (0 : ℝ) 1)
    (fun a => (h.symm a).2) ⟨0, le_rfl, zero_le_one⟩ hAc.isClosed
  refine ⟨fun z => α (E z), hα.comp_continuous E.continuous hEt, fun z => ⟨E z, hEt z, rfl⟩, ?_⟩
  intro z hz
  have h1 : E z = (h.symm ⟨z, hz⟩ : ℝ) := by
    have := congrArg (fun F : C(A, ℝ) => F ⟨z, hz⟩) hEr
    simpa [β] using this
  show α (E z) = z
  rw [h1]
  have h2 : h (h.symm ⟨z, hz⟩) = ⟨z, hz⟩ := h.apply_symm_apply _
  exact congrArg Subtype.val h2

/-- **An arc does not separate the plane.** -/
theorem arc_compl_isConnected (α : ℝ → ℂ) (hα : ContinuousOn α (Icc 0 1))
    (hinj : InjOn α (Icc 0 1)) : IsConnected (α '' Icc 0 1)ᶜ := by
  set A := α '' Icc (0 : ℝ) 1
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hα
  obtain ⟨R₀, hR₀, hAR⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ A ⊆ closedBall 0 R₀ := by
    obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  set w : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hw : R₀ < ‖w‖ := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R₀ + 1)]
    linarith
  have hwA : w ∈ Aᶜ := fun hwA => by
    have := hAR hwA; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hout := compl_closedBall_subset_component hR₀ hAR hw
  -- every point off the arc is in the component of `w`
  suffices hall : Aᶜ ⊆ connectedComponentIn Aᶜ w by
    have heq : connectedComponentIn Aᶜ w = Aᶜ :=
      (connectedComponentIn_subset _ _).antisymm hall
    rw [← heq]
    exact isConnected_connectedComponentIn_iff.2 hwA
  intro z₀ hz₀
  by_contra hnot
  set O := connectedComponentIn Aᶜ z₀
  have hAo : IsOpen Aᶜ := hAc.isClosed.isOpen_compl
  have hOo : IsOpen O := hAo.connectedComponentIn
  have hz₀O : z₀ ∈ O := mem_connectedComponentIn hz₀
  -- `O` is inside the disc
  have hOB : O ⊆ closedBall 0 R₀ := by
    intro z hzO
    by_contra hzB
    have h1 := hout hzB
    have : O = connectedComponentIn Aᶜ w := by
      show connectedComponentIn Aᶜ z₀ = _
      rw [connectedComponentIn_eq hzO, ← connectedComponentIn_eq h1]
    exact hnot (this ▸ hz₀O)
  have hfr : frontier O ⊆ A := by
    have := frontier_connectedComponentIn_subset hAo z₀
    rwa [compl_compl] at this
  obtain ⟨r, hrc, hrA, hrid⟩ := exists_retraction_arc α hα hinj
  classical
  let g : ℂ → ℂ := O.piecewise r id
  have hgc : Continuous g :=
    Continuous.piecewise (fun a ha => hrid a (hfr ha)) hrc continuous_id
  have hgz : ∀ z, g z ≠ z₀ := by
    intro z
    by_cases hz : z ∈ O
    · simp only [g, piecewise_eq_of_mem _ _ _ hz]
      intro h; exact hz₀ (h ▸ hrA z)
    · simp only [g, piecewise_eq_of_notMem _ _ _ hz, id]
      rintro rfl; exact hz hz₀O
  have hz₀B : ‖z₀‖ ≤ R₀ := by simpa using hOB hz₀O
  refine no_retraction g hgc z₀ hgz (R := 2 * R₀ + 1) (by linarith) (fun z hz => ?_)
  have hzO : z ∉ O := by
    intro hzO
    have h1 : ‖z‖ ≤ R₀ := by simpa using hOB hzO
    have : ‖z - z₀‖ ≤ ‖z‖ + ‖z₀‖ := norm_sub_le _ _
    linarith
  simp only [g, piecewise_eq_of_notMem _ _ _ hzO, id]

end TuriMath.JordanCurveTheorem.Aux
