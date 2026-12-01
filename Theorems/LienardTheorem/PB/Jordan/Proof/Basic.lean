import Mathlib

/-!
# General topology helpers (proof of the Jordan curve theorem)
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Metric

/-- The outside of a closed disc in `ℂ` is connected. -/
theorem isConnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsConnected (closedBall (0 : ℂ) R)ᶜ := by
  have hS : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  have hP := hS.prod (isConnected_Ioi (a := R))
  have : (closedBall (0 : ℂ) R)ᶜ = (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) '' (sphere 0 1 ×ˢ Ioi R) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_sphere_iff_norm, sub_zero, mem_Ioi, Prod.exists]
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
      refine ⟨z / ‖z‖, ‖z‖, ⟨?_, hz⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz0)]
      · rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hz0)]
    · rintro ⟨u, r, ⟨hu, hr⟩, rfl⟩
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hr
  rw [this]
  exact hP.image _ (by fun_prop)

/-- In a locally connected space, the frontier of a component of an open set misses the set. -/
theorem frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {F : Set X} (hF : IsOpen F) (x : X) :
    frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  intro y hy hyF
  have hO : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  have hO' : IsOpen (connectedComponentIn F y) := hF.connectedComponentIn
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ hO'
    (mem_connectedComponentIn hyF)
  have : connectedComponentIn F x = connectedComponentIn F y := by
    rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
  rw [hO.frontier_eq, this] at hy
  exact hy.2 (mem_connectedComponentIn hyF)

/-- Everything outside a disc containing `K` lies in one component of `Kᶜ`. -/
theorem compl_closedBall_subset_component {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hK : K ⊆ closedBall 0 R) {w : ℂ} (hw : R < ‖w‖) :
    (closedBall (0 : ℂ) R)ᶜ ⊆ connectedComponentIn Kᶜ w := by
  have hwm : w ∈ (closedBall (0 : ℂ) R)ᶜ := by simpa using hw
  exact (isConnected_compl_closedBall R hR).isPreconnected.subset_connectedComponentIn hwm
    (compl_subset_compl.2 hK)

end TuriMath.JordanCurveTheorem.Aux
