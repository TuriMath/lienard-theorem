import Mathlib

/-!
# Continuous logarithms (proof of the Jordan curve theorem, part 1)

* `exists_log`: a continuous non-vanishing `h : E → ℂ` on a real normed space has a continuous
  logarithm (lifting through the covering `exp : ℂ → ℂ \ {0}`; `E` is simply connected).
* `eq_of_exp_eq`: two continuous logarithms of the same function on `[0,1]` that agree at one point
  agree everywhere.
* `no_retraction`: there is no continuous `h : ℂ → ℂ` avoiding `z₀` that is the identity on a
  circle around `z₀`.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Complex Set Real

theorem exists_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → ℂ)
    (hc : Continuous h) (h0 : ∀ x, h x ≠ 0) :
    ∃ L : E → ℂ, Continuous L ∧ ∀ x, exp (L x) = h x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨h, hc⟩ (a₀ := 0) (e₀ := log (h 0)) (exp_log (h0 0)) (fun x => h0 x)
  exact ⟨F, F.continuous, fun x => congrFun hF x⟩

/-- On a preconnected set, a continuous function with values in `2πiℤ`-translates is constant. -/
theorem eq_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {F G : X → ℂ}
    (hF : Continuous F) (hG : Continuous G) (h : ∀ x, exp (F x) = exp (G x)) (x₀ x : X)
    (h₀ : F x₀ = G x₀) : F x = G x := by
  have hk : ∀ x, ∃ n : ℤ, F x = G x + n * (2 * π * I) := fun x =>
    Complex.exp_eq_exp_iff_exists_int.1 (h x)
  choose n hn using hk
  have hn' : ∀ x, ((n x : ℂ)) = (F x - G x) / (2 * π * I) := by
    intro x
    rw [hn x]; field_simp [Real.pi_ne_zero, I_ne_zero]; ring
  have hcont : Continuous fun x => ((n x : ℤ) : ℂ) := by
    simp_rw [hn']; fun_prop
  have hcn : Continuous n := by
    have : Continuous fun x => (((n x : ℤ) : ℂ)).re := Complex.continuous_re.comp hcont
    simp only [Complex.intCast_re] at this
    exact Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 this
  have hconst : n x = n x₀ :=
    IsPreconnected.constant isPreconnected_univ hcn.continuousOn (mem_univ x) (mem_univ x₀)
  have h0 : n x₀ = 0 := by
    have := hn x₀
    rw [h₀] at this
    have h2 : (n x₀ : ℂ) * (2 * π * I) = 0 := by linear_combination -this
    have : (n x₀ : ℂ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exfalso; simp [Real.pi_ne_zero, I_ne_zero] at h
    exact_mod_cast this
  rw [hn x, hconst, h0]; simp

/-- **No retraction.** No continuous map of the plane that misses `z₀` is the identity on a
circle around `z₀`. -/
theorem no_retraction (h : ℂ → ℂ) (hc : Continuous h) (z₀ : ℂ) (hz : ∀ z, h z ≠ z₀) {R : ℝ}
    (hR : 0 < R) (hid : ∀ z, ‖z - z₀‖ = R → h z = z) : False := by
  obtain ⟨L, hLc, hL⟩ := exists_log (fun z => h z - z₀) (by fun_prop)
    (fun z => sub_ne_zero.2 (hz z))
  let e : unitInterval → ℂ := fun t => z₀ + R * exp (2 * π * I * (t : ℝ))
  have he : ∀ t, h (e t) - z₀ = R * exp (2 * π * I * (t : ℝ)) := by
    intro t
    rw [hid (e t)]
    · simp [e]
    · simp only [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
      rw [show 2 * (π : ℂ) * I * ((t : ℝ) : ℂ) = ((2 * π * (t : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have key := eq_of_exp_eq (F := fun t => L (e t))
    (G := fun t => L (e 0) + 2 * π * I * ((t : ℝ) : ℂ))
    (hLc.comp (by fun_prop)) (by fun_prop)
    (by
      intro t
      rw [hL, Complex.exp_add, hL, he, he]
      simp)
    0 1 (by simp)
  simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one] at key
  have h1 : e 1 = e 0 := by
    simp only [e, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero,
      mul_one, mul_zero, Complex.exp_zero]
    rw [Complex.exp_eq_one_iff.2 ⟨1, by simp⟩, mul_one]
  rw [h1] at key
  have : (2 * π * I : ℂ) = 0 := by linear_combination -key
  simp [Real.pi_ne_zero, I_ne_zero] at this

end TuriMath.JordanCurveTheorem.Aux
