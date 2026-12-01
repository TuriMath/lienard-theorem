import Mathlib

/-!
# Liénard's theorem — statement B (Gauss, blind formalizer)

Source: Wikipedia, "Liénard equation" (Definition / Liénard system / Liénard's theorem), as quoted on
TuriMath/lienard-theorem#1. Textbook: Perko, *Differential Equations and Dynamical Systems*, §3.8, Thm 1.

Elementary phrasing: points of the plane are pairs `(x₁, x₂) : ℝ × ℝ`, a trajectory is a pair of real
functions `u v : ℝ → ℝ` with pointwise derivatives, limits are written with explicit `ε`s, distances as
sums of squares, and "surrounding" via paths.

## Mapping of the source quote to the Lean
* "f and g continuously differentiable on ℝ"      ↦ `ContDiff ℝ 1 f`, `ContDiff ℝ 1 g`
* "f an even function"                           ↦ `∀ x, f (-x) = f x`
* "g an odd function"                            ↦ `∀ x, g (-x) = -g x`
* "F(x) := ∫₀ˣ f(ξ) dξ"                          ↦ `F x = ∫ ξ in (0:ℝ)..x, f ξ` (the `let F` below)
* "[ẋ₁, ẋ₂] = [x₂ − F(x₁), −g(x₁)]"               ↦ `IsSolOn F g u v I`: on `I`, `u' = v − F u`, `v' = −g u`
* "g(x) > 0 for all x > 0"                       ↦ `∀ x, 0 < x → 0 < g x`
* "lim_{x→∞} F(x) = ∞"                           ↦ `∀ M, ∃ X, ∀ x, X ≤ x → M ≤ F x`
* "exactly one positive root at some value p"    ↦ `0 < p ∧ F p = 0 ∧ ∀ q, 0 < q → F q = 0 → q = p`
* "F(x) < 0 for 0 < x < p"                       ↦ `∀ x, 0 < x → x < p → F x < 0`
* "F(x) > 0 … for x > p"                         ↦ `∀ x, p < x → 0 < F x`
* "… and monotonic for x > p" (non-decreasing)    ↦ `∀ x y, p < x → x ≤ y → F x ≤ F y`
* "limit cycle" (nonconstant periodic orbit that is
  the ω- or α-limit set of a point not on it)    ↦ `IsLimitCycle F g Γ`
* "unique"  (the system has exactly one)          ↦ `∀ Γ', IsLimitCycle F g Γ' → Γ' = Γ`
* "stable" (Perko: a neighbourhood of Γ whose
  solutions all have ω-limit set Γ)              ↦ `IsStable F g Γ` (a `δ`-neighbourhood; Γ is compact)
* "surrounding the origin" (origin in the bounded
  component of ℝ² ∖ Γ)                           ↦ `Surrounds Γ`: origin ∉ Γ and every path from the origin
                                                   that avoids Γ stays in a fixed disc

Solutions are never assumed to exist for all time: each notion quantifies over solutions on the time set
it needs (all `t` for a periodic orbit, `t ≥ 0` for ω-limits, `t ≤ 0` for α-limits).
-/

namespace TuriMath.LienardTheorem.B

/-- `(u, v)` solves the Liénard system `u' = v − F(u)`, `v' = −g(u)` at every time in `I`. -/
def IsSolOn (F g : ℝ → ℝ) (u v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt u (v t - F (u t)) t ∧ HasDerivAt v (-g (u t)) t

/-- Squared distance in the plane, written out. -/
def sqDist (P Q : ℝ × ℝ) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- `Γ` is a nonconstant periodic orbit: the image of an all-time solution that repeats with some
period `T > 0` and is not a single point. -/
def IsPeriodicOrbit (F g : ℝ → ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ u v : ℝ → ℝ, IsSolOn F g u v Set.univ ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, u (t + T) = u t ∧ v (t + T) = v t) ∧
    (∃ t₁ t₂ : ℝ, (u t₁, v t₁) ≠ (u t₂, v t₂)) ∧
    Γ = {P | ∃ t, P = (u t, v t)}

/-- The forward solution from `P` exists for all `t ≥ 0`, and its ω-limit set (points approached at
arbitrarily late times) is exactly `Γ`. -/
def OmegaLimitIs (F g : ℝ → ℝ) (P : ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ u v : ℝ → ℝ, (u 0, v 0) = P ∧ IsSolOn F g u v (Set.Ici 0) ∧
    ∀ Q : ℝ × ℝ, Q ∈ Γ ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, T ≤ t ∧ sqDist (u t, v t) Q < ε

/-- The backward solution from `P` exists for all `t ≤ 0`, and its α-limit set (points approached at
arbitrarily early times) is exactly `Γ`. -/
def AlphaLimitIs (F g : ℝ → ℝ) (P : ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ u v : ℝ → ℝ, (u 0, v 0) = P ∧ IsSolOn F g u v (Set.Iic 0) ∧
    ∀ Q : ℝ × ℝ, Q ∈ Γ ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, t ≤ T ∧ sqDist (u t, v t) Q < ε

/-- A limit cycle: a nonconstant periodic orbit that is the ω-limit or α-limit set of a point off it. -/
def IsLimitCycle (F g : ℝ → ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit F g Γ ∧ ∃ P, P ∉ Γ ∧ (OmegaLimitIs F g P Γ ∨ AlphaLimitIs F g P Γ)

/-- Stable (Perko): every solution starting close enough to `Γ` has ω-limit set `Γ`. -/
def IsStable (F g : ℝ → ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ δ > 0, ∀ P : ℝ × ℝ, (∃ Q ∈ Γ, sqDist P Q < δ) → OmegaLimitIs F g P Γ

/-- The origin lies in a bounded piece of the plane cut out by `Γ`: it is not on `Γ`, and every path
starting at the origin that never touches `Γ` ends inside one fixed disc. -/
def Surrounds (Γ : Set (ℝ × ℝ)) : Prop :=
  ((0 : ℝ), (0 : ℝ)) ∉ Γ ∧
    ∃ R : ℝ, ∀ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Set.Icc 0 1) → γ 0 = ((0 : ℝ), (0 : ℝ)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ Γ) → (γ 1).1 ^ 2 + (γ 1).2 ^ 2 ≤ R

/-- **Liénard's theorem.** -/
def Statement : Prop :=
  ∀ f g : ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
    (∀ x, f (-x) = f x) → (∀ x, g (-x) = -g x) →
    let F : ℝ → ℝ := fun x => ∫ ξ in (0 : ℝ)..x, f ξ
    (∀ x, 0 < x → 0 < g x) →
    (∀ M : ℝ, ∃ X : ℝ, ∀ x, X ≤ x → M ≤ F x) →
    (∃ p : ℝ, 0 < p ∧ F p = 0 ∧ (∀ q, 0 < q → F q = 0 → q = p) ∧
      (∀ x, 0 < x → x < p → F x < 0) ∧ (∀ x, p < x → 0 < F x) ∧
      (∀ x y, p < x → x ≤ y → F x ≤ F y)) →
    ∃ Γ : Set (ℝ × ℝ), IsLimitCycle F g Γ ∧ IsStable F g Γ ∧ Surrounds Γ ∧
      ∀ Γ' : Set (ℝ × ℝ), IsLimitCycle F g Γ' → Γ' = Γ

/-! ## Sanity section -/

/-- Van der Pol (μ = 1): `f x = x² − 1`, `g x = x`, so `F x = x³/3 − x`. -/
lemma vdp_F (x : ℝ) : (∫ ξ in (0 : ℝ)..x, (ξ ^ 2 - 1)) = x ^ 3 / 3 - x := by
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp [integral_pow]
  ring

/-- All hypotheses of `Statement` hold at once, for Van der Pol with `p = √3`. -/
example :
    let f : ℝ → ℝ := fun x => x ^ 2 - 1
    let g : ℝ → ℝ := fun x => x
    let F : ℝ → ℝ := fun x => ∫ ξ in (0 : ℝ)..x, f ξ
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ x, f (-x) = f x) ∧ (∀ x, g (-x) = -g x) ∧
    (∀ x, 0 < x → 0 < g x) ∧
    (∀ M : ℝ, ∃ X : ℝ, ∀ x, X ≤ x → M ≤ F x) ∧
    (∃ p : ℝ, 0 < p ∧ F p = 0 ∧ (∀ q, 0 < q → F q = 0 → q = p) ∧
      (∀ x, 0 < x → x < p → F x < 0) ∧ (∀ x, p < x → 0 < F x) ∧
      (∀ x y, p < x → x ≤ y → F x ≤ F y)) := by
  intro f g F
  have hF : ∀ x, F x = x ^ 3 / 3 - x := vdp_F
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  refine ⟨by fun_prop, contDiff_id, fun x => by simp [f], fun x => by simp [g],
    fun x hx => hx, ?_, Real.sqrt 3, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    refine ⟨max 3 (3 * |M|), fun x hx => ?_⟩
    rw [hF]
    have h2 : 3 ≤ x := le_trans (le_max_left _ _) hx
    have hM : 3 * |M| ≤ x := le_trans (le_max_right _ _) hx
    have h9 : 9 ≤ x ^ 2 := by nlinarith
    have : x ≤ x ^ 3 / 3 - x := by
      nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ x)]
    linarith [le_abs_self M]
  · rw [hF]; nlinarith
  · intro q hq h0
    rw [hF] at h0
    have : q ^ 2 = 3 := by nlinarith
    have hq' := Real.sqrt_sq hq.le
    rw [this] at hq'
    exact hq'.symm
  · intro x hx hxp
    rw [hF]
    have : x ^ 2 < 3 := by nlinarith
    nlinarith
  · intro x hx
    rw [hF]
    have : 3 < x ^ 2 := by nlinarith
    nlinarith
  · intro x y hx hxy
    rw [hF, hF]
    have : 3 < x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hxy)]

/-- Concrete numbers for Van der Pol: `F 1 = -2/3 < 0` (before the root), `F 2 = 2/3 > 0` (after). -/
example : (∫ ξ in (0 : ℝ)..1, (ξ ^ 2 - 1)) = -2 / 3 := by rw [vdp_F]; norm_num
example : (∫ ξ in (0 : ℝ)..2, (ξ ^ 2 - 1)) = 2 / 3 := by rw [vdp_F]; norm_num

/-- `IsPeriodicOrbit` is not vacuous: for `F = 0`, `g = id` (harmonic oscillator `u' = v`, `v' = -u`)
the unit circle, traced by `(cos t, -sin t)`, is a nonconstant periodic orbit. -/
example : IsPeriodicOrbit (fun _ => 0) (fun x => x)
    {P | ∃ t, P = (Real.cos t, -Real.sin t)} := by
  refine ⟨Real.cos, fun t => -Real.sin t, ?_, ⟨2 * Real.pi, by positivity, fun t => ?_⟩,
    ⟨0, Real.pi, ?_⟩, rfl⟩
  · intro t _
    exact ⟨by simpa using Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).fun_neg⟩
  · simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · norm_num

/-- `Surrounds` is not trivially true: the empty set does not surround the origin
(the straight path to `(x, 0)` reaches any distance). -/
example : ¬ Surrounds (∅ : Set (ℝ × ℝ)) := by
  rintro ⟨-, R, hR⟩
  have := hR (fun s => (s * (|R| + 1), 0)) (by fun_prop) (by simp) (fun _ _ => id)
  simp at this
  nlinarith [le_abs_self R, abs_nonneg R]

end TuriMath.LienardTheorem.B
