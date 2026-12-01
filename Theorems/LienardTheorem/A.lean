import Mathlib

/-!
# Liénard's theorem — statement A (Noether)

Source (TuriMath/lienard-theorem#1, Wikipedia "Liénard equation"; Perko, *Differential Equations
and Dynamical Systems*, 3rd ed., §3.8, Thm 1):

> Let f and g be two continuously differentiable functions on ℝ, with f an even function and g an
> odd function. [...] We define F(x) := ∫₀ˣ f(ξ) dξ, x₁ := x, x₂ := dx/dt + F(x), then
> [ẋ₁, ẋ₂] = h(x₁, x₂) := [x₂ − F(x₁), −g(x₁)] is called a Liénard system.
>
> A Liénard system has a unique and stable limit cycle surrounding the origin if it satisfies the
> following additional properties:
> - g(x) > 0 for all x > 0;
> - lim_{x→∞} F(x) = ∞;
> - F(x) has exactly one positive root at some value p, where F(x) < 0 for 0 < x < p and F(x) > 0
>   and monotonic for x > p.

Choices:
* The phase plane is `ℝ × ℝ`; a state is `(x₁, x₂)`. Every notion used (open, bounded,
  neighbourhood, cluster point, connected component) is independent of the norm.
* The theorem is about the first-order Liénard system `ż = h z` (issue note), with `F` defined
  exactly as in the quote by an interval integral.
* No global flow is assumed (issue note): solutions are curves `ℝ → ℝ × ℝ` satisfying the ODE on
  their time set (`t ≥ 0`, `t ≤ 0`, or all of `ℝ`). Values outside that set are never used.
* ω- and α-limit sets: Mathlib's `omegaLimit` along `atTop` / `atBot` of the single curve, i.e. the
  cluster points of `x t` as `t → +∞` / `t → -∞` (`mem_omegaLim_iff`, `mem_alphaLim_iff`).
* "Limit cycle" (issue note): a non-constant periodic orbit `Γ` (the range of a periodic full
  solution) that is the ω-limit set or the α-limit set of a solution starting at a point not on `Γ`.
* "Stable" (issue note, Perko): some neighbourhood of `Γ` such that every solution starting in it
  has ω-limit set `Γ`. We also require that the forward solution from each such point exists for
  all `t ≥ 0`, so the condition cannot hold vacuously by blow-up.
* "Surrounding the origin" (issue note): the origin is not on `Γ` and its connected component in
  `ℝ² \ Γ` is bounded.
* "Monotonic for x > p": `MonotoneOn F (Ioi p)` (non-decreasing; issue note, not strict).
  No `F'(0) < 0` hypothesis (the quote has none).
-/

namespace TuriMath.LienardTheorem.A

open Filter Set Topology

/-- `F(x) := ∫₀ˣ f(ξ) dξ`. -/
noncomputable def bigF (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..x, f ξ

/-- The Liénard vector field `h(x₁, x₂) := (x₂ − F(x₁), −g(x₁))`. -/
noncomputable def h (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2 - bigF f z.1, -g z.1)

/-- ω-limit set of a curve: Mathlib's `omegaLimit` along `t → +∞` of the (one-point) orbit. -/
def omegaLim (x : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaLimit atTop (fun t (_ : Unit) => x t) {()}

/-- α-limit set of a curve: Mathlib's `omegaLimit` along `t → -∞`. -/
def alphaLim (x : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaLimit atBot (fun t (_ : Unit) => x t) {()}

theorem mem_omegaLim_iff (x : ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    q ∈ omegaLim x ↔ MapClusterPt q atTop x :=
  mem_omegaLimit_singleton_iff_mapClusterPt _ _ () q

theorem mem_alphaLim_iff (x : ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    q ∈ alphaLim x ↔ MapClusterPt q atBot x :=
  mem_omegaLimit_singleton_iff_mapClusterPt _ _ () q

/-- `x` solves `ż = V z` for all `t ≥ 0` (one-sided derivative at `t = 0`). -/
def IsForwardSolution (V : ℝ × ℝ → ℝ × ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (V (x t)) (Ici 0) t

/-- `x` solves `ż = V z` for all `t ≤ 0` (one-sided derivative at `t = 0`). -/
def IsBackwardSolution (V : ℝ × ℝ → ℝ × ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt x (V (x t)) (Iic 0) t

/-- `γ` solves `ż = V z` for all `t ∈ ℝ`. -/
def IsFullSolution (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (V (γ t)) t

/-- `Γ` is a non-constant periodic orbit of `ż = V z`. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, IsFullSolution V γ ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
    (∃ s t : ℝ, γ s ≠ γ t) ∧ Γ = range γ

/-- `Γ` is a limit cycle: a non-constant periodic orbit that is the ω-limit set or the α-limit set
of (a solution through) some point not on `Γ`. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V Γ ∧
    ((∃ x : ℝ → ℝ × ℝ, IsForwardSolution V x ∧ x 0 ∉ Γ ∧ omegaLim x = Γ) ∨
     (∃ x : ℝ → ℝ × ℝ, IsBackwardSolution V x ∧ x 0 ∉ Γ ∧ alphaLim x = Γ))

/-- `Γ` is stable (Perko): there is a neighbourhood `U` of `Γ` such that from every point of `U`
the forward solution exists for all `t ≥ 0`, and every forward solution starting in `U` has
ω-limit set `Γ`. -/
def IsStable (V : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ U ∈ 𝓝ˢ Γ, ∀ z ∈ U,
    (∃ x : ℝ → ℝ × ℝ, IsForwardSolution V x ∧ x 0 = z) ∧
    ∀ x : ℝ → ℝ × ℝ, IsForwardSolution V x → x 0 = z → omegaLim x = Γ

/-- `Γ` surrounds the origin: the origin is not on `Γ` and lies in a bounded component of
`ℝ² \ Γ`. -/
def SurroundsOrigin (Γ : Set (ℝ × ℝ)) : Prop :=
  (0 : ℝ × ℝ) ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ (0 : ℝ × ℝ))

/-- **Liénard's theorem**, statement A.

Source → Lean:
* "f and g continuously differentiable on ℝ" → `ContDiff ℝ 1 f`, `ContDiff ℝ 1 g`.
* "f an even function" → `Function.Even f`; "g an odd function" → `Function.Odd g`.
* "F(x) := ∫₀ˣ f(ξ) dξ" → `bigF f x = ∫ ξ in 0..x, f ξ`.
* "Liénard system [ẋ₁, ẋ₂] = h(x₁, x₂) := [x₂ − F(x₁), −g(x₁)]" → `h f g`, the system `ż = h f g z`.
* "g(x) > 0 for all x > 0" → `∀ x, 0 < x → 0 < g x`.
* "lim_{x→∞} F(x) = ∞" → `Tendsto (bigF f) atTop atTop`.
* "F has exactly one positive root at some value p" → `0 < p`, `bigF f p = 0`,
  `∀ x, 0 < x → bigF f x = 0 → x = p`.
* "F(x) < 0 for 0 < x < p" → `∀ x, 0 < x → x < p → bigF f x < 0`.
* "F(x) > 0 … for x > p" → `∀ x, p < x → 0 < bigF f x`.
* "F … monotonic for x > p" → `MonotoneOn (bigF f) (Ioi p)`.
* "has a limit cycle" → `∃ Γ, IsLimitCycle (h f g) Γ`; "unique" → every limit cycle equals `Γ`.
* "stable" → `IsStable (h f g) Γ`; "surrounding the origin" → `SurroundsOrigin Γ`.
-/
def Statement : Prop :=
  ∀ (f g : ℝ → ℝ),
    ContDiff ℝ 1 f → ContDiff ℝ 1 g →
    Function.Even f → Function.Odd g →
    (∀ x : ℝ, 0 < x → 0 < g x) →
    Tendsto (bigF f) atTop atTop →
    (∃ p : ℝ, 0 < p ∧ bigF f p = 0 ∧ (∀ x : ℝ, 0 < x → bigF f x = 0 → x = p) ∧
      (∀ x : ℝ, 0 < x → x < p → bigF f x < 0) ∧
      (∀ x : ℝ, p < x → 0 < bigF f x) ∧
      MonotoneOn (bigF f) (Ioi p)) →
    ∃ Γ : Set (ℝ × ℝ),
      IsLimitCycle (h f g) Γ ∧
      (∀ Γ' : Set (ℝ × ℝ), IsLimitCycle (h f g) Γ' → Γ' = Γ) ∧
      IsStable (h f g) Γ ∧
      SurroundsOrigin Γ

/-! ## Sanity section

All hypotheses hold at once for the Van der Pol equation: `f x = x² − 1` (even, `C¹`),
`g x = x` (odd, `C¹`, positive for `x > 0`). Then `F x = x³/3 − x`, with the single positive
root `p = √3`, negative on `(0, √3)`, positive and non-decreasing on `(√3, ∞)`, tending to `∞`. -/

theorem bigF_vdp (x : ℝ) : bigF (fun ξ => ξ ^ 2 - 1) x = x ^ 3 / 3 - x := by
  unfold bigF
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 2)
    intervalIntegrable_const, integral_pow, integral_one]
  ring

example :
    ∃ f g : ℝ → ℝ,
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ Function.Even f ∧ Function.Odd g ∧
      (∀ x : ℝ, 0 < x → 0 < g x) ∧
      Tendsto (bigF f) atTop atTop ∧
      (∃ p : ℝ, 0 < p ∧ bigF f p = 0 ∧ (∀ x : ℝ, 0 < x → bigF f x = 0 → x = p) ∧
        (∀ x : ℝ, 0 < x → x < p → bigF f x < 0) ∧
        (∀ x : ℝ, p < x → 0 < bigF f x) ∧
        MonotoneOn (bigF f) (Ioi p)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun ξ => ξ ^ 2 - 1, fun ξ => ξ, by fun_prop, by fun_prop,
    fun a => by ring, fun a => rfl, fun x hx => hx, ?_, Real.sqrt 3, hs0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show bigF (fun ξ => ξ ^ 2 - 1) = fun x => x ^ 3 / 3 - x from funext bigF_vdp]
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    simp only [id]
    nlinarith [sq_nonneg x]
  · rw [bigF_vdp]; nlinarith
  · intro x hx h0
    rw [bigF_vdp] at h0
    have hx2 : x ^ 2 = 3 := by
      have : x * (x ^ 2 - 3) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    nlinarith [mul_self_nonneg (x - Real.sqrt 3)]
  · intro x hx hxp
    rw [bigF_vdp]
    have : x ^ 2 < 3 := by nlinarith
    nlinarith
  · intro x hxp
    rw [bigF_vdp]
    have : 3 < x ^ 2 := by nlinarith
    nlinarith
  · intro a ha b _ hab
    simp only [bigF_vdp]
    have ha0 : 0 < a := hs0.trans (mem_Ioi.mp ha)
    have ha2 : 3 < a ^ 2 := by nlinarith [mem_Ioi.mp ha]
    have hq : 0 ≤ a ^ 2 + a * b + b ^ 2 - 3 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) hq]

end TuriMath.LienardTheorem.A
