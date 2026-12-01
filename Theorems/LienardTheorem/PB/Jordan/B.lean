import Mathlib

/-!
# Jordan curve theorem: statement B (Gauss)

Source (Wikipedia, "Jordan curve theorem", quoted in issue #1):
> every simple closed curve in the plane (known as a Jordan curve) divides the plane into two regions:
> the interior, bounded by the curve, and an unbounded exterior, containing all of the nearby and
> faraway exterior points. Every continuous path connecting a point of one region to a point of the
> other must intersect the curve somewhere.

Definition from the same page: a Jordan curve is the image `C` of an injective continuous map of a
circle into the plane, `φ : S¹ → ℝ²`.

## Mapping, source → Lean (one line each)
* "the plane" ↦ `ℝ × ℝ` with its product topology (= the usual topology of ℝ²); "bounded" is
  `Bornology.IsBounded` (the sup metric and the Euclidean metric have the same bounded sets).
* "a circle `S¹`" ↦ the real line taken modulo 1: a map `γ : ℝ → ℝ × ℝ` with `Function.Periodic γ 1`.
* "continuous map" ↦ `Continuous γ`.
* "injective (on the circle)" ↦ `Set.InjOn γ (Set.Ico 0 1)`: one full turn has no repeated point.
* "the image `C`" ↦ `Set.range γ`.
* "divides the plane into two regions" ↦ sets `U`, `V`, each open and connected (a region), disjoint,
  with `U ∪ V = Cᶜ`; and every connected subset of `Cᶜ` lies in `U` or in `V` (so `Cᶜ` has exactly
  these two connected components).
* "the interior, bounded by the curve" ↦ `Bornology.IsBounded U` and `frontier U = C`.
* "an unbounded exterior, containing all of the nearby … exterior points" ↦ `¬ Bornology.IsBounded V`
  and `frontier V = C` (the exterior comes right up to the curve).
* "Every continuous path connecting a point of one region to a point of the other must intersect the
  curve" ↦ any `f : ℝ → ℝ × ℝ` continuous on `[0, 1]` with one end in `U` and the other in `V`
  (either order) has some `t ∈ [0, 1]` with `f t ∈ C`.

Not weakened: arbitrary continuous curves (no polygonal / smooth assumption).
-/

namespace TuriMath.JordanCurveTheorem.B

/-- The Jordan curve theorem, stated for a curve given as a continuous 1-periodic map `ℝ → ℝ × ℝ`
that is injective on one period `[0, 1)`. `U` is the interior, `V` the exterior. -/
def Statement : Prop :=
  ∀ γ : ℝ → ℝ × ℝ, Continuous γ → Function.Periodic γ 1 → Set.InjOn γ (Set.Ico 0 1) →
    ∃ U V : Set (ℝ × ℝ),
      -- two regions that split the complement of the curve
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = (Set.range γ)ᶜ ∧
      -- … and they are the only pieces: no connected part of the complement straddles them
      (∀ W : Set (ℝ × ℝ), IsConnected W → W ⊆ (Set.range γ)ᶜ → W ⊆ U ∨ W ⊆ V) ∧
      -- interior bounded, exterior unbounded
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      -- the curve is the boundary of each
      frontier U = Set.range γ ∧ frontier V = Set.range γ ∧
      -- every path from one region to the other meets the curve
      (∀ f : ℝ → ℝ × ℝ, ContinuousOn f (Set.Icc 0 1) →
        ((f 0 ∈ U ∧ f 1 ∈ V) ∨ (f 0 ∈ V ∧ f 1 ∈ U)) →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.range γ)

/-! ## Sanity section

The hypotheses can all hold at once: the unit circle `t ↦ (cos 2πt, sin 2πt)`. For it, the
interior is `x² + y² < 1` and the exterior is `x² + y² > 1`: two different, non-empty sets, the
first bounded and the second not. -/

/-- The unit circle, run once per unit of time. -/
noncomputable def circ (t : ℝ) : ℝ × ℝ := (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))

theorem circ_continuous : Continuous circ := by
  unfold circ; fun_prop

theorem circ_periodic : Function.Periodic circ 1 := by
  intro t
  simp only [circ, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem circ_injOn : Set.InjOn circ (Set.Ico 0 1) := by
  intro s hs t ht h
  simp only [circ, Prod.mk.injEq] at h
  have hexp : Complex.exp (↑(2 * Real.pi * s) * Complex.I) =
      Complex.exp (↑(2 * Real.pi * t) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, h.1, h.2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : 2 * Real.pi * s = 2 * Real.pi * t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi : 0 < Real.pi := Real.pi_pos
  have hst : s = t + n := by
    have : 2 * Real.pi * (s - t - n) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : (-1 : ℝ) < n := by linarith [hs.1, hs.2, ht.1, ht.2]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simp [hst, hn0]

/-- The hypotheses of `Statement` are satisfiable (by the unit circle). -/
example : ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) :=
  ⟨circ, circ_continuous, circ_periodic, circ_injOn⟩

/-- The interior and exterior of the unit circle. -/
def inside : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
def outside : Set (ℝ × ℝ) := {p | 1 < p.1 ^ 2 + p.2 ^ 2}

theorem range_circ_sub : Set.range circ ⊆ {p | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  rintro _ ⟨t, rfl⟩
  simp [circ, Real.cos_sq_add_sin_sq]

/-- Interior and exterior are non-empty and different. -/
example : (0, 0) ∈ inside ∧ ((2 : ℝ), (0 : ℝ)) ∈ outside ∧ inside ≠ outside := by
  refine ⟨by simp [inside], by norm_num [outside], fun h => ?_⟩
  have : ((0 : ℝ), (0 : ℝ)) ∈ outside := h ▸ (by simp [inside])
  norm_num [outside] at this

/-- Interior and exterior are disjoint, and neither meets the curve. -/
example : Disjoint inside outside ∧ Disjoint inside (Set.range circ) ∧
    Disjoint outside (Set.range circ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro p h1 h2; simp only [inside, outside, Set.mem_ofPred_eq] at h1 h2
    linarith
  · rw [Set.disjoint_left]; intro p h1 h2
    have := range_circ_sub h2; simp only [inside, Set.mem_ofPred_eq] at h1 this; linarith
  · rw [Set.disjoint_left]; intro p h1 h2
    have := range_circ_sub h2; simp only [outside, Set.mem_ofPred_eq] at h1 this; linarith

/-- The interior of the unit circle is bounded. -/
example : Bornology.IsBounded inside := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨1, fun p hp => ?_⟩
  simp only [inside, Set.mem_ofPred_eq] at hp
  have h1 : |p.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p.2])
  have h2 : |p.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg p.1])
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_le h1 h2

/-- The exterior of the unit circle is unbounded. -/
example : ¬ Bornology.IsBounded outside := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hb
  have hmem : ((|R| + 2 : ℝ), (0 : ℝ)) ∈ outside := by
    simp only [outside, Set.mem_ofPred_eq]; nlinarith [abs_nonneg R]
  have := hR hmem
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at this
  have h := (le_max_left _ _).trans this
  rw [abs_of_nonneg (by positivity)] at h
  linarith [le_abs_self R]

/-! ### Concrete checks -/

/-- Start of the curve: at `t = 0` the unit circle is at `(1, 0)`; for `t = 1/4` it is at `(0, 1)`. -/
example : circ 0 = (1, 0) := by simp [circ]
example : circ (1 / 4) = (0, 1) := by
  simp only [circ, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]

/-- The straight path `t ↦ (2t, 0)` from the inside point `(0, 0)` to the outside point `(2, 0)`
meets the unit circle at `t = 1/2`, at `(1, 0) = circ 0`, as the last clause predicts. -/
example : ∃ t ∈ Set.Icc (0 : ℝ) 1, (2 * t, (0 : ℝ)) ∈ Set.range circ :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 0, by simp [circ]⟩

/-- A constant "curve" is excluded by injectivity: the hypotheses really ask for a simple curve. -/
example : ¬ Set.InjOn (fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) (Set.Ico 0 1) := by
  intro h
  have := h (⟨le_refl 0, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ico 0 1) rfl
  norm_num at this

/-- The figure-eight-like non-simple traversal `t ↦ circ (2t)` (the circle run twice) is excluded. -/
example : ¬ Set.InjOn (fun t => circ (2 * t)) (Set.Ico 0 1) := by
  intro h
  have := h (⟨le_refl 0, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ico 0 1)
    (by simp only; rw [show (2 : ℝ) * (1 / 2) = 0 + 1 by norm_num, circ_periodic]; simp)
  norm_num at this

end TuriMath.JordanCurveTheorem.B
