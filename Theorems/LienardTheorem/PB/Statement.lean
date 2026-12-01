import Mathlib

/-!
# Poincaré–Bendixson theorem — statement A (Noether)

Source (TuriMath/poincare-bendixson-theorem#1, Wikipedia "Poincaré–Bendixson theorem",
after Teschl, *ODEs and Dynamical Systems*, Thm 7.16):

> Given a differentiable real dynamical system defined on an open subset of the plane, every
> non-empty compact ω-limit set of an orbit, which contains only finitely many fixed points,
> is either
> - a fixed point,
> - a periodic orbit, or
> - a connected set composed of a finite number of fixed points together with homoclinic and
>   heteroclinic orbits connecting these.

Choices:
* The plane is `ℝ × ℝ`. Every notion used (open, compact, connected, cluster point, `C¹`) is
  independent of the norm, so this is the usual plane `ℝ²`.
* "Differentiable dynamical system on `U`": `x' = F x` for `F : ℝ × ℝ → ℝ × ℝ` that is `C¹` on the
  open set `U` (issue note). Values of `F` off `U` are never used.
* No global flow: solutions are curves `ℝ → ℝ × ℝ` with a derivative condition on their time set.
* ω-limit / α-limit sets: Mathlib's `omegaLimit` along `atTop` / `atBot` of the single curve,
  i.e. the cluster points of `x t` as `t → +∞` / `t → -∞` (see `mem_omegaLim_iff`).
-/

namespace TuriMath.PoincareBendixson.A

open Filter Set

/-- ω-limit set of a curve: Mathlib's `omegaLimit` along `t → +∞` of the (one-point) orbit. -/
def omegaLim (x : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaLimit atTop (fun t (_ : Unit) => x t) {()}

/-- α-limit set of a curve: Mathlib's `omegaLimit` along `t → -∞`. -/
def alphaLim (x : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaLimit atBot (fun t (_ : Unit) => x t) {()}

/-- The ω-limit set is exactly the set of cluster points of `x t` as `t → +∞`. -/
theorem mem_omegaLim_iff (x : ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    p ∈ omegaLim x ↔ MapClusterPt p atTop x :=
  mem_omegaLimit_singleton_iff_mapClusterPt _ _ () p

/-- The α-limit set is exactly the set of cluster points of `x t` as `t → -∞`. -/
theorem mem_alphaLim_iff (x : ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    p ∈ alphaLim x ↔ MapClusterPt p atBot x :=
  mem_omegaLimit_singleton_iff_mapClusterPt _ _ () p

/-- `x` is a forward solution of `x' = F x` in `U`: defined for all `t ≥ 0`, stays in `U`, and
has derivative `F (x t)` there (one-sided at `t = 0`). -/
def IsForwardSolution (F : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (x : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → x t ∈ U ∧ HasDerivWithinAt x (F (x t)) (Ici 0) t

/-- `γ` is a full solution of `x' = F x` in `U`: defined for all `t ∈ ℝ`, stays in `U`, and
has derivative `F (γ t)` everywhere. -/
def IsFullSolution (F : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, γ t ∈ U ∧ HasDerivAt γ (F (γ t)) t

/-- **Poincaré–Bendixson theorem**, statement A.

Source → Lean:
* "differentiable real dynamical system on an open subset of the plane" →
  `U : Set (ℝ × ℝ)`, `IsOpen U`, `F : ℝ × ℝ → ℝ × ℝ`, `ContDiffOn ℝ 1 F U` (system `x' = F x`).
* "ω-limit set of an orbit" → `omegaLim x` for a forward solution `x` (`IsForwardSolution F U x`;
  the start point is `x 0 ∈ U`; existence for all `t ≥ 0` is assumed, per the issue note).
* "non-empty" → `(omegaLim x).Nonempty`; "compact" → `IsCompact (omegaLim x)`;
  (issue note) contained in the domain → `omegaLim x ⊆ U`.
* "contains only finitely many fixed points" → `{p ∈ omegaLim x | F p = 0}.Finite`
  (fixed point = zero of `F`).
* "is either … or … or …" → disjunction of three cases; at least one holds.
* "a fixed point" → `∃ p, F p = 0 ∧ omegaLim x = {p}`.
* "a periodic orbit" → `omegaLim x = range γ` for a full solution `γ` that is `T`-periodic for
  some `T > 0` and non-constant.
* "a connected set" → `IsConnected (omegaLim x)`;
  "composed of a finite number of fixed points" → finite `E` of zeros of `F`;
  "together with homoclinic and heteroclinic orbits connecting these" → a set `O` of full
  solutions, each with α-limit set `{e₁}` and ω-limit set `{e₂}` for some `e₁ e₂ ∈ E`
  (homoclinic if `e₁ = e₂`, heteroclinic otherwise);
  "composed of" → `omegaLim x = E ∪ ⋃ γ ∈ O, range γ`.
-/
def Statement : Prop :=
  ∀ (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ → ℝ × ℝ),
    IsOpen U →
    ContDiffOn ℝ 1 F U →
    IsForwardSolution F U x →
    (omegaLim x).Nonempty →
    IsCompact (omegaLim x) →
    omegaLim x ⊆ U →
    {p | p ∈ omegaLim x ∧ F p = 0}.Finite →
    -- a fixed point
    (∃ p : ℝ × ℝ, F p = 0 ∧ omegaLim x = {p}) ∨
    -- a periodic orbit
    (∃ γ : ℝ → ℝ × ℝ, IsFullSolution F U γ ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
      (∃ s t : ℝ, γ s ≠ γ t) ∧ omegaLim x = range γ) ∨
    -- finitely many fixed points joined by homoclinic / heteroclinic orbits
    (IsConnected (omegaLim x) ∧
      ∃ (E : Set (ℝ × ℝ)) (O : Set (ℝ → ℝ × ℝ)),
        E.Finite ∧ (∀ e ∈ E, F e = 0) ∧
        (∀ γ ∈ O, IsFullSolution F U γ ∧
          ∃ e₁ ∈ E, ∃ e₂ ∈ E, alphaLim γ = {e₁} ∧ omegaLim γ = {e₂}) ∧
        omegaLim x = E ∪ ⋃ γ ∈ O, range γ)

/-! ## Sanity section

The hypotheses can all hold at once: `U = univ`, `F = 0`, `x ≡ 0`. Then `omegaLim x = {0}`,
which is non-empty, compact, inside `U`, with one zero of `F`. -/

theorem omegaLim_const (c : ℝ × ℝ) : omegaLim (fun _ => c) = {c} := by
  ext p
  rw [mem_omegaLim_iff, mapClusterPt_iff_frequently, mem_singleton_iff]
  constructor
  · intro h
    by_contra hpc
    obtain ⟨n, hn, hcn⟩ : ∃ n ∈ nhds p, c ∉ n :=
      ⟨{c}ᶜ, isOpen_compl_singleton.mem_nhds hpc, by simp⟩
    exact hcn (h n hn).exists.choose_spec
  · rintro rfl n hn
    exact Frequently.of_forall fun _ => mem_of_mem_nhds hn

example :
    ∃ (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ → ℝ × ℝ),
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧ IsForwardSolution F U x ∧
      (omegaLim x).Nonempty ∧ IsCompact (omegaLim x) ∧ omegaLim x ⊆ U ∧
      {p | p ∈ omegaLim x ∧ F p = 0}.Finite := by
  refine ⟨univ, fun _ => 0, fun _ => 0, isOpen_univ, contDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact ⟨mem_univ _, hasDerivWithinAt_const _ _ _⟩
  · rw [omegaLim_const]; exact singleton_nonempty _
  · rw [omegaLim_const]; exact isCompact_singleton
  · exact subset_univ _
  · rw [omegaLim_const]
    exact (finite_singleton (0 : ℝ × ℝ)).subset fun p hp => hp.1

/-- The conclusion is not vacuous: in the example above, the first case ("a fixed point") holds. -/
example : ∃ p : ℝ × ℝ, (fun _ => (0 : ℝ × ℝ)) p = 0 ∧ omegaLim (fun _ => (0 : ℝ × ℝ)) = {p} :=
  ⟨0, rfl, omegaLim_const 0⟩

end TuriMath.PoincareBendixson.A
