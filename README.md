# Liénard's theorem

Let `f` and `g` be `C¹` functions on `ℝ`, `f` even and `g` odd, and `F(x) = ∫₀ˣ f`. The Liénard system `ẋ₁ = x₂ − F(x₁)`, `ẋ₂ = −g(x₁)` has a unique and stable limit cycle surrounding the origin if `g(x) > 0` for `x > 0`, `F(x) → ∞` as `x → ∞`, and `F` has exactly one positive root `p`, with `F < 0` on `(0, p)` and `F > 0` and monotone on `(p, ∞)`. In Lean, "limit cycle", "stable" and "surrounds the origin" are defined in `A.lean`; no global flow is assumed, solutions are curves `ℝ → ℝ × ℝ`.

**Source:** Wikipedia, "Liénard equation"; Perko, *Differential Equations and Dynamical Systems*, 3rd ed., §3.8, Thm 1.
**Status:** verified, Tier 3.

## What is checked

`Theorems/LienardTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

The work was split into seven lemma issues.

- **Existence** uses our own port of Poincaré–Bendixson (with our Jordan curve theorem). Orbits are bounded by a modified Lyapunov function. The origin is repelling without `F'(0) < 0`, using `V = G + y²/2` in the strip `|x| < p`.
- **Surrounding the origin** is a winding-number argument: the argument of the orbit crosses the `y`-axis only clockwise.
- **Uniqueness** uses the half-turn map from the positive `y`-axis, monotone by graph comparison (continuous inverses, the intermediate value theorem and non-crossing of orbits). The change in energy is compared by integrating the inner arcs over `x` and the outer arc over `y` as `−∫F dy`, which needs `F` non-decreasing beyond `p` only (strictness comes from the longer `y`-range of the outer arc). Each periodic orbit is symmetric at its highest axis point, so there is at most one.
- **Stability** is then global: every orbit off the origin tends to the cycle.

Main Mathlib lemmas: `ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`, `ODE_solution_unique_of_mem_Icc_right`, `intervalIntegral.integral_comp_mul_deriv'`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.intervalIntegral_pos_of_pos_on`, `strictMonoOn_of_deriv_pos`, `IsPreconnected.intermediate_value₂`, `Complex.isCoveringMapOn_exp`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
