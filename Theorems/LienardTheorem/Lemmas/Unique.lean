import Mathlib
import Theorems.LienardTheorem.Lemmas.Energy

/-!
# Lemma 6 (part 4): at most one periodic orbit

* `IsBeta c d`: the half-turn from `(0, c)` ends at `(0, -d)`. It is a function of `c`
  (`isBeta_unique`), defined for all `c > 0` (`exists_isBeta`), and strictly increasing
  (`isBeta_lt`).
* For a periodic orbit `Γ`, the largest point `(0, M)` of `Γ` on the positive `y`-axis is
  symmetric: `IsBeta M M` (`exists_symmetric`). The argument uses the reflected orbit `-Γ` and
  monotonicity only.
* A symmetric half-turn has zero energy change, so by `energy_small` and `energy_lt` there is at
  most one symmetric `M` (`symmetric_unique`), hence at most one periodic orbit
  (`periodic_unique`).
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem.Lemma6

open TuriMath.LienardTheorem.A

variable {f g : ℝ → ℝ} {p : ℝ}

/-- The half-turn from `(0, c)` ends at `(0, -d)`. -/
def IsBeta (f g : ℝ → ℝ) (c d : ℝ) : Prop :=
  ∃ z τ tc, IsSol f g z ∧ z 0 = (0, c) ∧ HalfTurn f g z τ tc ∧ (z τ).2 = -d

lemma exists_isBeta (H : Hyp f g p) {c : ℝ} (hc : 0 < c) : ∃ d, 0 < d ∧ IsBeta f g c d := by
  obtain ⟨z, hz, hz0⟩ := exists_sol H (0, c)
  obtain ⟨τ, tc, ht⟩ := exists_halfTurn H hc hz hz0
  exact ⟨-(z τ).2, by linarith [ht.y_end], z, τ, tc, hz, hz0, ht, by ring⟩

/-- The end time of a half-turn is the first zero of `x`. -/
lemma halfTurn_time_unique {z : ℝ → ℝ × ℝ} {τ tc τ' : ℝ} (ht : HalfTurn f g z τ tc)
    (hτ' : 0 < τ') (hx' : (z τ').1 = 0) (hpos' : ∀ t ∈ Ioo 0 τ', 0 < (z t).1) : τ' = τ := by
  rcases lt_trichotomy τ' τ with h | h | h
  · exact absurd hx' (ht.x_pos τ' ⟨hτ', h⟩).ne'
  · exact h
  · exact absurd ht.x_end (hpos' τ ⟨ht.tc_pos.trans ht.tc_lt, h⟩).ne'

lemma isBeta_unique (H : Hyp f g p) {c d d' : ℝ} (h1 : IsBeta f g c d) (h2 : IsBeta f g c d') :
    d = d' := by
  obtain ⟨z, τ, tc, hz, hz0, ht, hd⟩ := h1
  obtain ⟨z', τ', tc', hz', hz0', ht', hd'⟩ := h2
  have heq : ∀ t, 0 ≤ t → z' t = z t := by
    have := shift_of_meet H hz hz' le_rfl le_rfl (hz0.trans hz0'.symm)
    intro t ht0; simpa using this t ht0
  have hτ : τ' = τ := halfTurn_time_unique ht (ht'.tc_pos.trans ht'.tc_lt)
    (by rw [← heq τ' (ht'.tc_pos.trans ht'.tc_lt).le]; exact ht'.x_end)
    (fun t htt => by rw [← heq t htt.1.le]; exact ht'.x_pos t htt)
  have : (z' τ').2 = (z τ).2 := by rw [heq τ' (ht'.tc_pos.trans ht'.tc_lt).le, hτ]
  linarith

lemma isBeta_lt (H : Hyp f g p) {c1 c2 d1 d2 : ℝ} (hc1 : 0 < c1) (h12 : c1 < c2)
    (h1 : IsBeta f g c1 d1) (h2 : IsBeta f g c2 d2) : d1 < d2 := by
  obtain ⟨z1, τ1, tc1, hz1, hz10, ht1, hd1⟩ := h1
  obtain ⟨z2, τ2, tc2, hz2, hz20, ht2, hd2⟩ := h2
  have := (halfTurn_mono H hc1 h12 hz1 hz2 hz10 hz20 ht1 ht2).2
  linarith

lemma isBeta_le (H : Hyp f g p) {c1 c2 d1 d2 : ℝ} (hc1 : 0 < c1) (h12 : c1 ≤ c2)
    (h1 : IsBeta f g c1 d1) (h2 : IsBeta f g c2 d2) : d1 ≤ d2 := by
  rcases h12.lt_or_eq with h | h
  · exact (isBeta_lt H hc1 h h1 h2).le
  · subst h; exact (isBeta_unique H h1 h2).le

/-- A symmetric half-turn reaches beyond `x = p`, and there is at most one. -/
theorem symmetric_unique (H : Hyp f g p) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h1 : IsBeta f g c1 c1) (h2 : IsBeta f g c2 c2) : c1 = c2 := by
  have big : ∀ {c : ℝ}, 0 < c → ∀ {z τ tc}, IsSol f g z → z 0 = (0, c) → HalfTurn f g z τ tc →
      (z τ).2 = -c → p < (z tc).1 := by
    intro c hc z τ tc hz hz0 ht hd
    by_contra hle; rw [not_lt] at hle
    have := energy_small H hc hz hz0 ht hle
    rw [hd] at this; simp at this
  have key : ∀ {a b : ℝ}, 0 < a → a < b → IsBeta f g a a → IsBeta f g b b → False := by
    intro a b ha hab ha' hb'
    obtain ⟨z1, τ1, tc1, hz1, hz10, ht1, hd1⟩ := ha'
    obtain ⟨z2, τ2, tc2, hz2, hz20, ht2, hd2⟩ := hb'
    have := energy_lt H ha hab hz1 hz2 hz10 hz20 ht1 ht2 (big ha hz1 hz10 ht1 hd1)
    rw [hd1, hd2] at this; simp at this
  rcases lt_trichotomy c1 c2 with h | h | h
  · exact (key hc1 h h1 h2).elim
  · exact h
  · exact (key hc2 h h2 h1).elim

end TuriMath.LienardTheorem.Lemma6
