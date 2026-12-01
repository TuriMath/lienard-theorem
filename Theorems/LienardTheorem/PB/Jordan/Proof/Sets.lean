import Theorems.LienardTheorem.PB.Jordan.Proof.Crossing

/-!
# Set-level tools for the main argument (proof of the Jordan curve theorem)

* `crossing_sets`: the crossing lemma for sets joined by paths.
* `vs x b a`: the vertical segment `{x + iy | b ≤ y ≤ a}`.
-/

namespace TuriMath.JordanCurveTheorem.Aux

open Set Complex

/-- Crossing lemma for joined sets: `P` joins the left edge to the right edge and keeps
`|Im| ≤ 2`; `Q` joins the top edge to the bottom edge and keeps `|Re| ≤ 1`. Then they meet. -/
theorem crossing_sets {P Q : Set ℂ} {p₁ p₂ q₁ q₂ : ℂ} (hP : JoinedIn P p₁ p₂)
    (hQ : JoinedIn Q q₁ q₂) (hp₁ : p₁.re = -1) (hp₂ : p₂.re = 1) (hq₁ : 2 ≤ q₁.im)
    (hq₂ : q₂.im ≤ -2) (hPim : ∀ z ∈ P, |z.im| ≤ 2) (hQre : ∀ z ∈ Q, |z.re| ≤ 1) :
    (P ∩ Q).Nonempty := by
  let γ := hP.somePath
  let δ := hQ.somePath
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ.extend s ∈ P := fun s hs => by
    rw [Path.extend_apply _ hs]; exact hP.somePath_mem _
  have hδ : ∀ s ∈ Icc (0 : ℝ) 1, δ.extend s ∈ Q := fun s hs => by
    rw [Path.extend_apply _ hs]; exact hQ.somePath_mem _
  obtain ⟨s, hs, t, ht, hst⟩ := crossing (fun s => γ.extend s) (fun t => δ.extend t)
    γ.continuous_extend.continuousOn δ.continuous_extend.continuousOn
    (fun t ht => by
      simp only [Path.extend_zero, hp₁]; linarith [(abs_le.1 (hQre _ (hδ t ht))).1])
    (fun t ht => by
      simp only [Path.extend_one, hp₂]; linarith [(abs_le.1 (hQre _ (hδ t ht))).2])
    (fun s hs => by
      simp only [Path.extend_zero]; linarith [(abs_le.1 (hPim _ (hγ s hs))).2])
    (fun s hs => by
      simp only [Path.extend_one]; linarith [(abs_le.1 (hPim _ (hγ s hs))).1])
  exact ⟨_, hγ s hs, hst ▸ hδ t ht⟩

/-- The vertical set `{x + iy | y ∈ S}`. -/
def vset (x : ℝ) (S : Set ℝ) : Set ℂ := (fun y : ℝ => (x : ℂ) + y * I) '' S

lemma mem_vset {x : ℝ} {S : Set ℝ} {z : ℂ} : z ∈ vset x S ↔ z.re = x ∧ z.im ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp [hy]
  · rintro ⟨h1, h2⟩
    refine ⟨z.im, h2, ?_⟩
    apply Complex.ext <;> simp [h1]

lemma isPreconnected_vset {x : ℝ} {S : Set ℝ} (hS : IsPreconnected S) :
    IsPreconnected (vset x S) := hS.image _ (by fun_prop)

lemma vset_mem_self (x y : ℝ) {S : Set ℝ} (hy : y ∈ S) : (x : ℂ) + y * I ∈ vset x S :=
  ⟨y, hy, rfl⟩

/-- The vertical segment `{x + iy | b ≤ y ≤ a}`. -/
def vs (x b a : ℝ) : Set ℂ := vset x (Icc b a)

lemma mem_vs {x b a : ℝ} {z : ℂ} : z ∈ vs x b a ↔ z.re = x ∧ b ≤ z.im ∧ z.im ≤ a := by
  rw [vs, mem_vset, mem_Icc]

lemma isCompact_vs (x b a : ℝ) : IsCompact (vs x b a) :=
  isCompact_Icc.image (by fun_prop)

lemma joinedIn_vs {x b a : ℝ} (hba : b ≤ a) :
    JoinedIn (vs x b a) ((x : ℂ) + a * I) ((x : ℂ) + b * I) :=
  (((convex_Icc b a).isPathConnected (nonempty_Icc.2 hba)).image
    (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop)).joinedIn
    _ ⟨a, ⟨hba, le_rfl⟩, rfl⟩ _ ⟨b, ⟨le_rfl, hba⟩, rfl⟩

lemma joinedIn_segment (x y : ℂ) : JoinedIn (segment ℝ x y) x y :=
  ((convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩).joinedIn _
    (left_mem_segment ℝ x y) _ (right_mem_segment ℝ x y)

lemma re_im_eq (z : ℂ) : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm

/-- A point is determined by its real part and imaginary part. -/
lemma eq_of_re_im {z w : ℂ} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := Complex.ext h1 h2

end TuriMath.JordanCurveTheorem.Aux
