import Mathlib

/-!
# Jordan curve theorem: statement A (Noether)

Source (Wikipedia, "Jordan curve theorem", quoted in TuriMath/jordan-curve-theorem#1):

> every simple closed curve in the plane (known as a Jordan curve) divides the plane into two regions:
> the interior, bounded by the curve, and an unbounded exterior, containing all of the nearby and
> faraway exterior points. Every continuous path connecting a point of one region to a point of the
> other must intersect the curve somewhere.

Definition from the same page: a Jordan curve is the image `C` of an injective continuous map of a
circle into the plane, `φ : S¹ → ℝ²`.
-/

namespace TuriMath.JordanCurveTheorem.A

/-- The plane `ℝ²`, with its usual (Euclidean) topology and metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The conclusion of the Jordan curve theorem for a set `C ⊆ ℝ²` (the curve).

Mapping from the source to the Lean, one line each:
* "divides the plane into two regions": `U` and `V` are connected components of the complement
  `Cᶜ` (each is `connectedComponentIn Cᶜ p` for a point `p` off the curve), and every point off the
  curve lies in `U ∪ V`; so the complement has these two components and no other.
* "the interior, bounded by the curve": `U` is bounded (`Bornology.IsBounded U`) and its boundary is
  the curve (`frontier U = C`). "Bounded by the curve" says both: it is enclosed, and the curve is
  what bounds it.
* "an unbounded exterior": `¬ Bornology.IsBounded V`.
* "containing all of the nearby ... exterior points": every point of the curve has points of `V`
  arbitrarily near it, and `V` reaches no further than the curve; stated as `frontier V = C`.
  ("Faraway" points: `V` is unbounded and, with `U` bounded, contains every point far enough out.)
* Bounded vs unbounded forces `U ≠ V`, so there are exactly two components (`two_regions` below).
* "Every continuous path connecting a point of one region to a point of the other must intersect
  the curve somewhere": for every `a` in one region, `b` in the other, and every continuous path
  `γ : Path a b` (Mathlib's continuous map `[0,1] → Plane` from `a` to `b`), some `γ t` lies in `C`.
  Both directions are stated, to match "one region ... the other" literally.
-/
def Conclusion (C : Set Plane) : Prop :=
  ∃ U V : Set Plane,
    (∃ x ∈ Cᶜ, U = connectedComponentIn Cᶜ x) ∧
    (∃ y ∈ Cᶜ, V = connectedComponentIn Cᶜ y) ∧
    Cᶜ ⊆ U ∪ V ∧
    Bornology.IsBounded U ∧ frontier U = C ∧
    ¬ Bornology.IsBounded V ∧ frontier V = C ∧
    (∀ a ∈ U, ∀ b ∈ V, ∀ γ : Path a b, ∃ t, γ t ∈ C) ∧
    (∀ a ∈ V, ∀ b ∈ U, ∀ γ : Path a b, ∃ t, γ t ∈ C)

/-- **Jordan curve theorem.**

* "simple closed curve in the plane (a Jordan curve)" / "image `C` of an injective continuous map
  `φ : S¹ → ℝ²`": `φ : Circle → Plane` with `Continuous φ` and `Function.Injective φ`; the curve is
  `Set.range φ`. `Circle` is Mathlib's unit circle `S¹` (in `ℂ`); `Plane` is
  `EuclideanSpace ℝ (Fin 2)`, i.e. `ℝ²` with its usual topology. No polygonal or smooth restriction.
* "every ... divides the plane into two regions ...": `Conclusion (Set.range φ)`, mapped line by
  line above.
-/
def Statement : Prop :=
  ∀ φ : Circle → Plane, Continuous φ → Function.Injective φ → Conclusion (Set.range φ)

/-! ## Sanity section -/

/-- Interior and exterior, as the conclusion defines them, are non-empty and different:
each is the component of a point off the curve (so contains it), and one is bounded while the other
is not. -/
theorem two_regions (C U V : Set Plane)
    (hU : ∃ x ∈ Cᶜ, U = connectedComponentIn Cᶜ x)
    (hV : ∃ y ∈ Cᶜ, V = connectedComponentIn Cᶜ y)
    (hUb : Bornology.IsBounded U) (hVb : ¬ Bornology.IsBounded V) :
    U.Nonempty ∧ V.Nonempty ∧ U ≠ V := by
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨y, hy, rfl⟩ := hV
  refine ⟨⟨x, mem_connectedComponentIn hx⟩, ⟨y, mem_connectedComponentIn hy⟩, ?_⟩
  intro h
  exact hVb (h ▸ hUb)

/-- The standard identification `ℂ ≃ ℝ²`, used to build the unit circle as a Jordan curve. -/
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- The unit circle in the plane. -/
noncomputable def unitCircle : Circle → Plane := fun z => toPlane (z : ℂ)

/-- The hypotheses can all hold at once: the unit circle is continuous and injective. -/
example : Continuous unitCircle ∧ Function.Injective unitCircle :=
  ⟨toPlane.continuous.comp continuous_subtype_val,
   toPlane.injective.comp Subtype.val_injective⟩

lemma norm_unitCircle (z : Circle) : ‖unitCircle z‖ = 1 := by
  simp [unitCircle]

lemma range_unitCircle : Set.range unitCircle = Metric.sphere (0 : Plane) 1 := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    simp [norm_unitCircle]
  · intro hp
    have hp' : ‖toPlane.symm p‖ = 1 := by simpa using hp
    refine ⟨⟨toPlane.symm p, by simpa [Submonoid.unitSphere] using hp'⟩, ?_⟩
    simp [unitCircle]

lemma ball_eq_component :
    Metric.ball (0 : Plane) 1 = connectedComponentIn (Set.range unitCircle)ᶜ 0 := by
  rw [range_unitCircle]
  have h0 : (0 : Plane) ∈ (Metric.sphere (0 : Plane) 1)ᶜ := by simp
  apply Set.Subset.antisymm
  · refine (convex_ball (0 : Plane) 1).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self one_pos) ?_
    intro p hp
    simp only [Metric.mem_ball, dist_zero_right] at hp
    simp only [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right]
    exact hp.ne
  · have hcov : (Metric.sphere (0 : Plane) 1)ᶜ ⊆
        Metric.ball (0 : Plane) 1 ∪ (Metric.closedBall 0 1)ᶜ := by
      intro p hp
      simp only [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hp
      simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, not_le]
      exact lt_or_gt_of_ne hp
    rcases isPreconnected_connectedComponentIn.subset_or_subset Metric.isOpen_ball
        Metric.isClosed_closedBall.isOpen_compl
        (Set.disjoint_left.2 fun p hp hq => hq (Metric.ball_subset_closedBall hp))
        ((connectedComponentIn_subset _ _).trans hcov) with h | h
    · exact h
    · exfalso
      have := h (mem_connectedComponentIn h0)
      simp at this

/-- The outside of the closed unit disc is connected: it is the image of `(1, ∞) × S¹` under
`(t, z) ↦ t • z`. -/
lemma isPreconnected_outside : IsPreconnected (Metric.closedBall (0 : Plane) 1)ᶜ := by
  have himg : (fun q : ℝ × Circle => q.1 • unitCircle q.2) '' (Set.Ioi 1 ×ˢ Set.univ) =
      (Metric.closedBall (0 : Plane) 1)ᶜ := by
    ext p
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Prod.exists,
      Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨t, z, ht, rfl⟩
      rw [norm_smul, norm_unitCircle, mul_one, Real.norm_eq_abs, abs_of_pos (one_pos.trans ht)]
      exact ht
    · intro hp
      have hpos : 0 < ‖p‖ := one_pos.trans hp
      have hu : ‖p‖⁻¹ • p ∈ Set.range unitCircle := by
        rw [range_unitCircle]
        simp [norm_smul, hpos.ne']
      obtain ⟨z, hz⟩ := hu
      refine ⟨‖p‖, z, hp, ?_⟩
      rw [hz, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [← himg]
  have hS : IsPreconnected (Set.univ : Set Circle) := by
    have : PreconnectedSpace Circle :=
      (inferInstance : PathConnectedSpace Circle).connectedSpace.toPreconnectedSpace
    exact isPreconnected_univ
  exact (isPreconnected_Ioi.prod hS).image _
    ((continuous_fst.smul ((toPlane.continuous.comp continuous_subtype_val).comp
      continuous_snd)).continuousOn)

lemma two_mem_outside : toPlane 2 ∈ (Metric.closedBall (0 : Plane) 1)ᶜ := by
  simp

lemma outside_eq_component :
    (Metric.closedBall (0 : Plane) 1)ᶜ =
      connectedComponentIn (Set.range unitCircle)ᶜ (toPlane 2) := by
  rw [range_unitCircle]
  apply Set.Subset.antisymm
  · refine isPreconnected_outside.subset_connectedComponentIn two_mem_outside ?_
    intro p hp
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hp
    simp only [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right]
    exact hp.ne'
  · have hcov : (Metric.sphere (0 : Plane) 1)ᶜ ⊆
        (Metric.closedBall (0 : Plane) 1)ᶜ ∪ Metric.ball 0 1 := by
      intro p hp
      simp only [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hp
      simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, not_le]
      exact (lt_or_gt_of_ne hp).symm
    rcases isPreconnected_connectedComponentIn.subset_or_subset
        Metric.isClosed_closedBall.isOpen_compl Metric.isOpen_ball
        (Set.disjoint_left.2 fun p hq hp => hq (Metric.ball_subset_closedBall hp))
        ((connectedComponentIn_subset _ _).trans hcov) with h | h
    · exact h
    · exfalso
      have h2 : toPlane 2 ∈ (Metric.sphere (0 : Plane) 1)ᶜ := by simp
      have := h (mem_connectedComponentIn h2)
      simp at this

/-- A path from inside the unit disc to outside it (or back) meets the unit circle. -/
lemma path_meets_sphere {a b : Plane} (γ : Path a b)
    (h : (‖a‖ < 1 ∧ 1 < ‖b‖) ∨ (1 < ‖a‖ ∧ ‖b‖ < 1)) :
    ∃ t, γ t ∈ Metric.sphere (0 : Plane) 1 := by
  have hc : Continuous fun t => ‖γ t‖ := continuous_norm.comp γ.continuous
  have h1 : (1 : ℝ) ∈ Set.range fun t => ‖γ t‖ := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · apply intermediate_value_univ 0 1 hc
      simp only [Path.source, Path.target]
      exact ⟨ha.le, hb.le⟩
    · apply intermediate_value_univ 1 0 hc
      simp only [Path.source, Path.target]
      exact ⟨hb.le, ha.le⟩
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, by simpa using ht⟩

/-- Full check on an example: the unit circle satisfies the whole `Conclusion`, with interior the
open unit disc and exterior the outside of the closed unit disc. So `Conclusion` is satisfiable and
the boundary clauses are the right ones for the model case. -/
example : Conclusion (Set.range unitCircle) := by
  refine ⟨Metric.ball 0 1, (Metric.closedBall 0 1)ᶜ,
    ⟨0, by simp [range_unitCircle], ball_eq_component⟩,
    ⟨toPlane 2, by simp [range_unitCircle], outside_eq_component⟩, ?_, Metric.isBounded_ball,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [range_unitCircle, Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hp
    simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le]
    exact lt_or_gt_of_ne hp
  · rw [frontier_ball _ one_ne_zero, range_unitCircle]
  · intro hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    set t : ℝ := max 2 (M + 1)
    have ht : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
    have hmem : t • unitCircle 1 ∈ (Metric.closedBall (0 : Plane) 1)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_smul,
        norm_unitCircle, mul_one, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    have := hM _ hmem
    simp only [norm_smul, norm_unitCircle, mul_one, Real.norm_eq_abs, abs_of_pos ht] at this
    linarith [le_max_right 2 (M + 1)]
  · rw [frontier_compl, frontier_closedBall _ one_ne_zero, range_unitCircle]
  · intro a ha b hb γ
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_compl_iff, Metric.mem_closedBall,
      not_le] at ha hb
    simpa [range_unitCircle] using path_meets_sphere γ (Or.inl ⟨ha, hb⟩)
  · intro a ha b hb γ
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_compl_iff, Metric.mem_closedBall,
      not_le] at ha hb
    simpa [range_unitCircle] using path_meets_sphere γ (Or.inr ⟨ha, hb⟩)

end TuriMath.JordanCurveTheorem.A
