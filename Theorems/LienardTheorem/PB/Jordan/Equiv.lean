import Theorems.LienardTheorem.PB.Jordan.A
import Theorems.LienardTheorem.PB.Jordan.B

/-!
# Jordan curve theorem: A ↔ B

The two statements are matched piece by piece; neither is proved.

1. Conclusions. `BConc C` is B's conclusion for a set `C`, written for any space. For a closed
   `C ⊆ Plane`, `A.Conclusion C ↔ BConc C` (components of `Cᶜ` ↔ open connected pieces with the
   maximality clause; `Path` ↔ `ContinuousOn` on `[0,1]`).
2. Planes. `BConc` moves along a homeomorphism that preserves bounded sets; we use the coordinate
   map `L : Plane ≃L[ℝ] ℝ × ℝ` (continuous linear both ways, so bounded sets match).
3. Curves. A continuous injective `φ : Circle → Plane` ↔ a continuous 1-periodic `γ : ℝ → ℝ × ℝ`
   injective on `[0,1)`, through `AddCircle 1 ≃ₜ Circle`; the images correspond under `L`.
-/

namespace TuriMath.JordanCurveTheorem

open Set

/-- B's conclusion for a set `C` in any space (the body of `B.Statement` after the hypotheses). -/
def BConc {X : Type*} [TopologicalSpace X] [Bornology X] (C : Set X) : Prop :=
  ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Cᶜ ∧
      (∀ W : Set X, IsConnected W → W ⊆ Cᶜ → W ⊆ U ∨ W ⊆ V) ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧
      frontier U = C ∧ frontier V = C ∧
      (∀ f : ℝ → X, ContinuousOn f (Icc 0 1) →
        ((f 0 ∈ U ∧ f 1 ∈ V) ∨ (f 0 ∈ V ∧ f 1 ∈ U)) →
        ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ C)

lemma B_statement_iff : B.Statement ↔
    ∀ γ : ℝ → ℝ × ℝ, Continuous γ → Function.Periodic γ 1 → InjOn γ (Ico 0 1) →
      BConc (range γ) := Iff.rfl

/-! ### 1. The two conclusions agree on the plane -/

open A in
lemma conclusion_iff (C : Set Plane) (hC : IsClosed C) : Conclusion C ↔ BConc C := by
  constructor
  · rintro ⟨U, V, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hcov, hUb, hUf, hVb, hVf, hUV, hVU⟩
    set U := connectedComponentIn Cᶜ x
    set V := connectedComponentIn Cᶜ y
    -- a connected subset of `Cᶜ` meeting a component lies in it
    have hsub : ∀ W : Set Plane, IsPreconnected W → W ⊆ Cᶜ → ∀ z ∈ W, ∀ p,
        z ∈ connectedComponentIn Cᶜ p → W ⊆ connectedComponentIn Cᶜ p := by
      intro W hW hWC z hz p hp
      rw [connectedComponentIn_eq hp]
      exact hW.subset_connectedComponentIn hz hWC
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro z hzU hzV
      apply hVb
      have : U = V := by
        change connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ y
        rw [connectedComponentIn_eq hzU, connectedComponentIn_eq hzV]
      exact this ▸ hUb
    refine ⟨U, V, hC.isOpen_compl.connectedComponentIn, hC.isOpen_compl.connectedComponentIn,
      isConnected_connectedComponentIn_iff.2 hx, isConnected_connectedComponentIn_iff.2 hy,
      hdisj, ?_, ?_, hUb, hVb, hUf, hVf, ?_⟩
    · exact (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).antisymm
        hcov
    · intro W hW hWC
      obtain ⟨z, hz⟩ := hW.nonempty
      rcases hcov (hWC hz) with h | h
      · exact Or.inl (hsub W hW.isPreconnected hWC z hz x h)
      · exact Or.inr (hsub W hW.isPreconnected hWC z hz y h)
    · intro f hf hends
      let g : Path (f 0) (f 1) :=
        { toFun := fun t => f t
          continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hf
          source' := rfl
          target' := rfl }
      rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · obtain ⟨t, ht⟩ := hUV _ h0 _ h1 g
        exact ⟨t, t.2, ht⟩
      · obtain ⟨t, ht⟩ := hVU _ h0 _ h1 g
        exact ⟨t, t.2, ht⟩
  · rintro ⟨U, V, -, -, hUc, hVc, hdisj, hcup, hmax, hUb, hVb, hUf, hVf, hpath⟩
    -- each piece is the component of any of its points
    have hcomp : ∀ P Q : Set Plane, IsConnected P → Disjoint P Q →
        (∀ W : Set Plane, IsConnected W → W ⊆ Cᶜ → W ⊆ P ∨ W ⊆ Q) → P ⊆ Cᶜ →
        ∃ x ∈ Cᶜ, P = connectedComponentIn Cᶜ x := by
      intro P Q hP hPQ hmax' hPC
      obtain ⟨x, hx⟩ := hP.nonempty
      refine ⟨x, hPC hx, (hP.isPreconnected.subset_connectedComponentIn hx hPC).antisymm ?_⟩
      rcases hmax' _ (isConnected_connectedComponentIn_iff.2 (hPC hx))
          (connectedComponentIn_subset _ _) with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (hPC hx))) (Set.disjoint_left.1 hPQ hx)
    have hUC : U ⊆ Cᶜ := hcup ▸ subset_union_left
    have hVC : V ⊆ Cᶜ := hcup ▸ subset_union_right
    have hpath' : ∀ a b (γ : Path a b), ((a ∈ U ∧ b ∈ V) ∨ (a ∈ V ∧ b ∈ U)) →
        ∃ t, γ t ∈ C := by
      intro a b γ hab
      obtain ⟨t, ht, hγ⟩ := hpath γ.extend γ.continuous_extend.continuousOn
        (by simpa only [Path.extend_zero, Path.extend_one] using hab)
      exact ⟨⟨t, ht⟩, by rwa [← Path.extend_extends' γ ⟨t, ht⟩]⟩
    exact ⟨U, V, hcomp U V hUc hdisj hmax hUC,
      hcomp V U hVc hdisj.symm (fun W h1 h2 => (hmax W h1 h2).symm) hVC,
      hcup.symm.subset, hUb, hUf, hVb, hVf,
      fun a ha b hb γ => hpath' a b γ (Or.inl ⟨ha, hb⟩),
      fun a ha b hb γ => hpath' a b γ (Or.inr ⟨ha, hb⟩)⟩

/-! ### 2. Moving `BConc` along a homeomorphism that preserves bounded sets -/

lemma BConc.image {X Y : Type*} [TopologicalSpace X] [Bornology X] [TopologicalSpace Y]
    [Bornology Y] (e : X ≃ₜ Y) (hb : ∀ s : Set X, Bornology.IsBounded (e '' s) ↔
      Bornology.IsBounded s) {C : Set X} (h : BConc C) : BConc (e '' C) := by
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdisj, hcup, hmax, hUb, hVb, hUf, hVf, hpath⟩ := h
  have hcompl : (e '' C)ᶜ = e '' Cᶜ := (e.image_compl C).symm
  refine ⟨e '' U, e '' V, e.isOpen_image.2 hUo, e.isOpen_image.2 hVo,
    e.isConnected_image.2 hUc, e.isConnected_image.2 hVc,
    (disjoint_image_iff e.injective).2 hdisj, by rw [← image_union, hcup, hcompl], ?_,
    (hb U).2 hUb, fun h => hVb ((hb V).1 h),
    by rw [← e.image_frontier, hUf], by rw [← e.image_frontier, hVf], ?_⟩
  · intro W hW hWC
    have hW' : IsConnected (e.symm '' W) := e.symm.isConnected_image.2 hW
    have hWC' : e.symm '' W ⊆ Cᶜ := by
      rw [hcompl] at hWC
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨c, hc, hce⟩ := hWC hw
      rw [← hce, e.symm_apply_apply]; exact hc
    rcases hmax _ hW' hWC' with h | h
    · left
      intro w hw
      exact ⟨e.symm w, h ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    · right
      intro w hw
      exact ⟨e.symm w, h ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
  · intro f hf hends
    have hf' : ContinuousOn (e.symm ∘ f) (Icc 0 1) := e.symm.continuous.comp_continuousOn hf
    have hmem : ∀ (P : Set X) (y : Y), y ∈ e '' P → e.symm y ∈ P := by
      rintro P _ ⟨p, hp, rfl⟩
      simpa using hp
    have hends' : ((e.symm ∘ f) 0 ∈ U ∧ (e.symm ∘ f) 1 ∈ V) ∨
        ((e.symm ∘ f) 0 ∈ V ∧ (e.symm ∘ f) 1 ∈ U) := by
      rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨hmem U _ h0, hmem V _ h1⟩
      · exact Or.inr ⟨hmem V _ h0, hmem U _ h1⟩
    obtain ⟨t, ht, hft⟩ := hpath _ hf' hends'
    exact ⟨t, ht, ⟨_, hft, e.apply_symm_apply (f t)⟩⟩

/-- The identification `ℝ² ≃ ℝ × ℝ` (coordinates). -/
noncomputable def L : A.Plane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

lemma L_bounded_iff (s : Set A.Plane) : Bornology.IsBounded (L '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have := (L.symm : ℝ × ℝ →L[ℝ] A.Plane).lipschitzWith.isBounded_image h
    rwa [← image_comp, show ((L.symm : ℝ × ℝ →L[ℝ] A.Plane) ∘ L) = id from
      funext fun x => L.symm_apply_apply x, image_id] at this
  · exact fun h => (L : A.Plane →L[ℝ] ℝ × ℝ).lipschitzWith.isBounded_image h

lemma L_bounded_iff' (s : Set (ℝ × ℝ)) :
    Bornology.IsBounded (L.symm '' s) ↔ Bornology.IsBounded s := by
  rw [← L_bounded_iff, ← image_comp]
  simp

/-- Conclusions match across the identification of the two planes. -/
lemma conclusion_iff_L (C : Set A.Plane) (hC : IsClosed C) :
    A.Conclusion C ↔ BConc (L '' C) := by
  rw [conclusion_iff C hC]
  constructor
  · exact BConc.image L.toHomeomorph L_bounded_iff
  · intro h
    have := BConc.image L.symm.toHomeomorph L_bounded_iff' h
    rwa [show (L.symm.toHomeomorph : ℝ × ℝ → A.Plane) '' (L '' C) = C by
      rw [← image_comp]; simp] at this

/-! ### 3. Matching the curves -/

/-- The circle as `ℝ` modulo `1`. -/
noncomputable def H : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

lemma coe_eq_of_fract {r s : ℝ} (h : Int.fract r = Int.fract s) :
    (r : AddCircle (1 : ℝ)) = s := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨⌊s⌋ - ⌊r⌋, ?_⟩
  have hr := Int.floor_add_fract r
  have hs := Int.floor_add_fract s
  rw [zsmul_eq_mul]
  push_cast
  linarith

theorem equiv : A.Statement ↔ B.Statement := by
  rw [B_statement_iff]
  constructor
  · -- from A to B: wrap `γ` round the circle
    intro hA γ hγc hγp hγi
    let ψ : AddCircle (1 : ℝ) → ℝ × ℝ := hγp.lift
    have hψc : Continuous ψ := Continuous.quotient_liftOn' hγc _
    have hψ : ∀ r : ℝ, ψ r = γ r := fun r => rfl
    have hψi : Function.Injective ψ := by
      intro a b hab
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective b
      change ψ r = ψ s at hab
      rw [hψ, hψ] at hab
      have hfr : γ (Int.fract r) = γ r := by
        rw [Int.fract, show r - ⌊r⌋ = r - (⌊r⌋ : ℤ) * (1 : ℝ) by ring]
        exact hγp.sub_int_mul_eq _
      have hfs : γ (Int.fract s) = γ s := by
        rw [Int.fract, show s - ⌊s⌋ = s - (⌊s⌋ : ℤ) * (1 : ℝ) by ring]
        exact hγp.sub_int_mul_eq _
      exact coe_eq_of_fract (hγi ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
        ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (by rw [hfr, hfs, hab]))
    let φ : Circle → A.Plane := fun z => L.symm (ψ (H.symm z))
    have hφc : Continuous φ := L.symm.continuous.comp (hψc.comp H.symm.continuous)
    have hφi : Function.Injective φ :=
      L.symm.injective.comp (hψi.comp H.symm.injective)
    have hrange : L '' range φ = range γ := by
      ext p
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (H.symm z)
        refine ⟨r, ?_⟩
        simp only [φ, L.apply_symm_apply, ← hr, hψ]
      · rintro ⟨r, rfl⟩
        refine ⟨φ (H r), ⟨_, rfl⟩, ?_⟩
        simp only [φ, H.symm_apply_apply, L.apply_symm_apply, hψ]
    have hC : IsClosed (range φ) := (isCompact_range hφc).isClosed
    rw [← hrange]
    exact (conclusion_iff_L _ hC).1 (hA φ hφc hφi)
  · -- from B to A: unroll `φ` along `ℝ`
    intro hB φ hφc hφi
    let γ : ℝ → ℝ × ℝ := fun t => L (φ (H t))
    have hγc : Continuous γ :=
      L.continuous.comp (hφc.comp (H.continuous.comp (AddCircle.continuous_mk' 1)))
    have hγp : Function.Periodic γ 1 := fun t => by
      simp only [γ, AddCircle.coe_add_period]
    have hγi : InjOn γ (Ico 0 1) := by
      intro r hr s hs h
      have h' : ((r : AddCircle (1 : ℝ))) = s :=
        H.injective (hφi (L.injective h))
      have hr' : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
      have hs' : s ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hs
      have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hr' hs').1 h'
    have hrange : range γ = L '' range φ := by
      ext p
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (H.symm z)
        refine ⟨r, ?_⟩
        simp only [γ]
        rw [show ((r : AddCircle (1 : ℝ))) = H.symm z from hr, H.apply_symm_apply]
    have hC : IsClosed (range φ) := (isCompact_range hφc).isClosed
    have := hB γ hγc hγp hγi
    rw [hrange] at this
    exact (conclusion_iff_L _ hC).2 this

end TuriMath.JordanCurveTheorem
