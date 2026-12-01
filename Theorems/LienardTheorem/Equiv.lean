import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.B

open Filter Set Topology

namespace TuriMath.LienardTheorem.Equiv

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : E → E}

/-- Forward one-sided solution can be extended backwards a little so that the derivative at `0`
is two-sided. -/
theorem exists_two_sided_of_forward (hW : ContDiff ℝ 1 W) {x : ℝ → E}
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (W (x t)) (Ici 0) t) :
    ∃ y : ℝ → E, (∀ t, 0 ≤ t → y t = x t) ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt y (W (y t)) t := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (hW.contDiffAt (x := x 0)) 0
  classical
  refine ⟨fun t => if t < 0 then α t else x t, fun t ht => by simp [not_lt.mpr ht], ?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | hpos
  · have h0 : (fun t : ℝ => if t < 0 then α t else x t) 0 = x 0 := by simp
    have hA : HasDerivAt α (W (α 0)) 0 := hα 0 (by constructor <;> simp [hε] <;> linarith)
    have h1 : HasDerivWithinAt (fun t : ℝ => if t < 0 then α t else x t) (W (x 0)) (Iic 0) 0 := by
      rw [hα0] at hA
      refine hA.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) (by simp)
      rcases (mem_Iic.mp hs).eq_or_lt with rfl | h
      · simp [hα0]
      · simp [h]
    have h2 : HasDerivWithinAt (fun t : ℝ => if t < 0 then α t else x t) (W (x 0)) (Ici 0) 0 := by
      refine (hx 0 le_rfl).congr_of_mem (fun s hs => ?_) (by simp)
      simp [not_lt.mpr (mem_Ici.mp hs)]
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have hev : (fun t : ℝ => if t < 0 then α t else x t) =ᶠ[𝓝 t] x := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp [not_lt.mpr (le_of_lt (mem_Ioi.mp hs))]
    have := ((hx t ht).hasDerivAt (Ici_mem_nhds hpos)).congr_of_eventuallyEq hev
    have e : (fun t : ℝ => if t < 0 then α t else x t) t = x t := by simp [not_lt.mpr ht]
    rw [e]; exact this

/-- Uniqueness of forward one-sided solutions. -/
theorem forward_unique (hW : ContDiff ℝ 1 W) {x y : ℝ → E}
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (W (x t)) (Ici 0) t)
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y (W (y t)) (Ici 0) t)
    (h0 : x 0 = y 0) : ∀ t, 0 ≤ t → x t = y t := by
  intro b hb
  have hxc : ContinuousOn x (Icc 0 b) := fun t ht =>
    (hx t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 b) := fun t ht =>
    (hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨R1, hR1⟩ := (isCompact_Icc.image_of_continuousOn hxc).isBounded.subset_closedBall (0 : E)
  obtain ⟨R2, hR2⟩ := (isCompact_Icc.image_of_continuousOn hyc).isBounded.subset_closedBall (0 : E)
  obtain ⟨K, hK⟩ := (hW.contDiffOn (s := Metric.closedBall (0 : E) (max R1 R2))).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hs1 : ∀ t ∈ Ico 0 b, x t ∈ Metric.closedBall (0 : E) (max R1 R2) := fun t ht =>
    Metric.closedBall_subset_closedBall (le_max_left _ _) (hR1 ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  have hs2 : ∀ t ∈ Ico 0 b, y t ∈ Metric.closedBall (0 : E) (max R1 R2) := fun t ht =>
    Metric.closedBall_subset_closedBall (le_max_right _ _) (hR2 ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => W)
    (s := fun _ => Metric.closedBall (0 : E) (max R1 R2))
    (a := 0) (b := b) (K := K) (fun _ _ => hK) hxc
    (fun t ht => (hx t ht.1).mono (Ici_subset_Ici.mpr ht.1)) hs1 hyc
    (fun t ht => (hy t ht.1).mono (Ici_subset_Ici.mpr ht.1)) hs2 h0 ⟨hb, le_rfl⟩


theorem neg_comp_within {x : ℝ → E} {t : ℝ} {v : E} (h : HasDerivWithinAt x v (Iic 0) (-t)) :
    HasDerivWithinAt (fun s => x (-s)) (-v) (Ici 0) t := by
  have := h.scomp t ((hasDerivAt_neg t).hasDerivWithinAt (s := Ici 0))
    (fun s (hs : 0 ≤ s) => show -s ≤ 0 by linarith)
  simpa [Function.comp_def] using this

theorem neg_comp_within' {x : ℝ → E} {t : ℝ} {v : E} (h : HasDerivWithinAt x v (Ici 0) (-t)) :
    HasDerivWithinAt (fun s => x (-s)) (-v) (Iic 0) t := by
  have := h.scomp t ((hasDerivAt_neg t).hasDerivWithinAt (s := Iic 0))
    (fun s (hs : s ≤ 0) => show 0 ≤ -s by linarith)
  simpa [Function.comp_def] using this

theorem neg_comp_at {x : ℝ → E} {t : ℝ} {v : E} (h : HasDerivAt x v (-t)) :
    HasDerivAt (fun s => x (-s)) (-v) t := by
  have := h.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using this

theorem exists_two_sided_of_backward (hW : ContDiff ℝ 1 W) {x : ℝ → E}
    (hx : ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt x (W (x t)) (Iic 0) t) :
    ∃ y : ℝ → E, (∀ t, t ≤ 0 → y t = x t) ∧ ∀ t : ℝ, t ≤ 0 → HasDerivAt y (W (y t)) t := by
  obtain ⟨z, hz1, hz2⟩ := exists_two_sided_of_forward (W := fun e => -W e) hW.neg
    (x := fun s => x (-s)) (fun t ht => by
      simpa using neg_comp_within (hx (-t) (by linarith)))
  refine ⟨fun s => z (-s), fun t ht => by simpa using hz1 (-t) (by linarith), fun t ht => ?_⟩
  have := neg_comp_at (hz2 (-t) (by linarith))
  simpa using this

theorem backward_unique (hW : ContDiff ℝ 1 W) {x y : ℝ → E}
    (hx : ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt x (W (x t)) (Iic 0) t)
    (hy : ∀ t : ℝ, t ≤ 0 → HasDerivWithinAt y (W (y t)) (Iic 0) t)
    (h0 : x 0 = y 0) : ∀ t, t ≤ 0 → x t = y t := by
  intro t ht
  have := forward_unique (W := fun e => -W e) hW.neg (x := fun s => x (-s)) (y := fun s => y (-s))
    (fun t ht => by simpa using neg_comp_within (hx (-t) (by linarith)))
    (fun t ht => by simpa using neg_comp_within (hy (-t) (by linarith))) (by simpa using h0) (-t)
    (by linarith)
  simpa using this

end ODE


section Bridge

open TuriMath.LienardTheorem

/-- pair-derivative -/
theorem hasDerivAt_pair_iff {u v : ℝ → ℝ} {a b : ℝ} {t : ℝ} :
    HasDerivAt (fun s => (u s, v s)) (a, b) t ↔ HasDerivAt u a t ∧ HasDerivAt v b t := by
  constructor
  · intro h
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact h1.prodMk h2

theorem sqDist_basis (Q : ℝ × ℝ) :
    ∀ U : Set (ℝ × ℝ), U ∈ 𝓝 Q ↔ ∃ ε > 0, ∀ P, B.sqDist P Q < ε → P ∈ U := by
  intro U
  constructor
  · intro hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r ^ 2, by positivity, fun P hP => hrU ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    unfold B.sqDist at hP
    constructor
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (P.2 - Q.2)]) hr.le
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (P.1 - Q.1)]) hr.le
  · rintro ⟨ε, hε, h⟩
    have hopen : IsOpen {P : ℝ × ℝ | B.sqDist P Q < ε} := by
      unfold B.sqDist
      exact isOpen_lt (by fun_prop) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by simpa [B.sqDist] using hε)) fun P hP => h P hP

end Bridge

section Limits

theorem cluster_iff_top (x : ℝ → ℝ × ℝ) (Q : ℝ × ℝ) :
    MapClusterPt Q atTop x ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, T ≤ t ∧ B.sqDist (x t) Q < ε := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε T
    have := (h {P | B.sqDist P Q < ε} ((sqDist_basis Q _).mpr ⟨ε, hε, fun P hP => hP⟩))
    exact (Filter.frequently_atTop.mp this) T
  · intro h U hU
    obtain ⟨ε, hε, hεU⟩ := (sqDist_basis Q U).mp hU
    refine Filter.frequently_atTop.mpr fun T => ?_
    obtain ⟨t, ht, hd⟩ := h ε hε T
    exact ⟨t, ht, hεU _ hd⟩

theorem cluster_iff_bot (x : ℝ → ℝ × ℝ) (Q : ℝ × ℝ) :
    MapClusterPt Q atBot x ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, t ≤ T ∧ B.sqDist (x t) Q < ε := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε T
    have := (h {P | B.sqDist P Q < ε} ((sqDist_basis Q _).mpr ⟨ε, hε, fun P hP => hP⟩))
    exact (Filter.frequently_atBot.mp this) T
  · intro h U hU
    obtain ⟨ε, hε, hεU⟩ := (sqDist_basis Q U).mp hU
    refine Filter.frequently_atBot.mpr fun T => ?_
    obtain ⟨t, ht, hd⟩ := h ε hε T
    exact ⟨t, ht, hεU _ hd⟩

theorem omega_iff (x : ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    A.omegaLim x = Γ ↔
      ∀ Q : ℝ × ℝ, Q ∈ Γ ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, T ≤ t ∧ B.sqDist (x t) Q < ε := by
  rw [Set.ext_iff]
  refine forall_congr' fun Q => ?_
  rw [A.mem_omegaLim_iff, cluster_iff_top]
  exact Iff.comm

theorem alpha_iff (x : ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    A.alphaLim x = Γ ↔
      ∀ Q : ℝ × ℝ, Q ∈ Γ ↔ ∀ ε > 0, ∀ T : ℝ, ∃ t, t ≤ T ∧ B.sqDist (x t) Q < ε := by
  rw [Set.ext_iff]
  refine forall_congr' fun Q => ?_
  rw [A.mem_alphaLim_iff, cluster_iff_bot]
  exact Iff.comm

theorem omegaLim_congr {x y : ℝ → ℝ × ℝ} (h : ∀ t, 0 ≤ t → x t = y t) :
    A.omegaLim x = A.omegaLim y := by
  ext Q
  have e : Filter.map x atTop = Filter.map y atTop :=
    Filter.map_congr (by filter_upwards [eventually_ge_atTop 0] with t ht using h t ht)
  rw [A.mem_omegaLim_iff, A.mem_omegaLim_iff, MapClusterPt, MapClusterPt, e]

theorem alphaLim_congr {x y : ℝ → ℝ × ℝ} (h : ∀ t, t ≤ 0 → x t = y t) :
    A.alphaLim x = A.alphaLim y := by
  ext Q
  have e : Filter.map x atBot = Filter.map y atBot :=
    Filter.map_congr (by filter_upwards [eventually_le_atBot 0] with t ht using h t ht)
  rw [A.mem_alphaLim_iff, A.mem_alphaLim_iff, MapClusterPt, MapClusterPt, e]

end Limits

section Sol

variable {f g : ℝ → ℝ}

theorem sol_iff (x : ℝ → ℝ × ℝ) (t : ℝ) :
    HasDerivAt x (A.h f g (x t)) t ↔
      HasDerivAt (fun s => (x s).1) ((x t).2 - A.bigF f (x t).1) t ∧
      HasDerivAt (fun s => (x s).2) (-g (x t).1) t :=
  hasDerivAt_pair_iff (u := fun s => (x s).1) (v := fun s => (x s).2)

theorem omegaIs_iff (hV : ContDiff ℝ 1 (A.h f g)) (P : ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    (∃ x, A.IsForwardSolution (A.h f g) x ∧ x 0 = P ∧ A.omegaLim x = Γ) ↔
      B.OmegaLimitIs (A.bigF f) g P Γ := by
  constructor
  · rintro ⟨x, hx, hx0, hxΓ⟩
    obtain ⟨y, hyx, hy⟩ := exists_two_sided_of_forward hV hx
    refine ⟨fun t => (y t).1, fun t => (y t).2, by simp [hyx 0 le_rfl, hx0], ?_, ?_⟩
    · intro t ht
      exact (sol_iff y t).mp (hy t ht)
    · have := (omega_iff y Γ).mp ((omegaLim_congr hyx).trans hxΓ)
      exact this
  · rintro ⟨u, v, h0, hs, hΓ⟩
    refine ⟨fun t => (u t, v t), fun t ht => ?_, h0, (omega_iff _ Γ).mpr hΓ⟩
    exact ((sol_iff (f := f) (g := g) (fun t => (u t, v t)) t).mpr (hs t ht)).hasDerivWithinAt

theorem alphaIs_iff (hV : ContDiff ℝ 1 (A.h f g)) (P : ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    (∃ x, A.IsBackwardSolution (A.h f g) x ∧ x 0 = P ∧ A.alphaLim x = Γ) ↔
      B.AlphaLimitIs (A.bigF f) g P Γ := by
  constructor
  · rintro ⟨x, hx, hx0, hxΓ⟩
    obtain ⟨y, hyx, hy⟩ := exists_two_sided_of_backward hV hx
    refine ⟨fun t => (y t).1, fun t => (y t).2, by simp [hyx 0 le_rfl, hx0], ?_, ?_⟩
    · intro t ht
      exact (sol_iff y t).mp (hy t ht)
    · have := (alpha_iff y Γ).mp ((alphaLim_congr hyx).trans hxΓ)
      exact this
  · rintro ⟨u, v, h0, hs, hΓ⟩
    refine ⟨fun t => (u t, v t), fun t ht => ?_, h0, (alpha_iff _ Γ).mpr hΓ⟩
    exact ((sol_iff (f := f) (g := g) (fun t => (u t, v t)) t).mpr (hs t ht)).hasDerivWithinAt

theorem periodic_iff (Γ : Set (ℝ × ℝ)) :
    A.IsPeriodicOrbit (A.h f g) Γ ↔ B.IsPeriodicOrbit (A.bigF f) g Γ := by
  constructor
  · rintro ⟨γ, hγ, ⟨T, hT, hper⟩, ⟨s, t, hst⟩, rfl⟩
    refine ⟨fun t => (γ t).1, fun t => (γ t).2, fun t _ => (sol_iff γ t).mp (hγ t),
      ⟨T, hT, fun t => ⟨by simp [hper t], by simp [hper t]⟩⟩,
      ⟨s, t, fun h => hst (by simpa using h)⟩, ?_⟩
    ext P; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨u, v, hs, ⟨T, hT, hper⟩, ⟨s, t, hst⟩, rfl⟩
    refine ⟨fun t => (u t, v t), fun t => (sol_iff (f := f) (g := g) (fun t => (u t, v t)) t).mpr
      (hs t trivial), ⟨T, hT, fun t => Prod.ext (hper t).1 (hper t).2⟩, ⟨s, t, hst⟩, ?_⟩
    ext P; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩

theorem limitCycle_iff (hV : ContDiff ℝ 1 (A.h f g)) (Γ : Set (ℝ × ℝ)) :
    A.IsLimitCycle (A.h f g) Γ ↔ B.IsLimitCycle (A.bigF f) g Γ := by
  unfold A.IsLimitCycle B.IsLimitCycle
  refine and_congr (periodic_iff Γ) ?_
  constructor
  · rintro (⟨x, hx, hx0, hΓ⟩ | ⟨x, hx, hx0, hΓ⟩)
    · exact ⟨x 0, hx0, Or.inl ((omegaIs_iff hV _ Γ).mp ⟨x, hx, rfl, hΓ⟩)⟩
    · exact ⟨x 0, hx0, Or.inr ((alphaIs_iff hV _ Γ).mp ⟨x, hx, rfl, hΓ⟩)⟩
  · rintro ⟨P, hP, (h | h)⟩
    · obtain ⟨x, hx, rfl, hΓ⟩ := (omegaIs_iff hV P Γ).mpr h
      exact Or.inl ⟨x, hx, hP, hΓ⟩
    · obtain ⟨x, hx, rfl, hΓ⟩ := (alphaIs_iff hV P Γ).mpr h
      exact Or.inr ⟨x, hx, hP, hΓ⟩

end Sol

section Stab

variable {f g : ℝ → ℝ}

theorem compact_of_periodic {Γ : Set (ℝ × ℝ)} (h : A.IsPeriodicOrbit (A.h f g) Γ) :
    IsCompact Γ := by
  obtain ⟨γ, hγ, ⟨T, hT, hper⟩, -, rfl⟩ := h
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have : Set.range γ = γ '' Set.Icc 0 T := by
    ext P; constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
      exact ⟨y, Ico_subset_Icc_self hy, hty.symm⟩
    · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  rw [this]
  exact isCompact_Icc.image hc

theorem pointwise_iff (hV : ContDiff ℝ 1 (A.h f g)) (Γ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    ((∃ x : ℝ → ℝ × ℝ, A.IsForwardSolution (A.h f g) x ∧ x 0 = z) ∧
      ∀ x : ℝ → ℝ × ℝ, A.IsForwardSolution (A.h f g) x → x 0 = z → A.omegaLim x = Γ) ↔
      B.OmegaLimitIs (A.bigF f) g z Γ := by
  rw [← omegaIs_iff hV]
  constructor
  · rintro ⟨⟨x, hx, hx0⟩, h⟩
    exact ⟨x, hx, hx0, h x hx hx0⟩
  · rintro ⟨x, hx, hx0, hΓ⟩
    refine ⟨⟨x, hx, hx0⟩, fun x' hx' hx'0 => ?_⟩
    rw [← hΓ]
    exact omegaLim_congr (forward_unique hV hx' hx (hx'0.trans hx0.symm))

theorem stable_iff (hV : ContDiff ℝ 1 (A.h f g)) (Γ : Set (ℝ × ℝ)) (hc : IsCompact Γ) :
    A.IsStable (A.h f g) Γ ↔ B.IsStable (A.bigF f) g Γ := by
  unfold A.IsStable B.IsStable
  simp only [pointwise_iff hV Γ]
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨O, hO, hΓO, hOU⟩ := mem_nhdsSet_iff_exists.mp hU
    obtain ⟨δ, hδ, hth⟩ := hc.exists_thickening_subset_open hO hΓO
    refine ⟨δ ^ 2, by positivity, fun P ⟨Q, hQ, hd⟩ => h P (hOU (hth ?_))⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨Q, hQ, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    unfold B.sqDist at hd
    constructor
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (P.2 - Q.2)]) hδ.le
    · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (P.1 - Q.1)]) hδ.le
  · rintro ⟨δ, hδ, h⟩
    refine ⟨{P | ∃ Q ∈ Γ, B.sqDist P Q < δ}, ?_, fun P hP => h P hP⟩
    have hopen : IsOpen {P : ℝ × ℝ | ∃ Q ∈ Γ, B.sqDist P Q < δ} := by
      rw [show {P : ℝ × ℝ | ∃ Q ∈ Γ, B.sqDist P Q < δ} =
        ⋃ Q ∈ Γ, {P : ℝ × ℝ | B.sqDist P Q < δ} by ext; simp]
      refine isOpen_biUnion fun Q _ => ?_
      unfold B.sqDist
      exact isOpen_lt (by fun_prop) continuous_const
    exact hopen.mem_nhdsSet.mpr fun Q hQ => ⟨Q, hQ, by simpa [B.sqDist] using hδ⟩

end Stab

section Surr

theorem comp_eq_path {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x : ℝ × ℝ} (hx : x ∈ U) :
    connectedComponentIn U x = pathComponentIn U x := by
  apply Subset.antisymm
  · set u := pathComponentIn U x with hu
    set v := ⋃ y ∈ U \ u, pathComponentIn U y with hv
    have huo : IsOpen u := hU.pathComponentIn x
    have hvo : IsOpen v := isOpen_biUnion fun y _ => hU.pathComponentIn y
    have hdisj : Disjoint u v := by
      rw [Set.disjoint_left]
      intro z hz hzv
      simp only [hv, Set.mem_iUnion] at hzv
      obtain ⟨y, ⟨hyU, hyu⟩, hzy⟩ := hzv
      apply hyu
      have e1 := pathComponentIn_congr hz
      have e2 := pathComponentIn_congr hzy
      have : y ∈ pathComponentIn U y := mem_pathComponentIn_self hyU
      rw [← e2, e1] at this
      exact this
    have hcov : connectedComponentIn U x ⊆ u ∪ v := by
      intro z hz
      have hzU : z ∈ U := connectedComponentIn_subset _ _ hz
      by_cases hzu : z ∈ u
      · exact Or.inl hzu
      · exact Or.inr (by simp only [hv, Set.mem_iUnion]; exact ⟨z, ⟨hzU, hzu⟩, mem_pathComponentIn_self hzU⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union huo hvo hdisj hcov
      ⟨x, mem_connectedComponentIn hx, mem_pathComponentIn_self hx⟩
  · exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset

theorem mem_path_iff {U : Set (ℝ × ℝ)} {x z : ℝ × ℝ} :
    z ∈ pathComponentIn U x ↔
      ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = z ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := by
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.extend, γ.continuous_extend.continuousOn, by simp, by simp, fun s hs => ?_⟩
    have : γ.extend s = γ ⟨s, hs⟩ := Path.extend_apply γ hs
    rw [this]; exact hγ _
  · rintro ⟨γ, hc, h0, h1, hU⟩
    refine ⟨⟨⟨fun t : unitInterval => γ t, ?_⟩, by simpa using h0, by simpa using h1⟩, fun t => hU _ t.2⟩
    exact hc.comp_continuous continuous_subtype_val (fun t => t.2)

theorem bounded_iff (S : Set (ℝ × ℝ)) :
    Bornology.IsBounded S ↔ ∃ R : ℝ, ∀ z ∈ S, z.1 ^ 2 + z.2 ^ 2 ≤ R := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2 * C ^ 2, fun z hz => ?_⟩
    have h := hC z hz
    have h1 : |z.1| ≤ C := (le_max_left _ _).trans h
    have h2 : |z.2| ≤ C := (le_max_right _ _).trans h
    have := sq_le_sq' (by linarith [abs_nonneg z.1, neg_abs_le z.1]) (abs_le.mp h1).2
    nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2, mul_self_le_mul_self (abs_nonneg z.1) h1,
      mul_self_le_mul_self (abs_nonneg z.2) h2]
  · rintro ⟨R, hR⟩
    refine ⟨max R 0 + 1, fun z hz => ?_⟩
    have h := hR z hz
    rw [Prod.norm_def, max_le_iff]
    have a1 : |z.1| ≤ max R 0 + 1 := by
      by_contra hlt; push Not at hlt
      nlinarith [sq_abs z.1, le_max_left R 0, le_max_right R 0, sq_nonneg z.2, abs_nonneg z.1]
    have a2 : |z.2| ≤ max R 0 + 1 := by
      by_contra hlt; push Not at hlt
      nlinarith [sq_abs z.2, le_max_left R 0, le_max_right R 0, sq_nonneg z.1, abs_nonneg z.2]
    exact ⟨by simpa using a1, by simpa using a2⟩

theorem surr_iff (Γ : Set (ℝ × ℝ)) (hc : IsCompact Γ) :
    A.SurroundsOrigin Γ ↔ B.Surrounds Γ := by
  unfold A.SurroundsOrigin B.Surrounds
  refine and_congr_right fun h0 => ?_
  have hU : IsOpen Γᶜ := hc.isClosed.isOpen_compl
  have h0' : ((0 : ℝ), (0 : ℝ)) ∈ Γᶜ := h0
  have e : connectedComponentIn Γᶜ ((0 : ℝ × ℝ)) = pathComponentIn Γᶜ (0 : ℝ × ℝ) :=
    comp_eq_path hU h0'
  rw [e, bounded_iff]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun γ hγ hγ0 hΓ => hR _ (mem_path_iff.mpr ⟨γ, hγ, hγ0, rfl, hΓ⟩)⟩
  · rintro ⟨R, hR⟩
    refine ⟨R, fun z hz => ?_⟩
    obtain ⟨γ, hγ, hγ0, hγ1, hΓ⟩ := mem_path_iff.mp hz
    rw [← hγ1]
    exact hR γ hγ hγ0 hΓ

end Surr

end TuriMath.LienardTheorem.Equiv

namespace TuriMath.LienardTheorem

open Filter Set Topology

theorem contDiff_V {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (A.h f g) := by
  have hd : ∀ x, HasDerivAt (A.bigF f) (f x) x := fun x =>
    (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF : ContDiff ℝ 1 (A.bigF f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, ?_⟩
    have : deriv (A.bigF f) = f := funext fun x => (hd x).deriv
    rw [this]; exact hf.continuous
  exact (contDiff_snd.sub (hF.comp contDiff_fst)).prodMk (hg.comp contDiff_fst).neg

theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · intro hA f g hf hg he ho F hgp hlim hp
    have hV := contDiff_V hf hg
    have hlim' : Tendsto (A.bigF f) atTop atTop := by
      rw [tendsto_atTop_atTop]; exact hlim
    obtain ⟨p, hp0, hpr, hpu, hneg, hpos, hmono⟩ := hp
    obtain ⟨Γ, hLC, hun, hst, hsu⟩ := hA f g hf hg he ho hgp hlim'
      ⟨p, hp0, hpr, hpu, hneg, hpos, fun a ha b _ hab => hmono a b (mem_Ioi.mp ha) hab⟩
    have hc := Equiv.compact_of_periodic hLC.1
    exact ⟨Γ, (Equiv.limitCycle_iff hV Γ).mp hLC, (Equiv.stable_iff hV Γ hc).mp hst,
      (Equiv.surr_iff Γ hc).mp hsu,
      fun Γ' h' => hun Γ' ((Equiv.limitCycle_iff hV Γ').mpr h')⟩
  · intro hB f g hf hg he ho hgp hlim hp
    have hV := contDiff_V hf hg
    have hB' := hB f g hf hg he ho
    dsimp only at hB'
    have hlim' : ∀ M : ℝ, ∃ X : ℝ, ∀ x, X ≤ x → M ≤ A.bigF f x := by
      rw [← tendsto_atTop_atTop]; exact hlim
    obtain ⟨p, hp0, hpr, hpu, hneg, hpos, hmono⟩ := hp
    obtain ⟨Γ, hLC, hst, hsu, hun⟩ := hB' hgp hlim'
      ⟨p, hp0, hpr, hpu, hneg, hpos, fun a b ha hab => hmono (mem_Ioi.mpr ha)
        (mem_Ioi.mpr (ha.trans_le hab)) hab⟩
    have hLC' := (Equiv.limitCycle_iff hV Γ).mpr hLC
    have hc := Equiv.compact_of_periodic hLC'.1
    exact ⟨Γ, hLC', fun Γ' h' => hun Γ' ((Equiv.limitCycle_iff hV Γ').mp h'),
      (Equiv.stable_iff hV Γ hc).mpr hst, (Equiv.surr_iff Γ hc).mpr hsu⟩

end TuriMath.LienardTheorem
