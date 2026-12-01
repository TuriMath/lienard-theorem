import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Lemmas.Bounded
import Theorems.LienardTheorem.Lemmas.GlobalLipschitz

/-!
# Lemma 3: global existence and boundedness of forward orbits

For `f`, `g` as in `A.Statement` (only `f` even and continuous, `g` odd, `C¹`, `g > 0` on `x > 0`
and `F → ∞` are used):

* `forward_solution_bounded`: every forward solution is bounded;
* `exists_forward_solution`: from every point there is a forward solution (for all `t ≥ 0`).

Existence: cut the field off outside a box (making it globally Lipschitz and bounded), solve
globally (`exists_forward_solution` in `GlobalLipschitz`), and use the a priori bound
(`forward_bound`) to show the solution never reaches the cut-off region.
-/

open Filter Set Topology
open scoped NNReal

namespace TuriMath.LienardTheorem.Lemma3

open TuriMath.LienardTheorem.A

variable {f g : ℝ → ℝ}

lemma h_contDiff (hf : Continuous f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (h f g) := by
  have hF : ContDiff ℝ 1 (bigF f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (bigF_hasDerivAt hf x).differentiableAt, ?_⟩
    have : deriv (bigF f) = f := funext fun x => (bigF_hasDerivAt hf x).deriv
    rw [this]; exact hf
  unfold h
  exact (contDiff_snd.sub (hF.comp contDiff_fst)).prodMk (hg.comp contDiff_fst).neg

/-- Clamp to `[-R, R]`. -/
def cl (R : ℝ) (s : ℝ) : ℝ := max (-R) (min R s)

/-- Clamp both coordinates. -/
def clp (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (cl R z.1, cl R z.2)

lemma cl_lip (R : ℝ) : LipschitzWith 1 (cl R) :=
  (LipschitzWith.id.const_min R).const_max (-R)

lemma clp_lip (R : ℝ) : LipschitzWith 1 (clp R) :=
  by
  have := ((cl_lip R).comp LipschitzWith.prod_fst).prodMk ((cl_lip R).comp LipschitzWith.prod_snd)
  simp only [max_self, mul_one] at this
  exact this

lemma cl_mem {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : cl R s ∈ Icc (-R) R := by
  unfold cl
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma cl_of_abs_le {R s : ℝ} (hs : |s| ≤ R) : cl R s = s := by
  unfold cl
  rw [abs_le] at hs
  rw [min_eq_right hs.2, max_eq_right hs.1]

lemma clp_of_abs_le {R : ℝ} {z : ℝ × ℝ} (h1 : |z.1| ≤ R) (h2 : |z.2| ≤ R) : clp R z = z := by
  unfold clp; rw [cl_of_abs_le h1, cl_of_abs_le h2]

lemma exists_cutoff (hf : Continuous f) (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (K L : ℝ≥0), LipschitzWith K (h f g ∘ clp R) ∧ ∀ z, ‖(h f g ∘ clp R) z‖ ≤ L := by
  have hh := h_contDiff hf hg
  set Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hmaps : ∀ z, clp R z ∈ Q := fun z => ⟨cl_mem hR _, cl_mem hR _⟩
  obtain ⟨K, hK⟩ := (hh.locallyLipschitz.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact
    hQc
  obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn hh.continuous.continuousOn
  refine ⟨K, C.toNNReal, LipschitzWith.of_dist_le_mul fun a b => ?_, fun z => ?_⟩
  · have h1 := hK.dist_le_mul _ (hmaps a) _ (hmaps b)
    have h2 := (clp_lip R).dist_le_mul a b
    simp only [NNReal.coe_one, one_mul] at h2
    simp only [Function.comp]
    calc _ ≤ K * dist (clp R a) (clp R b) := h1
      _ ≤ K * dist a b := by gcongr
  exact (hC _ (hmaps z)).trans (Real.le_coe_toNNReal C)


/-- Exit argument: a solution of the cut-off system that starts inside the a priori bound never
leaves the box of radius `R + 1`, hence stays within radius `R`. -/
lemma stays_in_box {R : ℝ} {z0 : ℝ × ℝ}
    (hbound : ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt z (h f g (z t)) t) → z 0 = z0 →
      ∀ t ∈ Icc 0 T, |(z t).1| ≤ R ∧ |(z t).2| ≤ R)
    {z : ℝ → ℝ × ℝ} (hz0 : z 0 = z0) (hzc : ContinuousOn z (Ici 0))
    (hzd : ∀ t : ℝ, 0 < t → HasDerivAt z (h f g (clp (R + 1) (z t))) t) :
    ∀ t : ℝ, 0 ≤ t → |(z t).1| ≤ R ∧ |(z t).2| ≤ R := by
  intro T hT
  set Qb : Set (ℝ × ℝ) := {w | |w.1| ≤ R + 1 ∧ |w.2| ≤ R + 1} with hQb
  have hQbc : IsClosed Qb :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  -- if `z` is in the box on `[0,t0]`, it solves the original system there, so it is in the ball
  have key : ∀ t0 : ℝ, 0 ≤ t0 → (∀ u ∈ Icc 0 t0, z u ∈ Qb) →
      ∀ u ∈ Icc 0 t0, |(z u).1| ≤ R ∧ |(z u).2| ≤ R := by
    intro t0 ht0 hin
    refine hbound t0 z (hzc.mono (Icc_subset_Ici_self)) (fun u hu => ?_) hz0
    have := hzd u hu.1
    rwa [clp_of_abs_le (by linarith [(hin u ⟨hu.1.le, hu.2.le⟩).1]) (by linarith [(hin u ⟨hu.1.le, hu.2.le⟩).2])] at this
  have hb0 : |(z 0).1| ≤ R ∧ |(z 0).2| ≤ R :=
    hbound 0 z (hzc.mono (Icc_subset_Ici_self)) (fun u hu => absurd hu.2 (by linarith [hu.1]))
      hz0 0 ⟨le_rfl, le_rfl⟩
  set S : Set ℝ := {t | t ∈ Icc 0 T ∧ ∀ u ∈ Icc 0 t, z u ∈ Qb} with hS
  have hz0Q : z 0 ∈ Qb := ⟨by linarith [hb0.1], by linarith [hb0.2]⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, fun u hu => by
    have : u = 0 := le_antisymm hu.2 hu.1
    rw [this]; exact hz0Q⟩
  have hbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set T0 := sSup S with hT0
  have hT0T : T0 ≤ T := csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2
  have hT00 : 0 ≤ T0 := le_csSup hbdd h0S
  have hA : ∀ u ∈ Ico 0 T0, z u ∈ Qb := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2
    exact ht.2 u ⟨hu.1, hut.le⟩
  have hAll : ∀ u ∈ Icc 0 T0, z u ∈ Qb := by
    intro u hu
    rcases hu.2.eq_or_lt with h | h
    · by_cases h0 : T0 = 0
      · have : u = 0 := by rw [h, h0]
        rw [this]; exact hz0Q
      · have hcl : IsClosed (Icc 0 T ∩ z ⁻¹' Qb) :=
          (hzc.mono (Icc_subset_Ici_self)).preimage_isClosed_of_isClosed isClosed_Icc hQbc
        have hsub : Ico 0 T0 ⊆ Icc 0 T ∩ z ⁻¹' Qb :=
          fun v hv => ⟨⟨hv.1, hv.2.le.trans hT0T⟩, hA v hv⟩
        have := closure_minimal hsub hcl
        rw [closure_Ico (Ne.symm h0)] at this
        rw [h]; exact (this ⟨hT00, le_rfl⟩).2
    · exact hA u ⟨hu.1, h⟩
  have hT0S : T0 ∈ S := ⟨⟨hT00, hT0T⟩, hAll⟩
  have hR0 := key T0 hT00 hAll
  have hEq : T0 = T := by
    by_contra hne
    have hlt : T0 < T := lt_of_le_of_ne hT0T hne
    have hU : {w : ℝ × ℝ | |w.1| < R + 1 ∧ |w.2| < R + 1} ∈ 𝓝 (z T0) := by
      refine IsOpen.mem_nhds ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)) ?_
      exact ⟨by linarith [(hR0 T0 ⟨hT00, le_rfl⟩).1], by linarith [(hR0 T0 ⟨hT00, le_rfl⟩).2]⟩
    have hev := (hzc T0 hT00).eventually hU
    have hev' : ∀ᶠ u in 𝓝[Ici T0] T0, z u ∈ {w : ℝ × ℝ | |w.1| < R + 1 ∧ |w.2| < R + 1} :=
      (nhdsWithin_mono T0 (Ici_subset_Ici.2 hT00)) hev
    obtain ⟨u', hu', hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset.1 hev')
    set t1 := min T ((T0 + u') / 2) with ht1
    have ht1T0 : T0 < t1 := lt_min hlt (by linarith [hu'.out])
    have ht1S : t1 ∈ S := by
      refine ⟨⟨hT00.trans ht1T0.le, min_le_left _ _⟩, fun u hu => ?_⟩
      rcases le_or_gt u T0 with h | h
      · exact hAll u ⟨hu.1, h⟩
      · have : u ∈ Ico T0 u' := ⟨h.le, by
          have := min_le_right T ((T0 + u') / 2)
          linarith [hu.2, hu'.out]⟩
        have := hsub this
        exact ⟨this.1.le, this.2.le⟩
    exact absurd (le_csSup hbdd ht1S) (not_le.2 ht1T0)
  exact hR0 T ⟨hT, hEq.ge⟩

/-- **Global existence.** From every point there is a solution for all `t ≥ 0`. -/
theorem exists_forward_solution (hf : Continuous f) (hg : ContDiff ℝ 1 g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    (hFt : Tendsto (bigF f) atTop atTop) (z0 : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, IsForwardSolution (h f g) x ∧ x 0 = z0 := by
  obtain ⟨R, hR⟩ := forward_bound hf hg.continuous hfe hgo hgp hFt z0
  have hbound : ∀ (T : ℝ) (z : ℝ → ℝ × ℝ), ContinuousOn z (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt z (h f g (z t)) t) → z 0 = z0 →
      ∀ t ∈ Icc 0 T, |(z t).1| ≤ |R| ∧ |(z t).2| ≤ |R| := fun T z h1 h2 h3 t ht =>
    ⟨(hR T z h1 h2 h3 t ht).1.trans (le_abs_self R), (hR T z h1 h2 h3 t ht).2.trans (le_abs_self R)⟩
  obtain ⟨K, L, hK, hL⟩ := exists_cutoff hf hg (R := |R| + 1) (by positivity)
  obtain ⟨z, hz0, hzd⟩ := exists_forward_solution_of_lipschitz hK hL z0
  have hzc : ContinuousOn z (Ici 0) := fun t ht => (hzd t ht).continuousWithinAt
  have hbox := stays_in_box hbound hz0 hzc (fun t ht => by
    have := (hzd t ht.le).hasDerivAt (Ici_mem_nhds ht)
    simpa [Function.comp] using this)
  refine ⟨z, fun t ht => ?_, hz0⟩
  have := hzd t ht
  have hcl : clp (|R| + 1) (z t) = z t :=
    clp_of_abs_le (by linarith [(hbox t ht).1]) (by linarith [(hbox t ht).2])
  simpa only [Function.comp, hcl] using this


/-- **Boundedness.** Every forward solution is bounded for `t ≥ 0`. -/
theorem forward_solution_bounded (hf : Continuous f) (hg : Continuous g)
    (hfe : Function.Even f) (hgo : Function.Odd g) (hgp : ∀ x : ℝ, 0 < x → 0 < g x)
    (hFt : Tendsto (bigF f) atTop atTop) {x : ℝ → ℝ × ℝ} (hx : IsForwardSolution (h f g) x) :
    ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R := by
  obtain ⟨R, hR⟩ := forward_bound hf hg hfe hgo hgp hFt (x 0)
  refine ⟨R, fun t ht => ?_⟩
  have hc : ContinuousOn x (Icc 0 t) := fun s hs => (hx s hs.1).continuousWithinAt.mono
    Icc_subset_Ici_self
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt x (h f g (x s)) s := fun s hs =>
    (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have := hR t x hc hd rfl t ⟨ht, le_rfl⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le this.1 this.2

end TuriMath.LienardTheorem.Lemma3
