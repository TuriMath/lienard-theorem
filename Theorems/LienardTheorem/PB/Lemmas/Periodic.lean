import Mathlib
import Theorems.LienardTheorem.PB.Statement
import Theorems.LienardTheorem.PB.Lemmas.Omega
import Theorems.LienardTheorem.PB.Lemmas.SectionDyn
import Theorems.LienardTheorem.PB.Lemmas.Conn
import Theorems.LienardTheorem.PB.Lemmas.Section

/-!
# Lemma 4, part 3: regular limit points, periodic orbits, and end points of connecting orbits
(TuriMath/poincare-bendixson-theorem#7)

Setting of statement A: `F` is `C¹` on the open `U`, `x` is a forward solution, `Ω = ω(x)` is
compact and inside `U`.  All full solutions below lie in `Ω`.
-/

namespace TuriMath.PoincareBendixson.Lemmas

open Set Filter Topology Metric
open TuriMath.PoincareBendixson.A

variable {F : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ → ℝ × ℝ}

/-- A full solution is a solution on every interval. -/
theorem _root_.TuriMath.PoincareBendixson.A.IsFullSolution.isSolOn {γ : ℝ → ℝ × ℝ} (h : IsFullSolution F U γ) (I : Set ℝ) :
    IsSolOn F γ I := fun t _ => (h t).2.hasDerivWithinAt

theorem _root_.TuriMath.PoincareBendixson.A.IsFullSolution.isForward {γ : ℝ → ℝ × ℝ} (h : IsFullSolution F U γ) :
    IsForwardSolution F U γ := fun t _ => ⟨(h t).1, (h t).2.hasDerivWithinAt⟩

theorem _root_.TuriMath.PoincareBendixson.A.IsFullSolution.shift {γ : ℝ → ℝ × ℝ} (h : IsFullSolution F U γ) (c : ℝ) :
    IsFullSolution F U (fun t => γ (t + c)) := fun t =>
  ⟨(h (t + c)).1, HasDerivAt.comp_add_const t c (h (t + c)).2⟩

/-- Time reversal of a full solution is a full solution of `-F`. -/
theorem _root_.TuriMath.PoincareBendixson.A.IsFullSolution.neg {γ : ℝ → ℝ × ℝ} (h : IsFullSolution F U γ) :
    IsFullSolution (fun z => -F z) U (fun t => γ (-t)) := fun t => by
  refine ⟨(h (-t)).1, ?_⟩
  have := (h (-t)).2.scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using this

/-- If a full solution takes the same value at two times, it is periodic. -/
theorem periodic_of_eq (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {γ : ℝ → ℝ × ℝ}
    (hγ : IsFullSolution F U γ) {s₁ s₂ : ℝ} (_hlt : s₁ < s₂) (he : γ s₁ = γ s₂) :
    Function.Periodic γ (s₂ - s₁) := by
  intro s
  set M := |s| + |s₁| with hM
  have hs : s ∈ Icc (-M) M := ⟨by cases abs_cases s <;> cases abs_cases s₁ <;> linarith,
    by cases abs_cases s <;> cases abs_cases s₁ <;> linarith⟩
  have hs₁ : s₁ ∈ Icc (-M) M := ⟨by cases abs_cases s <;> cases abs_cases s₁ <;> linarith,
    by cases abs_cases s <;> cases abs_cases s₁ <;> linarith⟩
  have := IsSolOn.eqOn_of_eq hU hF hs₁ (hγ.isSolOn (Icc (-M) M)) (fun t _ => (hγ t).1)
    ((hγ.shift (s₂ - s₁)).isSolOn (Icc (-M) M)) (by
      show γ (s₁ + (s₂ - s₁)) = γ s₁
      rw [show s₁ + (s₂ - s₁) = s₂ by ring, he])
  exact this hs

/-- A full solution through a zero of `F` is constant. -/
theorem _root_.TuriMath.PoincareBendixson.A.IsFullSolution.const_of_zero (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {γ : ℝ → ℝ × ℝ}
    (hγ : IsFullSolution F U γ) {s : ℝ} (h0 : F (γ s) = 0) : ∀ t, γ t = γ s := by
  intro t
  set M := |t| + |s|
  have ht : t ∈ Icc (-M) M := ⟨by cases abs_cases t <;> cases abs_cases s <;> linarith,
    by cases abs_cases t <;> cases abs_cases s <;> linarith⟩
  have hs : s ∈ Icc (-M) M := ⟨by cases abs_cases t <;> cases abs_cases s <;> linarith,
    by cases abs_cases t <;> cases abs_cases s <;> linarith⟩
  have hconst : IsSolOn F (fun _ => γ s) (Icc (-M) M) := fun r _ => by
    rw [h0]; exact hasDerivWithinAt_const _ _ _
  have := IsSolOn.eqOn_of_eq hU hF hs (hγ.isSolOn (Icc (-M) M)) (fun r _ => (hγ r).1) hconst rfl
  exact (this ht).symm

/-! ### A regular point in the limit set of a full orbit in `Ω` forces periodicity -/

section Returns

variable (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx : IsForwardSolution F U x)
  (hcomp : IsCompact (omegaLim x)) (hsub : omegaLim x ⊆ U)

include hU hF hx hsub

/-- Forward returns: if `r ∈ ω(γ)` is regular and `γ ⊆ Ω`, then `γ` is at `r` at arbitrarily late
times. -/
theorem returns_forward {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ) (hγΩ : ∀ t, γ t ∈ omegaLim x)
    {r : ℝ × ℝ} (hr : r ∈ omegaLim γ) (hrΩ : r ∈ omegaLim x) (hFr : F r ≠ 0) (N : ℝ) :
    ∃ t, N ≤ t ∧ γ t = r := by
  obtain ⟨ν, σ, a, b, hind, ha, hb, hsec⟩ := exists_section hU hF (hsub hrΩ) hFr
  have hSx : SecData F U x ν σ (ν r) a b :=
    ⟨hU, hF, hx, hind, fun z h1 h2 h3 => (hsec z h1 h2 h3).1, fun z h1 h2 h3 => (hsec z h1 h2 h3).2⟩
  have hSy : SecData F U γ ν σ (ν r) a b :=
    ⟨hU, hF, hγ.isForward, hind, fun z h1 h2 h3 => (hsec z h1 h2 h3).1,
      fun z h1 h2 h3 => (hsec z h1 h2 h3).2⟩
  set η := min (σ r - a) (b - σ r) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨t, ⟨ht0, hν, -, -⟩, hNt, hd⟩ := hSy.exists_crossing_near hr rfl ha hb hη0 N
  have h1 := abs_lt.1 hd
  have h2 : η ≤ σ r - a := min_le_left _ _
  have h3 : η ≤ b - σ r := min_le_right _ _
  refine ⟨t, hNt, ?_⟩
  exact (hSx.omegaLim_subsingleton hrΩ rfl ha hb (hγΩ t) hν (by linarith) (by linarith)).symm

/-- Backward returns for the α-limit set. -/
theorem returns_backward {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ)
    (hγΩ : ∀ t, γ t ∈ omegaLim x)
    {r : ℝ × ℝ} (hr : r ∈ alphaLim γ) (hrΩ : r ∈ omegaLim x) (hFr : F r ≠ 0) (N : ℝ) :
    ∃ t, t ≤ N ∧ γ t = r := by
  obtain ⟨ν, σ, a, b, hind, ha, hb, hsec⟩ := exists_section hU hF (hsub hrΩ) hFr
  have hSx : SecData F U x ν σ (ν r) a b :=
    ⟨hU, hF, hx, hind, fun z h1 h2 h3 => (hsec z h1 h2 h3).1, fun z h1 h2 h3 => (hsec z h1 h2 h3).2⟩
  have hSy : SecData (fun z => -F z) U (fun t => γ (-t)) (-ν) σ (-(ν r)) a b := by
    refine ⟨hU, hF.neg, hγ.neg.isForward, ?_, ?_, ?_⟩
    · intro z h1 h2; exact hind z (by simpa using h1) h2
    · intro z h1 h2 h3
      exact (hsec z (by simpa using h1) h2 h3).1
    · intro z h1 h2 h3
      have := (hsec z (by simpa using h1) h2 h3).2
      simpa using this
  have hr' : r ∈ omegaLim (fun t => γ (-t)) := by
    rw [← alphaLim_eq_omegaLim_neg]; exact hr
  set η := min (σ r - a) (b - σ r) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨t, ⟨ht0, hν, -, -⟩, hNt, hd⟩ :=
    hSy.exists_crossing_near hr' (by simp) ha hb hη0 (-N)
  have hν' : ν (γ (-t)) = ν r := by simpa using hν
  have h1 := abs_lt.1 hd
  have h2 : η ≤ σ r - a := min_le_left _ _
  have h3 : η ≤ b - σ r := min_le_right _ _
  refine ⟨-t, by linarith, ?_⟩
  exact (hSx.omegaLim_subsingleton hrΩ rfl ha hb (hγΩ (-t)) hν' (by linarith) (by linarith)).symm

omit hU hF hx hsub in
/-- A constant curve is not a solution through a regular point. -/
theorem not_const_of_regular {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ) {s : ℝ}
    (hFr : F (γ s) ≠ 0) : ∃ s' t', γ s' ≠ γ t' := by
  by_contra h
  have hc : γ = fun _ => γ s := funext fun t => by
    by_contra hh; exact h ⟨t, s, hh⟩
  have h1 := (hγ s).2
  rw [hc] at h1
  exact hFr (h1.unique (hasDerivAt_const s (γ s)))

include hcomp in
/-- **A regular point in the ω- or α-limit set of a full orbit in `Ω` forces periodicity.** -/
theorem periodic_of_regular_limit {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ)
    (hγΩ : ∀ t, γ t ∈ omegaLim x) {r : ℝ × ℝ} (hr : r ∈ omegaLim γ ∨ r ∈ alphaLim γ)
    (hFr : F r ≠ 0) :
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ s t : ℝ, γ s ≠ γ t := by
  have hcl := omegaLim_subset_of_forall_mem hcomp.isClosed hγΩ
  have hrΩ : r ∈ omegaLim x := by
    rcases hr with h | h
    · exact hcl.1 h
    · exact hcl.2 h
  -- two distinct times with value `r`
  obtain ⟨s₁, s₂, hlt, he1, he2⟩ : ∃ s₁ s₂, s₁ < s₂ ∧ γ s₁ = r ∧ γ s₂ = r := by
    rcases hr with h | h
    · obtain ⟨t₁, -, h1⟩ := returns_forward hU hF hx hsub hγ hγΩ h hrΩ hFr 0
      obtain ⟨t₂, h2, h2'⟩ := returns_forward hU hF hx hsub hγ hγΩ h hrΩ hFr (t₁ + 1)
      exact ⟨t₁, t₂, by linarith, h1, h2'⟩
    · obtain ⟨t₁, -, h1⟩ := returns_backward hU hF hx hsub hγ hγΩ h hrΩ hFr 0
      obtain ⟨t₂, h2, h2'⟩ := returns_backward hU hF hx hsub hγ hγΩ h hrΩ hFr (t₁ - 1)
      exact ⟨t₂, t₁, by linarith, h2', h1⟩
  refine ⟨⟨s₂ - s₁, by linarith, periodic_of_eq hU hF hγ hlt (he1.trans he2.symm)⟩, ?_⟩
  exact not_const_of_regular hγ (s := s₁) (by rw [he1]; exact hFr)

end Returns

/-! ### The limit set equals a periodic orbit in `Ω` -/

section Orbit

variable (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx : IsForwardSolution F U x)
  (hcomp : IsCompact (omegaLim x)) (hsub : omegaLim x ⊆ U)

include hU hF hx hcomp hsub

/-- **If a non-constant periodic full solution lies in `Ω`, then `Ω` is exactly its orbit.** -/
theorem omegaLim_eq_range_of_periodic {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ)
    (hγΩ : ∀ t, γ t ∈ omegaLim x) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hnc : ∃ s t : ℝ, γ s ≠ γ t) : omegaLim x = range γ := by
  set Ω := omegaLim x with hΩ
  have hxc : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).2.continuousWithinAt
  have hconn : IsPreconnected Ω := isPreconnected_omegaLim hxc hcomp
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).2.continuousAt
  have hΓc : IsClosed (range γ) :=
    (hper.compact_of_continuous hT.ne' hγc).isClosed
  have hΓΩ : range γ ⊆ Ω := by rintro _ ⟨t, rfl⟩; exact hγΩ t
  -- every point of the orbit is regular
  have hreg : ∀ q ∈ range γ, F q ≠ 0 := by
    rintro _ ⟨s, rfl⟩ h0
    obtain ⟨s', t', hne⟩ := hnc
    exact hne ((hγ.const_of_zero hU hF h0 s').trans (hγ.const_of_zero hU hF h0 t').symm)
  -- the orbit is relatively open in `Ω`
  have hopen : ∀ q ∈ range γ, ∃ ρ > 0, ball q ρ ∩ Ω ⊆ range γ := by
    intro q hq
    obtain ⟨sq, rfl⟩ := hq
    have hqΩ := hγΩ sq
    have hqU := hsub hqΩ
    obtain ⟨ν, σ, a, b, hind, ha, hb, hsec⟩ := exists_section hU hF hqU (hreg _ ⟨sq, rfl⟩)
    have hSx : SecData F U x ν σ (ν (γ sq)) a b :=
      ⟨hU, hF, hx, hind, fun z h1 h2 h3 => (hsec z h1 h2 h3).1,
        fun z h1 h2 h3 => (hsec z h1 h2 h3).2⟩
    have hpos : 0 < ν (F (γ sq)) := (hsec _ rfl ha.le hb.le).2
    set η := min (σ (γ sq) - a) (b - σ (γ sq)) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    obtain ⟨ε, hε, ρ, hρ, H⟩ := exists_cross_near hU hF hqU ν σ hpos hη0
    refine ⟨ρ, hρ, fun z ⟨hzb, hzΩ⟩ => ?_⟩
    obtain ⟨y, hy0, hy, hyU, τ, hτ, hτc, hτσ⟩ := H z hzb
    have hyΩ : ∀ t ∈ Icc (-ε) ε, y t ∈ Ω :=
      omegaLim_invariant hU hF hx (t₀ := 0) ⟨by linarith, hε.le⟩ hy hyU (by rw [hy0]; exact hzΩ)
    have h1 := abs_lt.1 hτσ
    have h2 : η ≤ σ (γ sq) - a := min_le_left _ _
    have h3 : η ≤ b - σ (γ sq) := min_le_right _ _
    have hyq : y τ = γ sq :=
      hSx.omegaLim_subsingleton (hyΩ τ hτ) hτc (by linarith) (by linarith) hqΩ rfl ha hb
    -- uniqueness: `y` is the shifted orbit
    have hv := IsSolOn.eqOn_of_eq hU hF (t₀ := τ) hτ
      ((hγ.shift (sq - τ)).isSolOn (Icc (-ε) ε)) (fun t _ => (hγ _).1) hy
      (by show y τ = γ (τ + (sq - τ)); rw [show τ + (sq - τ) = sq by ring]; exact hyq)
    have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
    refine ⟨0 + (sq - τ), ?_⟩
    have := hv h0
    rw [hy0] at this
    exact this.symm
  -- connectedness
  choose! ρ hρ hρsub using hopen
  have hu : IsOpen (⋃ q ∈ range γ, ball q (ρ q)) := isOpen_biUnion fun q _ => isOpen_ball
  have hv : IsOpen (range γ)ᶜ := hΓc.isOpen_compl
  have hcov : Ω ⊆ (⋃ q ∈ range γ, ball q (ρ q)) ∪ (range γ)ᶜ := by
    intro z hz
    by_cases hzΓ : z ∈ range γ
    · exact Or.inl (mem_biUnion hzΓ (mem_ball_self (hρ z hzΓ)))
    · exact Or.inr hzΓ
  have hne1 : (Ω ∩ ⋃ q ∈ range γ, ball q (ρ q)).Nonempty := by
    obtain ⟨z, hz⟩ := (range_nonempty γ)
    exact ⟨z, hΓΩ hz, mem_biUnion hz (mem_ball_self (hρ z hz))⟩
  refine Subset.antisymm ?_ hΓΩ
  intro z hz
  by_contra hzΓ
  have hne2 : (Ω ∩ (range γ)ᶜ).Nonempty := ⟨z, hz, hzΓ⟩
  obtain ⟨w, hwΩ, hwu, hwv⟩ := hconn _ _ hu hv hcov hne1 hne2
  obtain ⟨q, hq, hwb⟩ := mem_iUnion₂.1 hwu
  exact hwv (hρsub q hq ⟨hwb, hwΩ⟩)

end Orbit

/-! ### Connecting orbits: both ends are single fixed points -/

section Ends

variable (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx : IsForwardSolution F U x)
  (hcomp : IsCompact (omegaLim x)) (hsub : omegaLim x ⊆ U)

include hU hF hx hcomp hsub

/-- If `Ω` has finitely many fixed points and contains no periodic orbit, then every full orbit
in `Ω` has a single fixed point as ω-limit and as α-limit. -/
theorem ends_of_no_periodic
    (hfin : {p | p ∈ omegaLim x ∧ F p = 0}.Finite)
    (hnoper : ¬ ∃ γ : ℝ → ℝ × ℝ, IsFullSolution F U γ ∧ (∀ t, γ t ∈ omegaLim x) ∧
      (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ s t : ℝ, γ s ≠ γ t)
    {γ : ℝ → ℝ × ℝ} (hγ : IsFullSolution F U γ) (hγΩ : ∀ t, γ t ∈ omegaLim x) :
    ∃ e₁ ∈ {p | p ∈ omegaLim x ∧ F p = 0}, ∃ e₂ ∈ {p | p ∈ omegaLim x ∧ F p = 0},
      alphaLim γ = {e₁} ∧ omegaLim γ = {e₂} := by
  have hcl := omegaLim_subset_of_forall_mem hcomp.isClosed hγΩ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).2.continuousAt
  -- every limit point is a fixed point
  have hfix : ∀ r, (r ∈ omegaLim γ ∨ r ∈ alphaLim γ) → r ∈ {p | p ∈ omegaLim x ∧ F p = 0} := by
    intro r hr
    have hrΩ : r ∈ omegaLim x := by
      rcases hr with h | h
      · exact hcl.1 h
      · exact hcl.2 h
    refine ⟨hrΩ, ?_⟩
    by_contra hFr
    exact hnoper ⟨γ, hγ, hγΩ, periodic_of_regular_limit hU hF hx hcomp hsub hγ hγΩ hr hFr⟩
  -- a single-point lemma for ω-limits of curves in `Ω`
  have key : ∀ y : ℝ → ℝ × ℝ, Continuous y → (∀ t, y t ∈ omegaLim x) →
      omegaLim y ⊆ {p | p ∈ omegaLim x ∧ F p = 0} → ∃ e ∈ {p | p ∈ omegaLim x ∧ F p = 0},
        omegaLim y = {e} := by
    intro y hyc hyΩ hyE
    have hsubΩ : omegaLim y ⊆ omegaLim x := (omegaLim_subset_of_forall_mem hcomp.isClosed hyΩ).1
    have hclosed : IsClosed (omegaLim y) := isClosed_omegaLimit _ _ _
    have hcy : IsCompact (omegaLim y) := hcomp.of_isClosed_subset hclosed hsubΩ
    have hpc : IsPreconnected (omegaLim y) := isPreconnected_omegaLim hyc.continuousOn hcy
    have hne : (omegaLim y).Nonempty := by
      have hle : Filter.map y atTop ≤ 𝓟 (omegaLim x) :=
        Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' hyΩ))
      obtain ⟨p, -, hp⟩ := hcomp.exists_mapClusterPt hle
      exact ⟨p, (mem_omegaLim_iff y p).2 hp⟩
    obtain ⟨e, he⟩ := eq_singleton_of_preconnected_finite hfin hyE hne hpc
    exact ⟨e, hyE (he ▸ rfl : e ∈ omegaLim y), he⟩
  obtain ⟨e₂, he₂, h₂⟩ := key γ hγc hγΩ fun r hr => hfix r (Or.inl hr)
  obtain ⟨e₁, he₁, h₁⟩ := key (fun t => γ (-t)) (hγc.comp continuous_neg) (fun t => hγΩ (-t))
    (fun r hr => hfix r (Or.inr (by rw [alphaLim_eq_omegaLim_neg]; exact hr)))
  exact ⟨e₁, he₁, e₂, he₂, by rw [alphaLim_eq_omegaLim_neg]; exact h₁, h₂⟩

end Ends

end TuriMath.PoincareBendixson.Lemmas
