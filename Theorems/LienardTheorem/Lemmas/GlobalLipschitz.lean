import Mathlib

/-!
# Global forward solutions for globally Lipschitz bounded autonomous fields on `ℝ × ℝ`

Picard–Lindelöf on `[0, n]` for each `n` (the radius `L * n` makes the ball condition hold), glued
using uniqueness.
-/

open Filter Set Topology Metric
open scoped NNReal

namespace TuriMath.LienardTheorem.Lemma3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma exists_on_Icc {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v) {L : ℝ≥0}
    (hL : ∀ z, ‖v z‖ ≤ L) (z0 : E) (n : ℕ) :
    ∃ α : ℝ → E, α 0 = z0 ∧ ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (v (α t)) (Icc 0 n) t := by
  have hPL : IsPicardLindelof (fun (_ : ℝ) => v) (tmin := 0) (tmax := (n : ℝ))
      ⟨0, le_rfl, n.cast_nonneg⟩ z0 (L * n) 0 L K :=
    IsPicardLindelof.of_time_independent (fun x _ => hL x) (hK.lipschitzOnWith) (by
      simp)
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := z0) (by simp)
  exact ⟨α, hα0, hα⟩

/-- A globally Lipschitz bounded autonomous field has a forward solution from every point. -/
theorem exists_forward_solution_of_lipschitz {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v) {L : ℝ≥0}
    (hL : ∀ z, ‖v z‖ ≤ L) (z0 : E) :
    ∃ z : ℝ → E, z 0 = z0 ∧ ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt z (v (z t)) (Ici 0) t := by
  choose α hα0 hαd using exists_on_Icc hK hL z0
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, α m t = α n t := by
    intro m n hmn t ht
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hnm : ∀ t ∈ Ico (0 : ℝ) m, t ∈ Icc (0 : ℝ) n := fun t ht => ⟨ht.1, ht.2.le.trans hmn'⟩
    have hnm' : ∀ t ∈ Icc (0 : ℝ) m, t ∈ Icc (0 : ℝ) n := fun t ht => ⟨ht.1, ht.2.trans hmn'⟩
    have key : EqOn (α m) (α n) (Icc 0 m) :=
      ODE_solution_unique (v := fun _ => v) (K := K) (fun _ => hK) (a := 0) (b := (m : ℝ))
        (f := α m) (g := α n)
        (fun t ht => (hαd m t ht).continuousWithinAt)
        (fun t ht => (hαd m t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht => (hαd n t (hnm' t ht)).continuousWithinAt.mono (Icc_subset_Icc le_rfl hmn'))
        (fun t ht => (hαd n t (hnm t ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hmn'⟩))
        (by rw [hα0, hα0])
    exact key ht
  have hz : ∀ s : ℝ, 0 ≤ s → ∀ N : ℕ, s ≤ N → α ⌈s⌉₊ s = α N s := fun s hs N hN =>
    hcompat _ _ (Nat.ceil_le.2 hN) s ⟨hs, Nat.le_ceil s⟩
  refine ⟨fun t => α ⌈t⌉₊ t, by simp [hα0], fun t ht => ?_⟩
  set N : ℕ := ⌈t⌉₊ + 1 with hN
  have htN : t < N := by
    have := Nat.le_ceil t
    rw [hN]; push_cast; linarith
  have hnhds : Icc (0 : ℝ) N ∈ 𝓝[Ici 0] t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htN)) fun s hs => ⟨hs.1, hs.2.le⟩
  have hd := (hαd N t ⟨ht, htN.le⟩).mono_of_mem_nhdsWithin hnhds
  have heq : (fun s => α ⌈s⌉₊ s) =ᶠ[𝓝[Ici 0] t] α N := by
    filter_upwards [hnhds] with s hs
    exact hz s hs.1 N hs.2
  have hx : α ⌈t⌉₊ t = α N t := hz t ht N htN.le
  have := hd.congr_of_eventuallyEq heq hx
  simpa only [hx] using this

end TuriMath.LienardTheorem.Lemma3
