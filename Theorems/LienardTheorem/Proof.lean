import Mathlib
import Theorems.LienardTheorem.A
import Theorems.LienardTheorem.Lemmas.Unique
import Theorems.LienardTheorem.Lemmas.Surround

/-!
# Liénard's theorem: proof of statement A

Assembly (Perko §3.8, Thm 1, without `F'(0) < 0` and with `F` only non-decreasing beyond `p`):
* existence of a limit cycle `Γ`: Lemma 5 (`Lemma5.exists_limitCycle`), from Poincaré–Bendixson
  (Lemma 1), boundedness (Lemma 3) and the origin repelling (Lemma 4);
* uniqueness: every limit cycle is a periodic orbit, and there is at most one
  (`Lemma6.periodic_unique`);
* stability: every forward orbit off the origin has ω-limit `Γ`
  (`Lemma6.omegaLim_eq_of_periodic`), so the neighbourhood `ℝ² \ {0}` of `Γ` works; forward
  solutions exist for all time (`Lemma3.exists_forward_solution`);
* surrounding the origin: `Lemma5.surrounds`.
-/

open Filter Set Topology

namespace TuriMath.LienardTheorem

open TuriMath.LienardTheorem.A

theorem main : A.Statement := by
  intro f g hf hg hfe hgo hgp hFt hp'
  obtain ⟨p, hp, hp0, -, hneg, hpos, hmono⟩ := hp'
  have H : Lemma6.Hyp f g p := ⟨hf, hg, hfe, hgo, hgp, hFt, hp, hp0, hneg, hpos, hmono⟩
  obtain ⟨Γ, hLC⟩ := Lemma5.exists_limitCycle hf hg hfe hgo hgp hFt hp hneg
  obtain ⟨γ, hγ, ⟨T, hT, hper⟩, hnc, rfl⟩ := hLC.1
  have hsur := Lemma5.surrounds hg hfe hgo hgp hp hneg hγ hT hper hnc
  refine ⟨range γ, hLC, ?_, ?_, hsur⟩
  · rintro Γ' ⟨⟨γ', hγ', ⟨T', hT', hper'⟩, hnc', rfl⟩, -⟩
    exact Lemma6.periodic_unique H hγ' hT' hper' hnc' hγ hT hper hnc
  · refine ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhdsSet.2 fun q hq h0 => hsur.1 (h0 ▸ hq),
      fun z hz => ⟨Lemma3.exists_forward_solution hf.continuous hg hfe hgo hgp hFt z, ?_⟩⟩
    intro x hx hx0
    exact Lemma6.omegaLim_eq_of_periodic H hγ hT hper hnc hx (hx0 ▸ hz)

end TuriMath.LienardTheorem
