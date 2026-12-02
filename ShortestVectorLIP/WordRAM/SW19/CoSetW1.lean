import ShortestVectorLIP.WordRAM.SW19.CoSetResume
import ShortestVectorLIP.WordRAM.SW19.CoSetStart8

/-!
# [SW19, Lemma 15] on the word RAM: embedding register files of CL_Set (M9, W5)

The transitions of CL_Set (`setTrans`, `WordRAM/SW19/CoSetW.lean`) run the first transition and the
resumption on one register file; each was written on its own (`7 + a` registers, the seven roles of
the W-API first). `CoSet.regEmb` embeds `7 + a` registers into `7 + b` (`a ≤ b`) keeping the roles,
and `CoSet.citedRun_regEmb` transfers the contract shape of `ProcTrans` along it. It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-- The embedding of `7 + a` registers into `7 + b`, `a ≤ b`, keeping the roles. -/
def regEmb {a b : ℕ} (h : a ≤ b) : Fin (7 + a) → Fin (7 + b) := Fin.castLE (by omega)

theorem regEmb_injective {a b : ℕ} (h : a ≤ b) : (regEmb h).Injective :=
  Fin.castLE_injective _

/-- **The contract shape of `ProcTrans` along the embedding of register files.** -/
theorem citedRun_regEmb {a b w : ℕ} (h : a ≤ b) {code : Code .standard (7 + a)} {x : Data (7 + b)}
    {f T : ℕ} {P : (ℕ → ℕ) → ℕ → ℕ → Prop}
    (hrun : CitedRun w code (x.comap (regEmb h)) coFr [coEnv, coBeta, coHalf] f T
      fun y => P y.mem (y.regs coRes) (y.regs coFr)) :
    CitedRun w (code.rename (regEmb h)) x coFr [coEnv, coBeta, coHalf] f T
      fun y => P y.mem (y.regs coRes) (y.regs coFr) := by
  obtain ⟨y, hy, hP, h1, h2, h3, h4⟩ := hrun
  obtain ⟨z, hz, ⟨hP', h1', h2', h3', h4'⟩, -⟩ :=
    ExecWithin.rename_post (regEmb_injective h) (Q := fun y : Data (7 + a) =>
      P y.mem (y.regs coRes) (y.regs coFr) ∧ f ≤ y.regs coFr ∧ y.regs coFr ≤ f + T ∧
        (∀ c < f, y.mem c = x.mem c) ∧
        ∀ i ∈ [(coEnv : Fin (7 + a)), coBeta, coHalf], y.regs i = (x.comap (regEmb h)).regs i)
      ⟨y, hy, hP, h1, h2, h3, h4⟩
  refine ⟨z, hz, hP', h1', h2', h3', fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h4' coEnv (by simp)
  · exact h4' coBeta (by simp)
  · exact h4' coHalf (by simp)

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
