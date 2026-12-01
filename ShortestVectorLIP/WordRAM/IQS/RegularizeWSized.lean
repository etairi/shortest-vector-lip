import ShortestVectorLIP.WordRAM.IQS.RegularizeW7
import ShortestVectorLIP.WordRAM.IQS.SizedMinorW

/-!
# [IQS18] on the word RAM, VIII (continued): `SizedMinorW` as a code of `SizedMinorSpec`

The program `SizedMinorW.program` (a nonsingular minor of prescribed size, `iqsSizedMinor MaxMinorFinder.bareiss`)
packaged as a code of the contract `SizedMinorSpec` of `RegularizeW.lean`: **`SizedMinorSpec.ofW`**, whose single bound
on instructions and cells is `SizedMinorW.time + SizedMinorW.alloc`. With it, `RegularizeW.regularizeSpecW RU` is a code
of `RegularizeSpec` for every code `RU` of `RoundUpRankSpec`. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-- **`SizedMinorW` as a code of `SizedMinorSpec`**: the bound on instructions and cells is
`SizedMinorW.time m n b + SizedMinorW.alloc m n b`. -/
def SizedMinorSpec.ofW : SizedMinorSpec where
  program := SizedMinorW.program
  time := fun m n b => SizedMinorW.time m n b + SizedMinorW.alloc m n b
  time_mono := fun hm hn hb => Nat.add_le_add (SizedMinorW.time_mono hm hn hb) (SizedMinorW.alloc_mono hm hn hb)
  C := 74810
  eM := 1
  eN := 6
  eB := 2
  time_le := fun m n b => by
    calc SizedMinorW.time m n b + SizedMinorW.alloc m n b
        ≤ 72200 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 + 2610 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 :=
          Nat.add_le_add (SizedMinorW.time_le m n b) (SizedMinorW.alloc_le m n b)
      _ = 74810 * (m + 1) ^ 1 * (n + 1) ^ 6 * (b + 1) ^ 2 := by ring
  exec := by
    intro w hw x α β _ _ _ _ M s b F PM hbeta hhalf hf hpm hps hM hb hfit
    obtain ⟨y, hy, hrec, -, hlo, hhi, hmem, hβ, hh, hpm', hps'⟩ :=
      SizedMinorW.exec hw x hbeta hhalf hf hps (by rw [show x.regs SizedMinorW.pm = PM from hpm]; exact hM) hb
        (hfit.of_le (by omega))
    have hhi' : y.regs smFrontier ≤ F + SizedMinorW.alloc (FinEnum.card α) (FinEnum.card β) b := hhi
    exact ⟨y, hy.mono (by omega), hrec, hlo, by omega, hmem, hβ, hh, hpm'.trans hpm, hps'⟩

namespace RegularizeW

/-- **The window loop on the word RAM as a code of `RegularizeSpec`** with the minors of `SizedMinorW`, for every code
`RU` of `RoundUpRankSpec`. -/
def regularizeSpecW (RU : RoundUpRankSpec) : RegularizeSpec := regularizeSpec RU SizedMinorSpec.ofW

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
