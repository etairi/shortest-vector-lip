import ShortestVectorLIP.WordRAM.IQS.IqsTopCost
import ShortestVectorLIP.WordRAM.IQS.ProjOut2

/-!
# [IQS18] on the word RAM: the code of the shrunk-subspace oracle with its projector

This module instantiates the contract `ProjOutSpec` of the projector (`IqsTop.lean`) with the program `ProjOutW`
(`ProjOut*.lean`), and the code `iqsShrunkSubspaceCode S I P` of the oracle (`IqsTopCost.lean`) with it. The remaining
parameters are the codes `S : MainLoopSpec` of the main loop and `I : IncRankSpec` of the rank increment. It proves no
numbered lemma of the paper.

## The constant

`ProjOutW.spec` has the closed form `600000100000 (n + 1)^17 (|L| + 1)^6 (β + 1)^3` for both instructions and cells, so
its exponent in the closed form of the oracle is `projE = 17 + 2 · 6 + 13 · 3 = 68` (`β = iqsRoundBits s` and
`|L| ≤ s (s + 1)`). If the constants of the main loop and of the rank increment are at most `10¹⁸`, then
`topK < 2⁶⁵`, and the constant of the contract is `c = max 68 (max S.e (incE I))` (`ProjOutW.topC_spec_eq`), with
`incE I = eP + eMN + eD + 13 eB` the exponent of the rank increment at `β = iqsRoundBits s`.

## Main results

* `ProjOutW.spec : ProjOutSpec`;
* `iqsShrunkSubspaceCodeOf S I : ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle`, and its constant
  (`iqsShrunkSubspaceCodeOf_c`, `ProjOutW.topC_spec_eq`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace ProjOutW

/-- **`ProjOutW` as a code of the projector.** -/
def spec : ProjOutSpec where
  program := program
  time := time
  alloc := alloc
  time_mono := fun hn hl hβ => time_mono hn hl hβ
  alloc_mono := fun hn hl hβ => alloc_mono hn hl hβ
  C := 600000100000
  eN := 17
  eL := 6
  eB := 3
  time_le := time_le
  alloc_le n l β := by
    have h1 : (n + 1) ^ 13 ≤ (n + 1) ^ 17 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
    have h2 : (β + 1) ^ 2 ≤ (β + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos β) (by norm_num)
    calc alloc n l β ≤ 61002000 * (n + 1) ^ 13 * (l + 1) ^ 6 * (β + 1) ^ 2 := alloc_le n l β
      _ ≤ 600000100000 * (n + 1) ^ 17 * (l + 1) ^ 6 * (β + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) le_rfl) h2
  exec := fun hw x _ _ _ _ hbeta hhalf hf hL hLb hVb hk h1b heb hfit =>
    exec hw x hbeta hhalf hf hL hLb hVb hk h1b heb hfit

/-- **The constant of the contract with `ProjOutW`**: if the constants of the main loop and of the rank increment are
at most `10¹⁸`, then `c = max 68 (max S.e (incE I))`. -/
theorem topC_spec_eq (S : MainLoopSpec) (I : IncRankSpec) (hS : S.C ≤ 1000000000000000000)
    (hI : IqsTopW.incK I ≤ 1000000000000000000) :
    IqsTopW.topC S I spec = max 68 (max S.e (IqsTopW.incE I)) := by
  have hK : IqsTopW.topK S I spec < 2 ^ 65 := by
    show 3000000000000 + 2 * S.C + 2 * IqsTopW.incK I + 2 * (600000100000 * 257 ^ 3) < 2 ^ 65
    norm_num
    omega
  have hK0 : IqsTopW.topK S I spec ≠ 0 := by unfold IqsTopW.topK; omega
  have hlog : Nat.log 2 (IqsTopW.topK S I spec) < 65 := Nat.log_lt_of_lt_pow hK0 hK
  have hE : IqsTopW.topE S I spec = max 68 (max S.e (IqsTopW.incE I)) := by
    show max (max 46 S.e) (max (IqsTopW.incE I) (17 + 2 * 6 + 13 * 3)) = _
    omega
  unfold IqsTopW.topC
  rw [hE]
  omega

end ProjOutW

/-- **The shrunk-subspace oracle of [IQS18] on the word RAM** with the projector `ProjOutW`, for codes `S` of the main
loop and `I` of the rank increment. -/
def iqsShrunkSubspaceCodeOf (S : MainLoopSpec) (I : IncRankSpec) :
    ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle :=
  iqsShrunkSubspaceCode S I ProjOutW.spec

/-- The constant of `iqsShrunkSubspaceCodeOf S I` is `IqsTopW.topC S I ProjOutW.spec`. -/
theorem iqsShrunkSubspaceCodeOf_c (S : MainLoopSpec) (I : IncRankSpec) :
    (iqsShrunkSubspaceCodeOf S I).c = IqsTopW.topC S I ProjOutW.spec := rfl

end ShortestVectorLIP.WordRAM.IqsW
