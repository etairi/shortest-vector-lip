import ShortestVectorLIP.Groups.HM16.Defs
import ShortestVectorLIP.Groups.HM16.Cert.GL83
import ShortestVectorLIP.Groups.HM16.Cert.Small

/-!
# The four computer-checked cases of [Ser96, Thm 2.1] as `SeressConclusion`

The kernel certificates of `Cert/GL83.lean` and `Cert/Small.lean`, stated with the WS0 notions
(`SeressConclusion`, plan `docs/notes/M5-plan.md`, §3.0) for every subgroup of the normalizer
`N(E)` of the explicit extraspecial group `E`, given the order bound `|N(E)| ≤ U` (proved by
theory in WS3b, step 2):

| case | `E` | `U` | clause |
|---|---|---|---|
| `e = 8, p^a = 3` | `2^{1+6}_+ ≤ GL(8,3)` | `5160960` | five bases of size 3 |
| `e = 8, p^a = 3` | `2^{1+6}_- ≤ GL(8,3)` | `6635520` | five bases of size 3 |
| `e = 4, p^a = 3` | `2^{1+4}_+ ≤ GL(4,3)` | `2304` | five bases of size 3 |
| `e = 4, p^a = 3` | `2^{1+4}_- ≤ GL(4,3)` | `3840` | a base of size 2 |
| `e = 3, p^a = 4` | `3^{1+2} ≤ GL(6,2)` | `1296` | five bases of size 3 |
-/

namespace ShortestVectorLIP.HM16

/-- [Ser96, Thm 2.1] for subgroups of `N(2^{1+6}_+) ≤ GL(8,3)`, given `|N| ≤ 5160960`. -/
theorem gl83Plus_seressConclusion
    (hN : Nat.card (Subgroup.normalizer (gl83PlusE : Set (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8)))
      ≤ 5160960)
    (G : Subgroup (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8))
    (hG : G ≤ Subgroup.normalizer (gl83PlusE : Set (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8))) :
    SeressConclusion G :=
  SeressConclusion.mono hG (Or.inr (gl83Plus_bases_normalizer hN))

/-- [Ser96, Thm 2.1] for subgroups of `N(2^{1+6}_-) ≤ GL(8,3)`, given `|N| ≤ 6635520`. -/
theorem gl83Minus_seressConclusion
    (hN : Nat.card (Subgroup.normalizer (gl83MinusE : Set (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8)))
      ≤ 6635520)
    (G : Subgroup (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8))
    (hG : G ≤ Subgroup.normalizer (gl83MinusE : Set (CertV 3 8 ≃ₗ[ZMod 3] CertV 3 8))) :
    SeressConclusion G :=
  SeressConclusion.mono hG (Or.inr (gl83Minus_bases_normalizer hN))

/-- [Ser96, Thm 2.1] for subgroups of `N(2^{1+4}_+) ≤ GL(4,3)`, given `|N| ≤ 2304`. -/
theorem gl43DD_seressConclusion
    (hN : Nat.card (Subgroup.normalizer (gl43DDE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4)))
      ≤ 2304)
    (G : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))
    (hG : G ≤ Subgroup.normalizer (gl43DDE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))) :
    SeressConclusion G :=
  SeressConclusion.mono hG (Or.inr (gl43DD_bases_normalizer hN))

/-- [Ser96, Thm 2.1] for subgroups of `N(2^{1+4}_-) ≤ GL(4,3)`, given `|N| ≤ 3840`. -/
theorem gl43DQ_seressConclusion
    (hN : Nat.card (Subgroup.normalizer (gl43DQE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4)))
      ≤ 3840)
    (G : Subgroup (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))
    (hG : G ≤ Subgroup.normalizer (gl43DQE : Set (CertV 3 4 ≃ₗ[ZMod 3] CertV 3 4))) :
    SeressConclusion G :=
  SeressConclusion.mono hG (Or.inl (gl43DQ_base_normalizer hN))

/-- [Ser96, Thm 2.1] for subgroups of `N(3^{1+2}) ≤ GL(6,2)`, given `|N| ≤ 1296`. -/
theorem gl62_seressConclusion
    (hN : Nat.card (Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6)))
      ≤ 1296)
    (G : Subgroup (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))
    (hG : G ≤ Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))) :
    SeressConclusion G :=
  SeressConclusion.mono hG (Or.inr (gl62_bases_normalizer hN))

end ShortestVectorLIP.HM16
