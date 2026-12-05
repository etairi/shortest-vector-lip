import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import Certificates.Kernel.Sporadic.ONC.ChainBase
import Certificates.Kernel.Sporadic.ONC.RelsSplit

/-!
# Degree bounds for the O′Nan group O′N (M10 data plan §6, work package D6)

`DegreeBound X e` (`Groups/Degree/Transport.lean`) for TauCeti's catalog groups
`X = (CFSGIndex.sporadic s).Group` from a prime-normalizer certificate in AxiomMath/CFSG's native
model `CFSG.Blueprint.NativeSporadic.Carrier s`, transported along the library's bridge
(`Degree/Sporadic/Common.lean`): an element `g` of prime order `q` and `h` with
`h * g * h⁻¹ = g ^ k`, `k` of order `e` modulo `q`. Since `q ≥ 5` is prime to every sporadic
Schur multiplier, the bound holds for every cover (`degreeBound_sporadic_of_pn`).

| group | `q : e` | `k` | ATLAS program for the normalizer | `R₆₀` |
|---|---|---|---|---|
| `O′N` | `31:15` | `10` | `ONG1-max7W1` (L₂(31)) | 8 |


The certificates are register programs (`Groups/Degree/Sporadic/Register.lean`): register `0` is
the identity, `1, 2` are the two seeds (the ATLAS standard generators of the native model
`(seedMonoid p d mode s₁ s₂)ˣ`), and each pair `(i, j)` appends the product of registers `i` and
`j`. They were compiled from the ATLAS v3 straight-line program for the named maximal subgroup
and the words of `docs/notes/M10-phase0b.md` §5 (inverses as powers), and checked in GAP and
independently (numpy) on the library's generator files before the kernel check. The kernel
multiplies AxiomMath/CFSG's packed matrices (`mulR`, `ordMat`, through `exists_pn_of_matCheck`,
`Degree/Sporadic/Packed.lean`); the seeds are identified with packed matrices by the library's
seed lemmas (`seed_sound`); for `O′N` the seeds are the library's packed matrices `ONSA`,
`ONSB`, identified with the seeds through their columns (`on_seedA`, `on_seedB`).

`R₆₀ = min {d : 2 |X| ≤ 60^(d−1)}` uses the library's bound `|Out X| ≤ 2`
(`tmSporadicOutInput_proved`).

## Main results

For each group `X` above: `degreeBound_X : DegreeBound (CFSGIndex.sporadic .X).Group e`,
`sporadicCF60_X : SporadicCF60 .X R₆₀`, and `cfBound_X`, the input (CF_{Q₆,60}) for the
quasisimple groups with central quotient `X`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.KC.Ord CFSG.KS.Ord CFSG.Blueprint.NativeSporadic

/-! ## `O′N` -/

/-- The packed multiplication for the native `O′N` (AxiomMath/CFSG's constants,
`CFSG.KS.ONC.consts_ok`). -/
private noncomputable abbrev onMul : ℕ → ℕ → ℕ :=
  mulR 3 11 1694 154 8 CFSG.KS.ONC.LL CFSG.KS.ONC.HH CFSG.KS.ONC.CM CFSG.KS.ONC.RM

/-- The packed identity matrix for the native `O′N`. -/
private noncomputable abbrev onOne : ℕ := CFSG.KS.ONC.ONE

/-- Validity of a packed `154 × 154` matrix over `ZMod 3`. -/
private noncomputable abbrev onValid : ℕ → Bool :=
  validM 3 (154 * 1694) CFSG.KS.ONC.LL CFSG.KS.ONC.HH

/-- The packed seeds of the native `O′N` (AxiomMath/CFSG's `ONSA`, `ONSB`). -/
private noncomputable abbrev onA : ℕ := CertificateChecks.KernelSpor.ONC.ONSA

private noncomputable abbrev onB : ℕ := CertificateChecks.KernelSpor.ONC.ONSB

open CFSG.KS CFSG.KS.ON CFSG.KS.ONC CertificateChecks.KernelSpor in
/-- The first seed of the native `O′N` is the packed matrix `ONSA`: its columns are the library's
column vectors `ONW.LA` (`CertificateChecks.KernelSpor.ONC.colA`), from which the library builds
`ONSA` (`batK`, checked by `CertificateChecks.KernelSpor.ONC.cA`; `batK_omat`). -/
private theorem on_seedA : decode 3 154 1 ONSeed1 = ordMat 3 154 11 1694 onA := by
  have hL : ∀ j < 154, canon (ONW.LA.getD j 0) = true :=
    ON.canon_of ON2.colsAK2 (ON.list_eq ONW.LA ONW.CA (allN_spec ON2.listA2))
  ext r c
  have h := batK_omat (F := fun j => List.getD ONW.LA j (nat_lit 0)) (lo := nat_lit 0)
    (cnt := nat_lit 154) le_rfl (fun c hc => pv_of_canon (by
      rw [show nat_lit 0 + c = c from Nat.zero_add c]
      exact hL c hc)) r c
  rw [ite_eq_left c.isLt, show nat_lit 0 + c.val = c.val from Nat.zero_add _,
    Nat.eq_of_beq_eq_true ONC.cA, ← ONC.colA r c, ONC.matHom_apply, ONC.mat0_ga] at h
  exact h.symm

open CFSG.KS CFSG.KS.ON CFSG.KS.ONC CertificateChecks.KernelSpor in
/-- The second seed of the native `O′N` is the packed matrix `ONSB`. -/
private theorem on_seedB : decode 3 154 1 ONSeed2 = ordMat 3 154 11 1694 onB := by
  have hL : ∀ j < 154, canon (ONW.LB.getD j 0) = true :=
    ON.canon_of ON2.colsBK2 (ON.list_eq ONW.LB ONW.CB (allN_spec ON2.listB2))
  ext r c
  have h := batK_omat (F := fun j => List.getD ONW.LB j (nat_lit 0)) (lo := nat_lit 0)
    (cnt := nat_lit 154) le_rfl (fun c hc => pv_of_canon (by
      rw [show nat_lit 0 + c = c from Nat.zero_add c]
      exact hL c hc)) r c
  rw [ite_eq_left c.isLt, show nat_lit 0 + c.val = c.val from Nat.zero_add _,
    Nat.eq_of_beq_eq_true ONC.cB, ← ONC.colB r c, ONC.matHom_apply, ONC.mat0_gb] at h
  exact h.symm

private theorem on_valid : onValid onA = true ∧ onValid onB = true := by
  decide +kernel

private theorem on_orders :
    Nat.beq (regPow onMul onOne onA 2) onOne = true ∧
      Nat.beq (regPow onMul onOne onB 4) onOne = true := by
  decide +kernel

private theorem on_check : regPNCheck onMul onOne (fun X => !Nat.beq X onOne)
    [(1, 2), (3, 2), (3, 4), (5, 2), (6, 6), (7, 7), (3, 3), (3, 9), (10, 10), (11, 11), (12, 10),
    (13, 13), (14, 1), (15, 10), (16, 8), (17, 16), (18, 8), (19, 16), (8, 8), (20, 21), (8, 8),
    (16, 23), (24, 16), (8, 8), (25, 26), (27, 16), (28, 8), (29, 16), (30, 8), (31, 16),
    (32, 8)]
    [onOne, onA, onB] 22 33 31 10 = true := by
  decide +kernel

private theorem on_order : orderOf ((10 : ℕ) : ZMod 31) = 15 :=
  (orderOf_eq_iff (by norm_num)).2 (by decide)

/-- **`O′N`: PN certificate `31:15`** (ATLAS program `ONG1-max7W1 (L₂(31))`): every faithful
irreducible complex representation of every perfect central extension of `O′N` has
dimension at least `15`. -/
theorem degreeBound_ONan : DegreeBound (CFSGIndex.sporadic .ONan).Group 15 := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  obtain ⟨g, h, hg, hk⟩ := exists_pn_of_matCheck
    CFSG.KS.ONC.consts_ok on_seedA on_seedB
    on_valid.1 on_valid.2 (by norm_num) (by norm_num) on_orders.1 on_orders.2 on_check
  have hD := degreeBound_sporadic_of_pn .ONan (g := g) (h := h) (by norm_num) hg hk
  rwa [on_order] at hD

/-- **`O′N`**: `DegreeBound` with `R = 8` and `|Aut O′N| ≤ 60^7`. -/
theorem sporadicCF60_ONan : SporadicCF60 .ONan 8 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_ONan.mono (by norm_num)) (by decide +kernel)

/-- **The input (CF_{Q₆,60}) for `O′N`.** -/
theorem cfBound_ONan : CFBound (CFSGIndex.sporadic .ONan).Group :=
  sporadicCF60_ONan.cfBound

end ShortestVectorLIP.Degree
