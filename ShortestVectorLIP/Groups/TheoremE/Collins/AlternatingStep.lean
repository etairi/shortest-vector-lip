import ShortestVectorLIP.Groups.TheoremE.Collins.AlternatingDegree
import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.AlternatingAut

/-!
# The alternating step of Theorem E (M10, work package J)

This file proves `AlternatingStep` (`Groups/TheoremE/Interfaces.lean`, `docs/notes/M10-study.md`,
§5.5): for every finite quasisimple group `L` with `L ⧸ Z(L) ≅ Alt(m)`, `m ≥ 7`, and every
faithful irreducible `ρ : L →* GL(d, ℂ)`, at most `((2d)^20)^(d-1)` automorphisms `α` of `L` have
`ρ ∘ α` conjugate to `ρ`.

## Proof

1. *Size of the stabilizer.* The stabilizer is a subgroup of `Aut(L)`, and
   `|Aut(L)| ≤ |Aut(L ⧸ Z(L))| = |Aut(Alt(m))| = m!` (`natCard_mulAut_le_factorial_of_alt`):
   `Aut(L) → Aut(L ⧸ Z(L))` is injective for perfect `L` (`natCard_mulAut_le`,
   `Groups/Fitting/Quasisimple.lean`), and `Aut(Alt(m)) ≅ Sym(m)` for `m ≥ 7`
   (`permMulEquivMulAutAlternatingGroup`, `Groups/AlternatingAut.lean`). This is sharper than the
   bound `|Aut(Alt(m))| ≤ (m!)²` from two-generation in the sketch of §5.5.
2. *Degree.* `d ≥ ⌊m/4⌋ + 1` (`div_four_add_one_le_of_ker_eq_center`,
   `Groups/TheoremE/Collins/AlternatingDegree.lean`), applied to `L → L ⧸ Z(L) ≅ Alt(m) ≤ Sym(m)`.
3. *Arithmetic.* `m! ≤ ((2d)^20)^(d-1)` for `m ≥ 4` and `d ≥ ⌊m/4⌋ + 1`, for all `m`
   (`factorial_le_two_mul_pow_twenty_pow`): `m < 4d` and `d ≥ 2`, so
   `m! ≤ m^m ≤ (4d)^(4d) ≤ (2d)^(8d) ≤ (2d)^(20(d-1))`. (The study had checked the inequality
   with `(m!)²` numerically for `m < 3000` only.)

## Main results

* `factorial_le_two_mul_pow_twenty_pow`, `natCard_mulAut_le_factorial_of_alt`.
* `alternatingStep : AlternatingStep`.
-/

open Equiv Equiv.Perm Matrix

namespace ShortestVectorLIP.TheoremE

/-- **The arithmetic of the alternating step**: `m! ≤ ((2d)^20)^(d-1)` for `m ≥ 4` and
`d ≥ ⌊m/4⌋ + 1`. Here `m < 4d` and `d ≥ 2`, and
`m! ≤ m^m ≤ (4d)^(4d) = 2^(4d) (2d)^(4d) ≤ (2d)^(8d) ≤ (2d)^(20(d-1))`. -/
theorem factorial_le_two_mul_pow_twenty_pow {m d : ℕ} (hm : 4 ≤ m) (hd : m / 4 + 1 ≤ d) :
    m.factorial ≤ ((2 * d) ^ 20) ^ (d - 1) := by
  have h4 : m ≤ 4 * d := by omega
  have h2 : 2 ≤ d := by omega
  calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    _ ≤ (4 * d) ^ m := Nat.pow_le_pow_left h4 m
    _ ≤ (4 * d) ^ (4 * d) := Nat.pow_le_pow_right (by omega) h4
    _ = 2 ^ (4 * d) * (2 * d) ^ (4 * d) := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ (2 * d) ^ (4 * d) * (2 * d) ^ (4 * d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2 * d) ^ (8 * d) := by
        rw [← pow_add]
        congr 1
        ring
    _ ≤ (2 * d) ^ (20 * (d - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((2 * d) ^ 20) ^ (d - 1) := pow_mul _ _ _

/-- **`|Aut(L)| ≤ m!`** for a finite perfect group `L` with `L ⧸ Z(L) ≅ Alt(m)`, `m ≥ 7`:
`Aut(L) ↪ Aut(L ⧸ Z(L)) ≅ Aut(Alt(m)) ≅ Sym(m)`. -/
theorem natCard_mulAut_le_factorial_of_alt {L : Type*} [Group L] [Finite L] [Group.IsPerfect L]
    {m : ℕ} (hm : 7 ≤ m) (e : L ⧸ Subgroup.center L ≃* alternatingGroup (Fin m)) :
    Nat.card (MulAut L) ≤ m.factorial := by
  calc Nat.card (MulAut L) ≤ Nat.card (MulAut (L ⧸ Subgroup.center L)) := natCard_mulAut_le
    _ = Nat.card (MulAut (alternatingGroup (Fin m))) := Nat.card_congr (MulAut.congr e).toEquiv
    _ = Nat.card (Perm (Fin m)) := Nat.card_congr
        (permMulEquivMulAutAlternatingGroup (by rwa [Fintype.card_fin])).symm.toEquiv
    _ = m.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The alternating step** (`AlternatingStep`, §5.5): (CF) for the quasisimple groups whose
central quotient is `Alt(m)`, `m ≥ 7`, with the bound `β(d)^(d-1)`, `β(d) = (2d)^20`. The
stabilizer has at most `|Aut(L)| ≤ m!` elements, `d ≥ ⌊m/4⌋ + 1`, and
`m! ≤ ((2d)^20)^(d-1)`. -/
theorem alternatingStep : AlternatingStep := by
  intro L _ _ hL hX d ρ hρ hirr
  obtain ⟨m, hm, ⟨e⟩⟩ := hX
  have := hL.isPerfect
  let ψ : L →* Perm (Fin m) := (alternatingGroup (Fin m)).subtype.comp
    (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L)))
  have hker : ψ.ker = Subgroup.center L := by
    ext g
    rw [MonoidHom.mem_ker]
    change ((e (QuotientGroup.mk' (Subgroup.center L) g) : alternatingGroup (Fin m)) :
      Perm (Fin m)) = 1 ↔ g ∈ Subgroup.center L
    rw [OneMemClass.coe_eq_one, MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hrange : alternatingGroup (Fin m) ≤ ψ.range := by
    intro σ hσ
    obtain ⟨q, hq⟩ := e.surjective ⟨σ, hσ⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) q
    exact ⟨g, congrArg Subtype.val hq⟩
  have hdeg := div_four_add_one_le_of_ker_eq_center ψ hker hrange ρ hρ hirr
  calc Nat.card (repStabilizer ρ) ≤ Nat.card (MulAut L) := Subgroup.card_le_card_group _
    _ ≤ m.factorial := natCard_mulAut_le_factorial_of_alt (by omega) e
    _ ≤ ((2 * d) ^ 20) ^ (d - 1) := factorial_le_two_mul_pow_twenty_pow (by omega) hdeg

end ShortestVectorLIP.TheoremE
