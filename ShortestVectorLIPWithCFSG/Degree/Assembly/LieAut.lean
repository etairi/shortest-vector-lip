import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.LocalAnalysis.StandardType.GGTorusMaxOutProved
import ShortestVectorLIPWithCFSG.Degree.TypeA
import ShortestVectorLIP.Groups.Degree.Assembly.Basic
import ShortestVectorLIP.Groups.Degree.Arith.Exceptional

/-!
# `CFBound` from a degree bound for the groups of Lie type (M10 data plan §7, work package D7)

For the catalog group `X = (CFSGIndex.lie ⟨d, hv⟩).Group` of a valid Lie-type index `d` of
TauCeti's classification list, AxiomMath/CFSG gives

* the order: `Nat.card X = lieOrderFormula d`
  (`CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds`);
* the `|Out|` bound: `Nat.card (MulAut X) ∣ Nat.card X * tmLieOut d`
  (`CFSG.StandardType.FrameRoute.tmLieOutAll_holds`).

So `|Aut X| ≤ lieOrderFormula d * tmLieOut d` (`natCard_mulAut_lie_le`). For each family this is
`|Aut X| ≤ ordX … * outX …` with cf-arith's transcriptions of the two library formulas
(`Groups/Degree/Arith/Formulas.lean`; the rows of the correspondence hold by `rfl`), and
cf-arith's inequalities `ordX … * outX … ≤ 60 ^ (degX … − 1)` (`Arith/Classical.lean`,
`Arith/Exceptional.lean`) turn the family's degree bound `DegreeBound X (degX …)` into `CFBound X`
through `cfBound_of_degreeBound` (`cfBound_typeB_of_degreeBound`, …). The hypotheses are the
validity of the index and the exclusion of the three arithmetic exceptions `Sp₆(2) = B 3 2`,
`Ω⁻₈(2) = twistedD 4 2`, `²F₄(8) = reeF4 1`; the Tits group has no family bound.

Type `A` is complete (`cfBound_typeA`): cf-d1's `degreeBound_typeA_all` (`Degree/TypeA.lean`)
gives `DegreeBound X (typeABound r q)` for every valid index other than `L₃(4)`, the arithmetic
for `typeABound` is `ordA_mul_outA_le_typeA` (`Groups/Degree/Assembly/Basic.lean`), and the
catalog group is finite through the library's bridge to `PSL_{r+1}(q)`.

The finiteness of the catalog group is a hypothesis of the other results here; in the dispatch
(`Degree/Assembly/Catalog.lean`) it comes from the finite simple group that the classification
identifies with the catalog group.

## Main results

* `tmLieOut_pos`, `natCard_mulAut_lie_le`, `cfBound_lie_of_degreeBound`.
* Per family (`X` the catalog group): `natCard_mulAut_typeA_le`, …: `|Aut X| ≤ ordX … * outX …`;
  `cfBound_typeA_of_degreeBound`, `cfBound_twistedA_of_degreeBound`, …: `CFBound X` from the
  family's `DegreeBound`.
* `cfBound_typeA`: `CFBound X` for every type-A catalog group other than `L₃(4)`.

## References

* `docs/notes/M10-data-plan.md`, §4, §7, §8 (D7); `docs/notes/CF-arith-handoff.md` (the
  correspondence with the library and the exceptions); `docs/notes/CF-D1-handoff.md` (type `A`).
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.StandardType.FrameRoute CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-! ### The library's order and `|Out|` bound -/

/-- The library's `|Out|` bound `tmLieOut d` is positive. -/
theorem tmLieOut_pos (d : LieTypeIndex) : 0 < tmLieOut d := by
  have hg : ∀ a b : ℕ, 0 < a → 0 < Nat.gcd a b := fun a b ha => Nat.gcd_pos_of_pos_left b ha
  have hi : ∀ (c : Prop) [Decidable c] (a b : ℕ), 0 < a → 0 < b → 0 < if c then a else b :=
    fun c _ a b ha hb => by split_ifs <;> assumption
  cases d with
  | A n q =>
    exact Nat.mul_pos (Nat.mul_pos (hg _ _ n.succ_pos) q.exponent_pos)
      (hi _ _ _ one_pos two_pos)
  | twistedA n q => exact Nat.mul_pos (Nat.mul_pos two_pos (hg _ _ n.succ_pos)) q.exponent_pos
  | B n q =>
    exact Nat.mul_pos (Nat.mul_pos (hg _ _ two_pos) q.exponent_pos)
      (hi _ _ _ two_pos one_pos)
  | C n q => exact Nat.mul_pos (hg _ _ two_pos) q.exponent_pos
  | D n q =>
    exact Nat.mul_pos (Nat.mul_pos (hg _ _ four_pos) q.exponent_pos)
      (hi _ _ _ (by norm_num) two_pos)
  | twistedD n q => exact Nat.mul_pos (Nat.mul_pos (hg _ _ four_pos) q.exponent_pos) two_pos
  | E6 q => exact Nat.mul_pos (Nat.mul_pos two_pos (hg _ _ three_pos)) q.exponent_pos
  | E7 q => exact Nat.mul_pos (hg _ _ two_pos) q.exponent_pos
  | E8 q => exact q.exponent_pos
  | F4 q => exact Nat.mul_pos q.exponent_pos (hi _ _ _ two_pos one_pos)
  | G2 q => exact Nat.mul_pos q.exponent_pos (hi _ _ _ two_pos one_pos)
  | twistedE6 q => exact Nat.mul_pos (Nat.mul_pos two_pos (hg _ _ three_pos)) q.exponent_pos
  | trialityD4 q => exact Nat.mul_pos three_pos q.exponent_pos
  | suzuki m => exact Nat.succ_pos _
  | reeG2 m => exact Nat.succ_pos _
  | reeF4 m => exact Nat.succ_pos _
  | tits => exact two_pos

/-- **`|Aut X| ≤ |X| · tmLieOut`** for the catalog group `X` of a valid Lie-type index, with
`|X|` the library's order formula (AxiomMath/CFSG: `lieOrderBridge_holds`,
`tmLieOutAll_holds`). -/
theorem natCard_mulAut_lie_le (d : ValidLieTypeIndex) [Finite (CFSGIndex.lie d).Group] :
    Nat.card (MulAut (CFSGIndex.lie d).Group) ≤ lieOrderFormula d.1 * tmLieOut d.1 := by
  rw [← lieOrderBridge_holds d (CFSGIndex.lie d).Group ⟨MulEquiv.refl _⟩]
  exact natCard_mulAut_le_of_dvd (tmLieOut_pos d.1) (tmLieOutAll_holds d _ ⟨MulEquiv.refl _⟩)

/-- **`CFBound` for a catalog group of Lie type from a degree bound** `R` with
`|X| · tmLieOut ≤ 60^(R−1)`. -/
theorem cfBound_lie_of_degreeBound (d : ValidLieTypeIndex) [Finite (CFSGIndex.lie d).Group]
    {R : ℕ} (hD : DegreeBound (CFSGIndex.lie d).Group R)
    (hB : lieOrderFormula d.1 * tmLieOut d.1 ≤ 60 ^ (R - 1)) :
    CFBound (CFSGIndex.lie d).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_lie_le d).trans hB)

/-! ### `|Aut X|` per family, in cf-arith's terms -/

section Aut

variable (r m : ℕ) (q : PrimePower)

/-- `|Aut A_r(q)| ≤ ordA r q * outA r q e`. -/
theorem natCard_mulAut_typeA_le (hv : (LieTypeIndex.A r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group) ≤
      ordA r q.card * outA r q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²A_r(q)| ≤ ordTwistedA r q * outTwistedA r q e`. -/
theorem natCard_mulAut_twistedA_le (hv : (LieTypeIndex.twistedA r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group) ≤
      ordTwistedA r q.card * outTwistedA r q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut B_r(q)| ≤ ordBC r q * outB r q p e`. -/
theorem natCard_mulAut_typeB_le (hv : (LieTypeIndex.B r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group) ≤
      ordBC r q.card * outB r q.card q.p q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut C_r(q)| ≤ ordBC r q * outC q e`. -/
theorem natCard_mulAut_typeC_le (hv : (LieTypeIndex.C r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group) ≤
      ordBC r q.card * outC q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut D_r(q)| ≤ ordD r q * outD r q e`. -/
theorem natCard_mulAut_typeD_le (hv : (LieTypeIndex.D r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group) ≤
      ordD r q.card * outD r q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²D_r(q)| ≤ ordTwistedD r q * outTwistedD r q e`. -/
theorem natCard_mulAut_twistedD_le (hv : (LieTypeIndex.twistedD r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group) ≤
      ordTwistedD r q.card * outTwistedD r q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut E₆(q)| ≤ ordE6 q * outE6 q e`. -/
theorem natCard_mulAut_E6_le (hv : (LieTypeIndex.E6 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group) ≤
      ordE6 q.card * outE6 q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut E₇(q)| ≤ ordE7 q * outE7 q e`. -/
theorem natCard_mulAut_E7_le (hv : (LieTypeIndex.E7 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group) ≤
      ordE7 q.card * outE7 q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut E₈(q)| ≤ ordE8 q * outE8 e`. -/
theorem natCard_mulAut_E8_le (hv : (LieTypeIndex.E8 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group) ≤
      ordE8 q.card * outE8 q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut F₄(q)| ≤ ordF4 q * outF4 p e`. -/
theorem natCard_mulAut_F4_le (hv : (LieTypeIndex.F4 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group) ≤
      ordF4 q.card * outF4 q.p q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut G₂(q)| ≤ ordG2 q * outG2 p e`. -/
theorem natCard_mulAut_G2_le (hv : (LieTypeIndex.G2 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group) ≤
      ordG2 q.card * outG2 q.p q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²E₆(q)| ≤ ordTwistedE6 q * outTwistedE6 q e`. -/
theorem natCard_mulAut_twistedE6_le (hv : (LieTypeIndex.twistedE6 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group) ≤
      ordTwistedE6 q.card * outTwistedE6 q.card q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ³D₄(q)| ≤ ordTrialityD4 q * outTrialityD4 e`. -/
theorem natCard_mulAut_trialityD4_le (hv : (LieTypeIndex.trialityD4 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group) ≤
      ordTrialityD4 q.card * outTrialityD4 q.exponent :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²B₂(2^(2m+1))| ≤ ordSuzuki (2^(2m+1)) * (2m + 1)`. -/
theorem natCard_mulAut_suzuki_le (hv : (LieTypeIndex.suzuki m).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group) ≤
      ordSuzuki (2 ^ (2 * m + 1)) * (2 * m + 1) :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²G₂(3^(2m+1))| ≤ ordRee (3^(2m+1)) * (2m + 1)`. -/
theorem natCard_mulAut_reeG2_le (hv : (LieTypeIndex.reeG2 m).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group) ≤
      ordRee (3 ^ (2 * m + 1)) * (2 * m + 1) :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²F₄(2^(2m+1))| ≤ ordTwistedF4 (2^(2m+1)) * (2m + 1)`. -/
theorem natCard_mulAut_reeF4_le (hv : (LieTypeIndex.reeF4 m).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group) ≤
      ordTwistedF4 (2 ^ (2 * m + 1)) * (2 * m + 1) :=
  natCard_mulAut_lie_le ⟨_, hv⟩

/-- `|Aut ²F₄(2)′| ≤ ordTits * 2`. -/
theorem natCard_mulAut_tits_le (hv : LieTypeIndex.tits.Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group] :
    Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group) ≤ ordTits * 2 :=
  natCard_mulAut_lie_le ⟨_, hv⟩

end Aut

/-! ### `CFBound` from the family's degree bound -/

section Families

variable (r m : ℕ) (q : PrimePower)

/-- **Type `A`**: `CFBound` from cf-d1's bound `typeABound r q` (`Degree/TypeA.lean`). -/
theorem cfBound_typeA_of_degreeBound (hv : (LieTypeIndex.A r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group (typeABound r q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group := by
  have hrange : 1 ≤ r ∧ (r = 1 → 4 ≤ q.card) :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hdup : ¬((r = 1 ∧ (q.card = 4 ∨ q.card = 5 ∨ q.card = 9)) ∨ (r = 2 ∧ q.card = 2) ∨
      (r = 3 ∧ q.card = 2)) := ((LieTypeIndex.valid_iff _).1 hv).2
  exact cfBound_of_degreeBound hD ((natCard_mulAut_typeA_le r q hv).trans
    (ordA_mul_outA_le_typeA q.prime_p q.exponent_pos q.card_def hrange.1 hrange.2 hdup))

/-- **Type `²A`**: `CFBound` from `DegreeBound X (degTwistedA r q)`. -/
theorem cfBound_twistedA_of_degreeBound (hv : (LieTypeIndex.twistedA r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group
      (degTwistedA r q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group := by
  have hrange : 2 ≤ r ∧ (r = 2 → 3 ≤ q.card) :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_twistedA_le r q hv).trans
    (ordTwistedA_mul_outTwistedA_le q.prime_p q.exponent_pos q.card_def hrange.1 hrange.2))

/-- **Type `B`** (outside `Sp₆(2)`, the arithmetic exception): `CFBound` from
`DegreeBound X (degB r q p e)`. -/
theorem cfBound_typeB_of_degreeBound (hv : (LieTypeIndex.B r q).Valid)
    (h32 : ¬(r = 3 ∧ q.card = 2)) [Finite (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group
      (degB r q.card q.p q.exponent)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group := by
  have hrange : 2 ≤ r ∧ ¬(r = 2 ∧ q.card = 2) :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hdup : ¬(r = 2 ∧ q.card = 3) := ((LieTypeIndex.valid_iff _).1 hv).2
  exact cfBound_of_degreeBound hD ((natCard_mulAut_typeB_le r q hv).trans
    (ordBC_mul_outB_le q.prime_p q.exponent_pos q.card_def hrange.1 hrange.2 hdup h32))

/-- **Type `C`**: `CFBound` from `DegreeBound X (degC r q)`. -/
theorem cfBound_typeC_of_degreeBound (hv : (LieTypeIndex.C r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group (degC r q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group := by
  have hrange : 3 ≤ r ∧ q.p ≠ 2 :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_typeC_le r q hv).trans
    (ordBC_mul_outC_le q.prime_p q.exponent_pos q.card_def hrange.1 hrange.2))

/-- **Type `D`**: `CFBound` from `DegreeBound X (degD r q)`. -/
theorem cfBound_typeD_of_degreeBound (hv : (LieTypeIndex.D r q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group (degD r q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group := by
  have hrange : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_typeD_le r q hv).trans
    (ordD_mul_outD_le q.prime_p q.exponent_pos q.card_def hrange))

/-- **Type `²D`** (outside `Ω⁻₈(2)`, the arithmetic exception): `CFBound` from
`DegreeBound X (degTwistedD r q)`. -/
theorem cfBound_twistedD_of_degreeBound (hv : (LieTypeIndex.twistedD r q).Valid)
    (h42 : ¬(r = 4 ∧ q.card = 2))
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group
      (degTwistedD r q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group := by
  have hrange : 4 ≤ r :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_twistedD_le r q hv).trans
    (ordTwistedD_mul_outTwistedD_le q.prime_p q.exponent_pos q.card_def hrange h42))

/-- **`E₆`**: `CFBound` from `DegreeBound X (degE6 q)`. -/
theorem cfBound_E6_of_degreeBound (hv : (LieTypeIndex.E6 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group (degE6 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_E6_le q hv).trans
    (ordE6_mul_outE6_le q.prime_p q.exponent_pos q.card_def))

/-- **`E₇`**: `CFBound` from `DegreeBound X (degE7 q)`. -/
theorem cfBound_E7_of_degreeBound (hv : (LieTypeIndex.E7 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group (degE7 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_E7_le q hv).trans
    (ordE7_mul_outE7_le q.prime_p q.exponent_pos q.card_def))

/-- **`E₈`**: `CFBound` from `DegreeBound X (degE8 q)`. -/
theorem cfBound_E8_of_degreeBound (hv : (LieTypeIndex.E8 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group (degE8 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_E8_le q hv).trans
    (ordE8_mul_outE8_le q.prime_p q.exponent_pos q.card_def))

/-- **`F₄`**: `CFBound` from `DegreeBound X (degF4 q)`. -/
theorem cfBound_F4_of_degreeBound (hv : (LieTypeIndex.F4 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group (degF4 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_F4_le q hv).trans
    (ordF4_mul_outF4_le q.prime_p q.exponent_pos q.card_def))

/-- **`G₂`**: `CFBound` from `DegreeBound X (degG2 q)`. -/
theorem cfBound_G2_of_degreeBound (hv : (LieTypeIndex.G2 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group (degG2 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group := by
  have hrange : 3 ≤ q.card :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_G2_le q hv).trans
    (ordG2_mul_outG2_le q.prime_p q.exponent_pos q.card_def hrange))

/-- **`²E₆`**: `CFBound` from `DegreeBound X (degTwistedE6 q)`. -/
theorem cfBound_twistedE6_of_degreeBound (hv : (LieTypeIndex.twistedE6 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group
      (degTwistedE6 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_twistedE6_le q hv).trans
    (ordTwistedE6_mul_outTwistedE6_le q.prime_p q.exponent_pos q.card_def))

/-- **`³D₄`**: `CFBound` from `DegreeBound X (degTrialityD4 q)`. -/
theorem cfBound_trialityD4_of_degreeBound (hv : (LieTypeIndex.trialityD4 q).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group
      (degTrialityD4 q.card)) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group :=
  cfBound_of_degreeBound hD ((natCard_mulAut_trialityD4_le q hv).trans
    (ordTrialityD4_mul_outTrialityD4_le q.prime_p q.exponent_pos q.card_def))

/-- **`²B₂`** (Suzuki groups): `CFBound` from `DegreeBound X (degSuzuki (2^(2m+1)))`. -/
theorem cfBound_suzuki_of_degreeBound (hv : (LieTypeIndex.suzuki m).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group
      (degSuzuki (2 ^ (2 * m + 1)))) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group := by
  have hrange : 1 ≤ m :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_suzuki_le m hv).trans
    (ordSuzuki_mul_le hrange))

/-- **`²G₂`** (Ree groups): `CFBound` from `DegreeBound X (degRee (3^(2m+1)))`. -/
theorem cfBound_reeG2_of_degreeBound (hv : (LieTypeIndex.reeG2 m).Valid)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group
      (degRee (3 ^ (2 * m + 1)))) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group := by
  have hrange : 1 ≤ m :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_reeG2_le m hv).trans
    (ordRee_mul_le hrange))

/-- **`²F₄`** (Ree groups, outside `²F₄(8)`, the arithmetic exception): `CFBound` from
`DegreeBound X (degTwistedF4 (2^(2m+1)))`. -/
theorem cfBound_reeF4_of_degreeBound (hv : (LieTypeIndex.reeF4 m).Valid) (hm : m ≠ 1)
    [Finite (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group]
    (hD : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group
      (degTwistedF4 (2 ^ (2 * m + 1)))) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group := by
  have hrange : 1 ≤ m :=
    (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  exact cfBound_of_degreeBound hD ((natCard_mulAut_reeF4_le m hv).trans
    (ordTwistedF4_mul_le (by omega)))

end Families

/-! ### Type `A`, complete -/

/-- The type-A catalog groups are finite (the library's bridge to `PSL_{r+1}(q)`,
`CFSG.ClassicalModels.linearCatalogCandidateEquivPSL`). -/
theorem finite_typeA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid) :
    Finite (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  exact Finite.of_equiv _ (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).symm.toEquiv

/-- **(CF_{Q₆,60}) for the groups of Lie type `A`** (`L_{r+1}(q)`, every valid index other than
`L₃(4)`): cf-d1's degree bound `degreeBound_typeA_all`, the library's `|Aut X|`, and
`ordA_mul_outA_le_typeA`. -/
theorem cfBound_typeA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid)
    (h34 : ¬(r = 2 ∧ q.card = 4)) : CFBound (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group :=
  have := finite_typeA r q hv
  cfBound_typeA_of_degreeBound r q hv (degreeBound_typeA_all r q hv h34)

end ShortestVectorLIP.Degree
