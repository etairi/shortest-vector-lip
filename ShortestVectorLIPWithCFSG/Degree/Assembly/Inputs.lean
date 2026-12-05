import ShortestVectorLIPWithCFSG.Degree.TypeA
import ShortestVectorLIP.Groups.Degree.CFBound
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# The inputs of (CF_{Q₆,60}), one per family and per group (M10 data plan §7, work package D7)

`TheoremE.CFQ6` follows from the classification of finite simple groups and the structure
`CFQ6Inputs` of this file (`cfQ6_of_inputs`, `Degree/Assembly/Dispatch.lean`). Its fields are the
per-family and per-group statements that the work packages D2, D3, D5, D6 prove, in the forms
they deliver; everything else (the dispatch over TauCeti's classification list, the cyclic and
the large alternating groups, `|Aut X|` and the arithmetic) is proved in
`Degree/Assembly/LieAut.lean` and `Degree/Assembly/Catalog.lean`.

**Families of Lie type** (`DegreeBound` for the catalog group `(CFSGIndex.lie ⟨d, hv⟩).Group`,
with the bound `degX` of `Groups/Degree/Arith/Formulas.lean`, resp. `typeABound` for type `A`):
one `Prop` per family, `TypeAInput`, …, `ReeF4Input`, for every valid index outside the special
groups whose covers need a separate argument (an exceptional Schur multiplier with `p`-part). The
type-A input is proved (`typeAInput_holds`, cf-d1's `degreeBound_typeA_all`).

**Special groups** (`CFBound`, plan §5): `A₅`, `A₆`, `L₃(4)`, `U₄(2)`, `U₄(3)`, `U₆(2)`,
`Sp₆(2)`, `O₇(3)`, `O⁺₈(2)`, `O⁻₈(2)`, `F₄(2)`, `G₂(3)`, `G₂(4)`, `²E₆(2)`, `Sz(8)`, `²F₄(8)` and
the Tits group. `Sp₆(2)`, `O⁻₈(2)` and `²F₄(8)` are also the three arithmetic exceptions of the
family bounds (`docs/notes/CF-arith-handoff.md`).

**Sporadic groups** (`CFBound`, plan §6): one field per name of `TauCeti.SporadicName`.

The family inputs of `²D` and `²F₄` include `O⁻₈(2)` and `²F₄(8)` (their degree bounds hold there,
only the arithmetic fails); the dispatch uses the special fields for these two groups.

## References

* `docs/notes/M10-data-plan.md`, §4 (families), §5 (special groups), §6 (sporadic groups), §7, §8.
* `docs/notes/CF-assembly-handoff.md` (which helper delivers which field).
-/

namespace ShortestVectorLIP.Degree

open TauCeti

/-! ### Families of Lie type -/

/-- **Type `A`**, `L_{r+1}(q)`, every valid index except `L₃(4)`: the bound `typeABound r q`
(`(q − 1)/2` for `r = 1`, `(q − 1) q^(r−1)` for `r ≥ 2`). Proved: `typeAInput_holds`. -/
def TypeAInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.A r q).Valid), ¬(r = 2 ∧ q.card = 4) →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.A r q, hv⟩).Group (typeABound r q.card)

/-- **Type `²A`**, `U_{r+1}(q)`, every valid index except `U₄(2)`, `U₄(3)`, `U₆(2)`. -/
def TwistedAInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid),
    ¬(r = 3 ∧ q.card = 2) → ¬(r = 3 ∧ q.card = 3) → ¬(r = 5 ∧ q.card = 2) →
      DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA r q, hv⟩).Group (degTwistedA r q.card)

/-- **Type `B`**, `O_{2r+1}(q)` (`PSp_{2r}(q)` for even `q`), every valid index except
`Sp₆(2)`, `O₇(3)`. -/
def TypeBInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid),
    ¬(r = 3 ∧ q.card = 2) → ¬(r = 3 ∧ q.card = 3) →
      DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.B r q, hv⟩).Group (degB r q.card q.p q.exponent)

/-- **Type `C`**, `PSp_{2r}(q)`, `q` odd, every valid index. -/
def TypeCInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group (degC r q.card)

/-- **Type `D`**, `O⁺_{2r}(q)`, every valid index except `O⁺₈(2)`. -/
def TypeDInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.D r q).Valid), ¬(r = 4 ∧ q.card = 2) →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.D r q, hv⟩).Group (degD r q.card)

/-- **Type `²D`**, `O⁻_{2r}(q)`, every valid index (for `O⁻₈(2)` the dispatch uses the special
field `CFQ6Inputs.O8minus_2`). -/
def TwistedDInput : Prop :=
  ∀ (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD r q, hv⟩).Group (degTwistedD r q.card)

/-- **`E₆(q)`**, every `q`. -/
def TypeE6Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E6 q, hv⟩).Group (degE6 q.card)

/-- **`E₇(q)`**, every `q`. -/
def TypeE7Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E7 q, hv⟩).Group (degE7 q.card)

/-- **`E₈(q)`**, every `q`. -/
def TypeE8Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.E8 q, hv⟩).Group (degE8 q.card)

/-- **`F₄(q)`**, every `q` except `F₄(2)`. -/
def TypeF4Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid), q.card ≠ 2 →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group (degF4 q.card)

/-- **`G₂(q)`**, every valid `q` except `G₂(3)`, `G₂(4)`. -/
def TypeG2Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid), q.card ≠ 3 → q.card ≠ 4 →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group (degG2 q.card)

/-- **`²E₆(q)`**, every `q` except `²E₆(2)`. -/
def TwistedE6Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid), q.card ≠ 2 →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group (degTwistedE6 q.card)

/-- **`³D₄(q)`**, every `q`. -/
def TrialityD4Input : Prop :=
  ∀ (q : PrimePower) (hv : (LieTypeIndex.trialityD4 q).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.trialityD4 q, hv⟩).Group (degTrialityD4 q.card)

/-- **`²B₂(2^(2m+1))`** (Suzuki groups), every valid `m` except `Sz(8)` (`m = 1`). -/
def SuzukiInput : Prop :=
  ∀ (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid), m ≠ 1 →
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki m, hv⟩).Group (degSuzuki (2 ^ (2 * m + 1)))

/-- **`²G₂(3^(2m+1))`** (Ree groups), every valid `m`. -/
def ReeG2Input : Prop :=
  ∀ (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.reeG2 m, hv⟩).Group (degRee (3 ^ (2 * m + 1)))

/-- **`²F₄(2^(2m+1))`** (Ree groups), every valid `m` (for `²F₄(8)` the dispatch uses the special
field `CFQ6Inputs.twistedF4_8`). -/
def ReeF4Input : Prop :=
  ∀ (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid),
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 m, hv⟩).Group
      (degTwistedF4 (2 ^ (2 * m + 1)))

/-- **The type-A input holds** (cf-d1, `degreeBound_typeA_all`). -/
theorem typeAInput_holds : TypeAInput :=
  degreeBound_typeA_all

/-! ### The structure -/

/-- **The remaining inputs of (CF_{Q₆,60})**: a degree bound for each family of Lie type outside
the special groups, `CFBound` for each special group (data plan §5: the groups whose covers need
a separate argument, and the three arithmetic exceptions `Sp₆(2)`, `O⁻₈(2)`, `²F₄(8)`) and for
each sporadic group. With the classification they give `TheoremE.CFQ6` (`cfQ6_of_inputs`). -/
structure CFQ6Inputs : Prop where
  /-- `A₅` (special group). -/
  A5 : CFBound (alternatingGroup (Fin 5))
  /-- `A₆` (special group). -/
  A6 : CFBound (alternatingGroup (Fin 6))
  /-- Type `A` (proved: `typeAInput_holds`). -/
  typeA : TypeAInput
  /-- Type `²A`. -/
  twistedA : TwistedAInput
  /-- Type `B`. -/
  typeB : TypeBInput
  /-- Type `C`. -/
  typeC : TypeCInput
  /-- Type `D`. -/
  typeD : TypeDInput
  /-- Type `²D`. -/
  twistedD : TwistedDInput
  /-- `E₆`. -/
  typeE6 : TypeE6Input
  /-- `E₇`. -/
  typeE7 : TypeE7Input
  /-- `E₈`. -/
  typeE8 : TypeE8Input
  /-- `F₄`. -/
  typeF4 : TypeF4Input
  /-- `G₂`. -/
  typeG2 : TypeG2Input
  /-- `²E₆`. -/
  twistedE6 : TwistedE6Input
  /-- `³D₄`. -/
  trialityD4 : TrialityD4Input
  /-- `²B₂`. -/
  suzuki : SuzukiInput
  /-- `²G₂`. -/
  reeG2 : ReeG2Input
  /-- `²F₄`. -/
  reeF4 : ReeF4Input
  /-- `L₃(4) = A 2 4`. -/
  L3_4 : ∀ (q : PrimePower) (hv : (LieTypeIndex.A 2 q).Valid), q.card = 4 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.A 2 q, hv⟩).Group
  /-- `U₄(2) = twistedA 3 2`. -/
  U4_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group
  /-- `U₄(3) = twistedA 3 3`. -/
  U4_3 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid), q.card = 3 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group
  /-- `U₆(2) = twistedA 5 2`. -/
  U6_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedA 5 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 5 q, hv⟩).Group
  /-- `Sp₆(2) = B 3 2`. -/
  Sp6_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group
  /-- `O₇(3) = B 3 3`. -/
  O7_3 : ∀ (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid), q.card = 3 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group
  /-- `O⁺₈(2) = D 4 2`. -/
  O8plus_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.D 4 q, hv⟩).Group
  /-- `O⁻₈(2) = twistedD 4 2`. -/
  O8minus_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedD 4 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD 4 q, hv⟩).Group
  /-- `F₄(2)`. -/
  F4_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group
  /-- `G₂(3)`. -/
  G2_3 : ∀ (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid), q.card = 3 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group
  /-- `G₂(4)`. -/
  G2_4 : ∀ (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid), q.card = 4 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group
  /-- `²E₆(2)`. -/
  twistedE6_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group
  /-- `Sz(8) = suzuki 1`. -/
  Sz8 : ∀ hv : (LieTypeIndex.suzuki 1).Valid,
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki 1, hv⟩).Group
  /-- `²F₄(8) = reeF4 1`. -/
  twistedF4_8 : ∀ hv : (LieTypeIndex.reeF4 1).Valid,
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.reeF4 1, hv⟩).Group
  /-- The Tits group `²F₄(2)′`. -/
  tits : ∀ hv : LieTypeIndex.tits.Valid, CFBound (CFSGIndex.lie ⟨LieTypeIndex.tits, hv⟩).Group
  /-- `M₁₁`. -/
  M11 : CFBound (CFSGIndex.sporadic .M11).Group
  /-- `M₁₂`. -/
  M12 : CFBound (CFSGIndex.sporadic .M12).Group
  /-- `M₂₂`. -/
  M22 : CFBound (CFSGIndex.sporadic .M22).Group
  /-- `M₂₃`. -/
  M23 : CFBound (CFSGIndex.sporadic .M23).Group
  /-- `M₂₄`. -/
  M24 : CFBound (CFSGIndex.sporadic .M24).Group
  /-- `J₁`. -/
  J1 : CFBound (CFSGIndex.sporadic .J1).Group
  /-- `J₂`. -/
  J2 : CFBound (CFSGIndex.sporadic .J2).Group
  /-- `J₃`. -/
  J3 : CFBound (CFSGIndex.sporadic .J3).Group
  /-- `J₄`. -/
  J4 : CFBound (CFSGIndex.sporadic .J4).Group
  /-- `HS`. -/
  HS : CFBound (CFSGIndex.sporadic .HS).Group
  /-- `McL`. -/
  McL : CFBound (CFSGIndex.sporadic .McL).Group
  /-- `He`. -/
  He : CFBound (CFSGIndex.sporadic .He).Group
  /-- `Ru`. -/
  Ru : CFBound (CFSGIndex.sporadic .Ru).Group
  /-- `Suz`. -/
  Suz : CFBound (CFSGIndex.sporadic .Suz).Group
  /-- `O′N`. -/
  ONan : CFBound (CFSGIndex.sporadic .ONan).Group
  /-- `Co₁`. -/
  Co1 : CFBound (CFSGIndex.sporadic .Co1).Group
  /-- `Co₂`. -/
  Co2 : CFBound (CFSGIndex.sporadic .Co2).Group
  /-- `Co₃`. -/
  Co3 : CFBound (CFSGIndex.sporadic .Co3).Group
  /-- `Fi₂₂`. -/
  Fi22 : CFBound (CFSGIndex.sporadic .Fi22).Group
  /-- `Fi₂₃`. -/
  Fi23 : CFBound (CFSGIndex.sporadic .Fi23).Group
  /-- `Fi₂₄′`. -/
  Fi24Prime : CFBound (CFSGIndex.sporadic .Fi24Prime).Group
  /-- `HN`. -/
  HN : CFBound (CFSGIndex.sporadic .HN).Group
  /-- `Ly`. -/
  Ly : CFBound (CFSGIndex.sporadic .Ly).Group
  /-- `Th`. -/
  Th : CFBound (CFSGIndex.sporadic .Th).Group
  /-- The Baby Monster `B`. -/
  B : CFBound (CFSGIndex.sporadic .B).Group
  /-- The Monster `M`. -/
  M : CFBound (CFSGIndex.sporadic .M).Group

end ShortestVectorLIP.Degree
