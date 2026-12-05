import Mathlib

/-!
# Computable fields `𝔽₄`, `𝔽₈`, `𝔽₉` for kernel certificates (M10 data plan §5)

The certificates for the special groups (`docs/notes/M10-data-plan.md`, §5) are identities between
small matrices over `𝔽₄`, `𝔽₈` and `𝔽₉`, checked by `decide`. The fields of AxiomMath/CFSG's
models (`GaloisField p n`, fixed fields of Frobenius maps) are not computable, so the identities are
checked over the computable models below and transported along a ring isomorphism
(`ringEquivOfNatCardEq`, from Mathlib's uniqueness of finite fields).

* `FF4 = 𝔽₂[ω]/(ω² + ω + 1)`, `a + b ω` encoded as `a + 2 b`;
* `FF8 = 𝔽₂[x]/(x³ + x + 1)`, `a + b x + c x²` encoded as `a + 2 b + 4 c`;
* `FF9 = 𝔽₃[i]/(i² + 1)`, `a + b i` encoded as `a + 3 b`.

Each is a structure around `Fin q` with arithmetic on the encodings, a `Fintype` instance, and a
`Field` instance from `Field.ofMinimalAxioms` with all axioms checked by `decide`. `FF4.of n`,
`FF8.of n`, `FF9.of n` are the elements with code `n`.
-/

namespace ShortestVectorLIP.Degree

/-- A ring isomorphism between two finite fields with the same number of elements (Mathlib's
`FiniteField.ringEquivOfCardEq`). -/
noncomputable def ringEquivOfNatCardEq (F K : Type*) [Field F] [Finite F] [Field K] [Finite K]
    (h : Nat.card F = Nat.card K) : F ≃+* K :=
  have := Fintype.ofFinite F
  have := Fintype.ofFinite K
  FiniteField.ringEquivOfCardEq (K := F) (K' := K) (by rw [← Nat.card_eq_fintype_card, h,
    Nat.card_eq_fintype_card])

/-- The square matrix with entries `f (l[i][j])` (missing entries `f 0`): a compact way to write
literal matrices over the computable fields (`listMat FF9.of [[7, 4], [0, 1]]`). -/
def listMat {R : Type*} (n : ℕ) (f : ℕ → R) (l : List (List ℕ)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => f ((l.getD i.val []).getD j.val 0)

/-! ## `𝔽₄` -/

/-- `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)`; the element `a + b ω` has code `a + 2 b`. -/
structure FF4 where
  /-- The code of the element. -/
  val : Fin 4
  deriving DecidableEq

namespace FF4

/-- The element with code `n % 4`. -/
def of (n : ℕ) : FF4 := ⟨⟨n % 4, Nat.mod_lt n (by norm_num)⟩⟩

/-- Product of codes: `(a + b ω)(c + d ω) = (ac + bd) + (ad + bc + bd) ω`. -/
def mulCode (x y : ℕ) : ℕ :=
  let a := x % 2
  let b := x / 2 % 2
  let c := y % 2
  let d := y / 2 % 2
  (a * c + b * d) % 2 + 2 * ((a * d + b * c + b * d) % 2)

/-- Sum of codes. -/
def addCode (x y : ℕ) : ℕ := (x % 2 + y % 2) % 2 + 2 * ((x / 2 % 2 + y / 2 % 2) % 2)

instance : Zero FF4 := ⟨of 0⟩
instance : One FF4 := ⟨of 1⟩
instance : Add FF4 := ⟨fun a b => of (addCode a.val b.val)⟩
instance : Neg FF4 := ⟨fun a => a⟩
instance : Mul FF4 := ⟨fun a b => of (mulCode a.val b.val)⟩
instance : Inv FF4 := ⟨fun a => of (mulCode a.val a.val)⟩

instance : Fintype FF4 := Fintype.ofEquiv (Fin 4) ⟨FF4.mk, FF4.val, fun _ => rfl, fun _ => rfl⟩

instance : Field FF4 :=
  Field.ofMinimalAxioms FF4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem card : Fintype.card FF4 = 4 := rfl

theorem natCard : Nat.card FF4 = 4 := by rw [Nat.card_eq_fintype_card, card]

end FF4

/-! ## `𝔽₈` -/

/-- `𝔽₈ = 𝔽₂[x]/(x³ + x + 1)`; `a + b x + c x²` has code `a + 2 b + 4 c`. -/
structure FF8 where
  /-- The code of the element. -/
  val : Fin 8
  deriving DecidableEq

namespace FF8

/-- The element with code `n % 8`. -/
def of (n : ℕ) : FF8 := ⟨⟨n % 8, Nat.mod_lt n (by norm_num)⟩⟩

/-- Coefficients of the product of two polynomials of degree `< 3` over `𝔽₂`, reduced by
`x³ = x + 1`, `x⁴ = x² + x`. -/
def mulCode (x y : ℕ) : ℕ :=
  let a0 := x % 2
  let a1 := x / 2 % 2
  let a2 := x / 4 % 2
  let b0 := y % 2
  let b1 := y / 2 % 2
  let b2 := y / 4 % 2
  -- coefficients of the unreduced product
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a1 * b2 + a2 * b1
  let c4 := a2 * b2
  -- `x³ = x + 1`, `x⁴ = x² + x`
  (c0 + c3) % 2 + 2 * ((c1 + c3 + c4) % 2) + 4 * ((c2 + c4) % 2)

/-- Sum of codes. -/
def addCode (x y : ℕ) : ℕ :=
  (x % 2 + y % 2) % 2 + 2 * ((x / 2 % 2 + y / 2 % 2) % 2) + 4 * ((x / 4 % 2 + y / 4 % 2) % 2)

/-- The inverse code `x⁶`. -/
def invCode (x : ℕ) : ℕ :=
  let x2 := mulCode x x
  let x4 := mulCode x2 x2
  mulCode x4 x2

instance : Zero FF8 := ⟨of 0⟩
instance : One FF8 := ⟨of 1⟩
instance : Add FF8 := ⟨fun a b => of (addCode a.val b.val)⟩
instance : Neg FF8 := ⟨fun a => a⟩
instance : Mul FF8 := ⟨fun a b => of (mulCode a.val b.val)⟩
instance : Inv FF8 := ⟨fun a => of (invCode a.val)⟩

instance : Fintype FF8 := Fintype.ofEquiv (Fin 8) ⟨FF8.mk, FF8.val, fun _ => rfl, fun _ => rfl⟩

instance : Field FF8 :=
  Field.ofMinimalAxioms FF8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem card : Fintype.card FF8 = 8 := rfl

theorem natCard : Nat.card FF8 = 8 := by rw [Nat.card_eq_fintype_card, card]

end FF8

/-! ## `𝔽₉` -/

/-- `𝔽₉ = 𝔽₃[i]/(i² + 1)`; `a + b i` has code `a + 3 b`. -/
structure FF9 where
  /-- The code of the element. -/
  val : Fin 9
  deriving DecidableEq

namespace FF9

/-- The element with code `n % 9`. -/
def of (n : ℕ) : FF9 := ⟨⟨n % 9, Nat.mod_lt n (by norm_num)⟩⟩

/-- Product of codes: `(a + b i)(c + d i) = (ac - bd) + (ad + bc) i`. -/
def mulCode (x y : ℕ) : ℕ :=
  let a := x % 3
  let b := x / 3 % 3
  let c := y % 3
  let d := y / 3 % 3
  (a * c + 2 * b * d) % 3 + 3 * ((a * d + b * c) % 3)

/-- Sum of codes. -/
def addCode (x y : ℕ) : ℕ := (x % 3 + y % 3) % 3 + 3 * ((x / 3 % 3 + y / 3 % 3) % 3)

/-- Negation of codes. -/
def negCode (x : ℕ) : ℕ := (2 * (x % 3)) % 3 + 3 * ((2 * (x / 3 % 3)) % 3)

/-- The inverse code `x⁷`. -/
def invCode (x : ℕ) : ℕ :=
  let x2 := mulCode x x
  let x4 := mulCode x2 x2
  mulCode (mulCode x4 x2) x

instance : Zero FF9 := ⟨of 0⟩
instance : One FF9 := ⟨of 1⟩
instance : Add FF9 := ⟨fun a b => of (addCode a.val b.val)⟩
instance : Neg FF9 := ⟨fun a => of (negCode a.val)⟩
instance : Mul FF9 := ⟨fun a b => of (mulCode a.val b.val)⟩
instance : Inv FF9 := ⟨fun a => of (invCode a.val)⟩

instance : Fintype FF9 := Fintype.ofEquiv (Fin 9) ⟨FF9.mk, FF9.val, fun _ => rfl, fun _ => rfl⟩

instance : Field FF9 :=
  Field.ofMinimalAxioms FF9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem card : Fintype.card FF9 = 9 := rfl

theorem natCard : Nat.card FF9 = 9 := by rw [Nat.card_eq_fintype_card, card]

end FF9

end ShortestVectorLIP.Degree
