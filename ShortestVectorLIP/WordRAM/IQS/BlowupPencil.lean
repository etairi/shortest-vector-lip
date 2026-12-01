import ShortestVectorLIP.WordRAM.IQS.BlowupCoeff
import ShortestVectorLIP.WordRAM.IQS.BlowupMat

/-!
# [IQS18] on the word RAM, X: the path pencil and the pencil of the rank increment

The rank increment of the [IQS18]-based shrunk-subspace oracle (`incrementFromPath`, [IQS17] Algorithm 2, lines 19–25)
builds, for the members `C_t = A cs[t]` of the blow-up family `A = blowup B d` chosen by `backwardSelect`, the matrix
`C' = pathPencil A cs d' = Σ_t C_t ⊗ E_{next t, t}` and the pencil `A₀ ⊗ I_{d'} + c C'`. This module writes both
(`FMatAt`, the representation of the tables of the Bareiss finder), and fixes the representation of the list `cs`. It
proves no numbered lemma of the paper.

## Representation of `cs`

`CsListAt mem q cs f`: a list `cs : List ι` of members of an enumerated type: the cell `q` holds the length `|cs|`, and
the cell `q + 1 + t` the index `FinEnum.equiv cs[t]` of entry `t`. For the index type `Fin p × Fin d × Fin d` of a
blow-up family the index of `(i, j, k)` is `i d² + j d + k` (`finEnum_equiv_fin_prod3_val`), and `csIdx_decode` recovers
`(i, j, k)` from it. This is the output format of the backward selection (`backwardSelect`).

## Layout of the path pencil

Rows `((a, j₁), s) : (Fin m × Fin d) × Fin d'` and columns `((b, k₁), s')` are enumerated lexicographically: row `r` is
`((r / d' / d, r / d' % d), r % d')` (`PathPencilW.idx_decode`). The entry vanishes unless `next s' = s` and `s' < |cs|`
(`pathPencil_blowup_apply_ne`, `pathPencil_blowup_apply_none`); otherwise, for `cs[s'] = (i, j, k)`, it is `Bᵢ[a, b]` if
`j₁ = j` and `k₁ = k`, and `0` if not (`pathPencil_blowup_apply_some`). Here `next s' = (s' + 1) mod d'`
(`PathPencilW.nextIdx_val`).

## Programs

* `PathPencilW.program` (40 registers): the rational `0` (`SelMatW.zeroInit`), the dimensions from the header of `B`,
  `|cs|` from the list, then `SelMatW.core ppSel`. The selector `ppSel` decodes the row and the column, tests
  `next s' = s` and `s' < |cs|`, reads the index of `cs[s']`, decodes it, tests `j₁ = j` and `k₁ = k`, and loads the
  pointer of `Bᵢ[a, b]`, within `30` instructions. No number is read or written.
* `PencilW.program` (101 registers; `RatMul.program` and `RatAdd.program` in the bank `0, …, 76`), for `A₀`, `C`
  (`FMatAt`, or `MatAt` of the flattened matrices for `PencilW.execFlat`) and `c` (`RatAt`): the header and the entry
  pointer cells at the frontier, then for every entry `e` (row `r`, column `k`) the product `c C[r, k]`, the sum
  `A₀[r / d', k / d'] + c C[r, k]`, and the pointer of the sum if `r ≡ k (mod d')` and of the product otherwise
  (`PencilW.flatVal`, `PencilW.fMatAt_iff`: the entry of `A₀ ⊗ I_{d'} + c C` at `((x, s), (y, s'))` is
  `[s = s'] A₀[x, y] + c C[(x, s), (y, s')]`). Both rationals are computed for every entry, so that the conditional
  contains no call; the cost is charged uniformly.

## Costs

* `PathPencilW.time m n d d' = coreTime (m d d') (n d d') 30 + 27` and `PathPencilW.alloc m n d d' =
  m d d' · n d d' + m d d' + n d d' + d² + d d' + 8`; closed forms `≤ 74 (m + 1)(n + 1)(d + 1)⁴(d' + 1)²` and
  `≤ 14 (m + 1)(n + 1)(d + 1)⁴(d' + 1)²`. No digit is read, so no bit bound enters.
* For entries of `A₀`, `C` and `c` of at most `β` bits and `ℓ` digits: `PencilW.time K₀ L₀ d' β ℓ =
  K₀ d' · L₀ d' (entryTime β ℓ + 2) + 20` with `entryTime β ℓ = RatMul.time (2β) (2ℓ) + RatAdd.time (3β) (3ℓ) + 33`, and
  `PencilW.alloc K₀ L₀ d' β ℓ = K₀ d' · L₀ d' (entryAlloc β ℓ + 1) + K₀ d' + L₀ d' + 2`; closed forms
  `≤ 8020 (K₀ + 1)(L₀ + 1)(d' + 1)² (β + 1)(ℓ + 1)²` and `≤ 324 (K₀ + 1)(L₀ + 1)(d' + 1)² (β + 1)(ℓ + 1)`.

## Main results

* `CsListAt` and its frame, uniqueness and entry lemmas; `csIdx_decode`.
* `pathPencil_blowup_apply_some`, `pathPencil_blowup_apply_none`, `pathPencil_blowup_apply_ne`: the entries.
* `PathPencilW.exec`, `PathPencilW.exec_rename`: `FMatAt (pathPencil (blowup B d) cs d')`.
* `PencilW.exec`, `PencilW.exec_rename`: `FMatAt (A₀ ⊗ₖ 1 + c • C)`; `PencilW.execFlat`, `PencilW.execFlat_rename`.
* `time_mono`, `alloc_mono`, `time_le`, `alloc_le` for both programs.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.ShrunkSubspace
open scoped Kronecker

/-! ### Lists of family members -/

section CsList

variable {mem mem' : ℕ → ℕ} {f : ℕ} {ι : Type*} [FinEnum ι]

/-- **A list of members of an enumerated type** `cs : List ι` at `q`: the cell `q` holds the length `|cs|` and the cell
`q + 1 + t` the index `FinEnum.equiv cs[t]` of entry `t`, all below `f`. For the coefficient indices
`ι = Fin p × Fin d × Fin d` of a blow-up family (the list `cs` of `backwardSelect` and `pathPencil`), the index of
`(i, j, k)` is `i d² + j d + k` (`finEnum_equiv_fin_prod3_val`, decoded by `csIdx_decode`). -/
def CsListAt (mem : ℕ → ℕ) (q : ℕ) (cs : List ι) (f : ℕ) : Prop :=
  q + cs.length < f ∧ mem q = cs.length ∧
    ∀ (t : ℕ) (ht : t < cs.length), mem (q + 1 + t) = FinEnum.equiv (cs[t]'ht)

/-- **Frame.** -/
theorem CsListAt.mono_mem {q : ℕ} {cs : List ι} (h : CsListAt mem q cs f)
    (hm : ∀ a < f, mem' a = mem a) : CsListAt mem' q cs f := by
  obtain ⟨hq, hl, hc⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hl], fun t ht => ?_⟩
  rw [hm (q + 1 + t) (by omega)]
  exact hc t ht

/-- Raising the bound keeps a list of members valid. -/
theorem CsListAt.mono {q f' : ℕ} {cs : List ι} (h : CsListAt mem q cs f) (hf : f ≤ f') :
    CsListAt mem q cs f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- The length cell of a list of members. -/
theorem CsListAt.length_eq {q : ℕ} {cs : List ι} (h : CsListAt mem q cs f) : mem q = cs.length :=
  h.2.1

/-- The entry `t` of a list of members, for `cs[t]? = some z`: the cell `q + 1 + t` holds the index of `z`. -/
theorem CsListAt.get {q t : ℕ} {cs : List ι} {z : ι} (h : CsListAt mem q cs f) (hz : cs[t]? = some z) :
    mem (q + 1 + t) = FinEnum.equiv z := by
  obtain ⟨ht, e⟩ := List.getElem?_eq_some_iff.1 hz
  rw [h.2.2 t ht, e]

/-- **The representation determines the list.** -/
theorem CsListAt.unique {q f' : ℕ} {cs cs' : List ι} (h : CsListAt mem q cs f)
    (h' : CsListAt mem q cs' f') : cs = cs' := by
  have hlen : cs.length = cs'.length := h.2.1.symm.trans h'.2.1
  refine List.ext_getElem hlen fun t ht ht' => ?_
  have e := (h.2.2 t ht).symm.trans (h'.2.2 t ht')
  exact FinEnum.equiv.injective (Fin.ext e)

end CsList

/-! ### The layout -/

section Decode

/-- **A coefficient index from its index word**: for `z = (i, j, k) : Fin p × Fin d × Fin d` with index
`K = i d² + j d + k`, `i = K / d²`, `j = K % d² / d` and `k = K % d`. -/
theorem csIdx_decode {p d : ℕ} (z : Fin p × Fin d × Fin d) :
    (z.1 : ℕ) = (FinEnum.equiv z : ℕ) / (d * d) ∧ (z.2.1 : ℕ) = (FinEnum.equiv z : ℕ) % (d * d) / d ∧
      (z.2.2 : ℕ) = (FinEnum.equiv z : ℕ) % d := by
  have h1 := finEnum_equiv_fin_prod3_val z.1 z.2.1 z.2.2
  simp only [Prod.mk.eta] at h1
  have hk := z.2.2.2
  have hj := z.2.1.2
  have hjk : (z.2.1 : ℕ) * d + z.2.2 < d * d := by
    have := Nat.mul_le_mul_right d hj
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨c₁, c₂⟩ := rowMajor_div_mod' (a := (z.1 : ℕ)) hjk
  obtain ⟨d₁, d₂⟩ := rowMajor_div_mod' (a := (z.2.1 : ℕ)) hk
  rw [← h1] at c₁ c₂
  have e : (FinEnum.equiv z : ℕ) % d = (FinEnum.equiv z : ℕ) % (d * d) % d :=
    (Nat.mod_mod_of_dvd _ (Dvd.intro_left d rfl)).symm
  refine ⟨c₁.symm, ?_, ?_⟩
  · rw [c₂, d₁]
  · rw [e, c₂, d₂]

end Decode

/-! ### The entries of the path pencil -/

section PathPencilEntries

variable {p m n d d' : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) {cs : List (Fin p × Fin d × Fin d)}

/-- One term survives in the sum defining the path pencil: the term `t = s'`. -/
theorem pathPencil_blowup_apply_term (a : Fin m) (j₁ : Fin d) (s : Fin d') (b : Fin n) (k₁ : Fin d)
    (s' : Fin d') :
    pathPencil (blowup B d) cs d' ((a, j₁), s) ((b, k₁), s') =
      (cs.map (blowup B d)).getD s' 0 (a, j₁) (b, k₁) * if nextIdx s' = s then 1 else 0 := by
  simp only [pathPencil, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single s' (fun t _ ht => by rw [ite_eq_right (fun h => ht h.2), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h : nextIdx s' = s
  · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

/-- **The entries of the path pencil of a blow-up family**: for `cs[s'] = (i, j, k)`, the entry
`((a, j₁), s), ((b, k₁), s')` is `Bᵢ[a, b]` if `next s' = s`, `j₁ = j` and `k₁ = k`, and `0` otherwise. -/
theorem pathPencil_blowup_apply_some (a : Fin m) (j₁ : Fin d) (s : Fin d') (b : Fin n) (k₁ : Fin d)
    (s' : Fin d') {z : Fin p × Fin d × Fin d} (hz : cs[(s' : ℕ)]? = some z) :
    pathPencil (blowup B d) cs d' ((a, j₁), s) ((b, k₁), s') =
      if nextIdx s' = s ∧ j₁ = z.2.1 ∧ k₁ = z.2.2 then B z.1 a b else 0 := by
  rw [pathPencil_blowup_apply_term, List.getD_eq_getElem?_getD, List.getElem?_map, hz, Option.map_some,
    Option.getD_some]
  simp only [blowup, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h : nextIdx s' = s ∧ j₁ = z.2.1 ∧ k₁ = z.2.2
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1.symm, h.2.2.symm⟩, ite_eq_left h.1, mul_one, mul_one]
  · rw [ite_eq_right h]
    by_cases h₁ : nextIdx s' = s
    · rw [ite_eq_right (fun h' => h ⟨h₁, h'.1.symm, h'.2.symm⟩), mul_zero, zero_mul]
    · rw [ite_eq_right h₁, mul_zero]

/-- **The columns of `s' ≥ |cs|` of the path pencil vanish.** -/
theorem pathPencil_blowup_apply_none (a : Fin m) (j₁ : Fin d) (s : Fin d') (b : Fin n) (k₁ : Fin d)
    (s' : Fin d') (hs : cs.length ≤ (s' : ℕ)) :
    pathPencil (blowup B d) cs d' ((a, j₁), s) ((b, k₁), s') = 0 := by
  rw [pathPencil_blowup_apply_term, List.getD_eq_default _ _ (by rw [List.length_map]; exact hs)]
  simp

/-- **The entries with `next s' ≠ s` of the path pencil vanish.** -/
theorem pathPencil_blowup_apply_ne (a : Fin m) (j₁ : Fin d) (s : Fin d') (b : Fin n) (k₁ : Fin d)
    (s' : Fin d') (hs : nextIdx s' ≠ s) : pathPencil (blowup B d) cs d' ((a, j₁), s) ((b, k₁), s') = 0 := by
  rw [pathPencil_blowup_apply_term, ite_eq_right hs, mul_zero]

end PathPencilEntries

/-! ### The path pencil on the word RAM -/

namespace PathPencilW

open SelMatW

/-- Selector input: the list `cs` (`CsListAt`). -/
abbrev csp : Fin 40 := 24
/-- Selector input: the length `|cs|`. -/
abbrev csl : Fin 40 := 25
/-- Input: `d`. -/
abbrev dd : Fin 40 := 28
/-- Input: `d'`. -/
abbrev dp : Fin 40 := 29
/-- `d²`. -/
abbrev dd2 : Fin 40 := 30
/-- Selector scratch. -/
abbrev s4 : Fin 40 := 36
/-- Selector scratch. -/
abbrev s5 : Fin 40 := 37
/-- Selector scratch. -/
abbrev s6 : Fin 40 := 38
/-- Selector scratch. -/
abbrev s7 : Fin 40 := 39

/-- The selector of `pathPencil (blowup B d) cs d'`: decode row `r` and column `c`, test `next s' = s` and `s' < |cs|`,
decode the index of `cs[s'] = (i, j, k)`, test `j₁ = j` and `k₁ = k`, and load the pointer of `Bᵢ[a, b]`, or select
the rational `0`. -/
def ppSel : Code .standard 40 := ram[
  s0 ← ii % dp; s1 ← jj % dp; s2 ← s1 + one; s2 ← s2 % dp;
  if s0 = s2 then [
    if s1 < csl then [
      s3 ← csp + one; s3 ← s3 + s1; s3 ← *s3;
      s4 ← ii / dp; s5 ← jj / dp; s6 ← s4 % dd; s7 ← s3 % dd2; s7 ← s7 / dd;
      if s6 = s7 then [
        s6 ← s5 % dd; s7 ← s3 % dd;
        if s6 = s7 then [
          s4 ← s4 / dd; s5 ← s5 / dd; s3 ← s3 / dd2;
          s6 ← #3; s6 ← pb + s6; s6 ← s6 + s3; s6 ← *s6;
          s4 ← s4 * nb; s4 ← s4 + s5; s4 ← s4 + two; s4 ← s6 + s4; ptr ← *s4 ]
        else [ ptr ← zp ] ]
      else [ ptr ← zp ] ]
    else [ ptr ← zp ] ]
  else [ ptr ← zp ] ]

/-- **The path pencil** `pathPencil (blowup B d) cs d'`, for the family `B` at `pb`, the list `cs` at `csp`, and `d`,
`d'` in `dd`, `dp`. -/
def program : Code .standard 40 := ram[
  ⟪zeroInit⟫;
  t ← pb + one; s0 ← *t; t ← pb + two; nb ← *t; csl ← *csp;
  dd2 ← dd * dd; s1 ← dd * dp; nr ← s0 * s1; nc ← nb * s1;
  ⟪core ppSel⟫ ]

/-- The instruction bound. -/
def time (m n d d' : ℕ) : ℕ := coreTime (m * (d * d')) (n * (d * d')) 30 + 27

/-- The cells allocated at the frontier (an upper bound: the frontier advances by `m d d' · n d d' + 8`; the other terms
keep the products of the prologue below the bound). -/
def alloc (m n d d' : ℕ) : ℕ :=
  m * (d * d') * (n * (d * d')) + m * (d * d') + n * (d * d') + d * d + d * d' + 8

/-- `time` is monotone. -/
theorem time_mono {m m' n n' d d₁ e e' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d₁) (he : e ≤ e') :
    time m n d e ≤ time m' n' d₁ e' := by
  unfold time
  have h0 : d * e ≤ d₁ * e' := Nat.mul_le_mul hd he
  have := coreTime_mono (Nat.mul_le_mul hm h0) (Nat.mul_le_mul hn h0) (le_refl 30)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' d d₁ e e' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d₁) (he : e ≤ e') :
    alloc m n d e ≤ alloc m' n' d₁ e' := by
  unfold alloc
  have h0 : d * e ≤ d₁ * e' := Nat.mul_le_mul hd he
  have h1 : m * (d * e) ≤ m' * (d₁ * e') := Nat.mul_le_mul hm h0
  have h2 : n * (d * e) ≤ n' * (d₁ * e') := Nat.mul_le_mul hn h0
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : d * d ≤ d₁ * d₁ := Nat.mul_le_mul hd hd
  omega

/-- **Closed form** of `time`: `time m n d d' ≤ 74 ((m + 1)(n + 1)(d + 1)⁴(d' + 1)²)`. -/
theorem time_le (m n d d' : ℕ) :
    time m n d d' ≤ 74 * ((m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2) := by
  unfold time coreTime
  have h1 : m * (d * d') * (n * (d * d')) ≤ (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 := by
    have e1 : m * (d * d') * (n * (d * d')) = m * n * (d * d) * (d' * d') := by ring
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) * ((d + 1) * (d + 1)) := by ring
    rw [e1, e2]
    have k1 : m * n ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k2 : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k3 : d' * d' ≤ (d' + 1) * (d' + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k4 : 1 ≤ (d + 1) * (d + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc m * n * (d * d) * (d' * d') ≤ (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul k1 k2) k3
      _ = (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ k4
  have h2 : 1 ≤ (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **Closed form** of `alloc`: `alloc m n d d' ≤ 14 ((m + 1)(n + 1)(d + 1)⁴(d' + 1)²)`. -/
theorem alloc_le (m n d d' : ℕ) :
    alloc m n d d' ≤ 14 * ((m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2) := by
  unfold alloc
  obtain ⟨Q, hQ⟩ : ∃ Q, (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 = Q := ⟨_, rfl⟩
  have h1 : m * (d * d') * (n * (d * d')) ≤ Q := by
    rw [← hQ]
    have e1 : m * (d * d') * (n * (d * d')) = m * n * (d * d) * (d' * d') := by ring
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) * ((d + 1) * (d + 1)) := by ring
    rw [e1, e2]
    have k1 : m * n ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k2 : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k3 : d' * d' ≤ (d' + 1) * (d' + 1) := Nat.mul_le_mul (by omega) (by omega)
    have k4 : 1 ≤ (d + 1) * (d + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc m * n * (d * d) * (d' * d') ≤ (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul k1 k2) k3
      _ = (m + 1) * (n + 1) * ((d + 1) * (d + 1)) * ((d' + 1) * (d' + 1)) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ k4
  have h2 : m * (d * d') ≤ Q := by
    rw [← hQ]
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        (m + 1) * ((d + 1) * (d' + 1)) * ((n + 1) * (d + 1) ^ 3 * (d' + 1)) := by ring
    rw [e2]
    calc m * (d * d') ≤ (m + 1) * ((d + 1) * (d' + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (m + 1) * ((d + 1) * (d' + 1)) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h3 : n * (d * d') ≤ Q := by
    rw [← hQ]
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        (n + 1) * ((d + 1) * (d' + 1)) * ((m + 1) * (d + 1) ^ 3 * (d' + 1)) := by ring
    rw [e2]
    calc n * (d * d') ≤ (n + 1) * ((d + 1) * (d' + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (n + 1) * ((d + 1) * (d' + 1)) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h4 : d * d ≤ Q := by
    rw [← hQ]
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        ((d + 1) * (d + 1)) * ((m + 1) * (n + 1) * (d + 1) ^ 2 * (d' + 1) ^ 2) := by ring
    rw [e2]
    calc d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (d + 1) * (d + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h5 : d * d' ≤ Q := by
    rw [← hQ]
    have e2 : (m + 1) * (n + 1) * (d + 1) ^ 4 * (d' + 1) ^ 2 =
        ((d + 1) * (d' + 1)) * ((m + 1) * (n + 1) * (d + 1) ^ 3 * (d' + 1)) := by ring
    rw [e2]
    calc d * d' ≤ (d + 1) * (d' + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (d + 1) * (d' + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h6 : 1 ≤ Q := hQ ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **The rows and columns of a path pencil**: index `r` of `(Fin m × Fin d) × Fin d'` is
`((r / d' / d, r / d' % d), r % d')`. -/
theorem idx_decode {m d d' : ℕ} (r : ℕ) (hr : r < FinEnum.card ((Fin m × Fin d) × Fin d')) :
    ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin d) × Fin d').1.1 : ℕ) = r / d' / d ∧
      ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin d) × Fin d').1.2 : ℕ) = r / d' % d ∧
      ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin d) × Fin d').2 : ℕ) = r % d' := by
  obtain ⟨x, hx⟩ : ∃ x : (Fin m × Fin d) × Fin d', FinEnum.equiv.symm ⟨r, hr⟩ = x := ⟨_, rfl⟩
  rw [hx]
  have h0 : (FinEnum.equiv x : ℕ) = r := by rw [← hx, Equiv.apply_symm_apply]
  have h1 : r = (FinEnum.equiv x.1 : ℕ) * d' + x.2 := by
    have := finEnum_equiv_prod_val x.1 x.2
    rw [Prod.mk.eta, h0, finEnum_equiv_fin_val, finEnum_card_fin] at this
    exact this
  have h2 := finEnum_equiv_fin_prod_val x.1.1 x.1.2
  rw [Prod.mk.eta] at h2
  obtain ⟨q₁, q₂⟩ := rowMajor_div_mod' (a := (FinEnum.equiv x.1 : ℕ)) x.2.2
  rw [← h1] at q₁ q₂
  obtain ⟨a₁, a₂⟩ := rowMajor_div_mod' (a := (x.1.1 : ℕ)) x.1.2.2
  rw [← h2, ← q₁] at a₁ a₂
  exact ⟨a₁.symm, a₂.symm, q₂.symm⟩

/-- The number of rows `m d d'` of a path pencil. -/
theorem card_idx {m d d' : ℕ} : FinEnum.card ((Fin m × Fin d) × Fin d') = m * (d * d') := by
  rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin, Nat.mul_assoc]

/-- **The cyclic successor** in `Fin d'` is `t ↦ (t + 1) mod d'`. -/
theorem nextIdx_val {d' : ℕ} (t : Fin d') : (nextIdx t : ℕ) = ((t : ℕ) + 1) % d' := by
  unfold nextIdx
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have e : (t : ℕ) + 1 = d' := by have := t.2; omega
    rw [e, Nat.mod_self]

/-- The table of `pathPencil (blowup B d) cs d'` indexed by natural numbers. -/
def flatVal {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) {d : ℕ} (cs : List (Fin p × Fin d × Fin d))
    (d' : ℕ) : Matrix (Fin (m * (d * d'))) (Fin (n * (d * d'))) ℚ :=
  fun r c => pathPencil (blowup B d) cs d' (FinEnum.equiv.symm (Fin.cast card_idx.symm r))
    (FinEnum.equiv.symm (Fin.cast card_idx.symm c))

/-- `FMatAt (pathPencil (blowup B d) cs d')` is the table `flatVal B cs d'`. -/
theorem fMatAt_iff_flatVal {w : ℕ} {mem : ℕ → ℕ} {q f p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (cs : List (Fin p × Fin d × Fin d)) (d' : ℕ) :
    FMatAt w mem q (pathPencil (blowup B d) cs d') f ↔ MatAt w mem q (flatVal B cs d') f :=
  matAt_congr_dims card_idx card_idx fun i j => by
    simp only [Matrix.submatrix_apply, flatVal, Fin.cast_cast, Fin.cast_eq_self]

/-- **The contract of the selector.** -/
theorem ppSel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {PB CS Z f p m n d d' : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {cs : List (Fin p × Fin d × Fin d)}
    (hpb : x.regs pb = PB) (hcs : x.regs csp = CS) (hcsl : x.regs csl = cs.length) (hzp : x.regs zp = Z)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hnb : x.regs nb = n) (hdd : x.regs dd = d)
    (hdp : x.regs dp = d') (hdd2 : x.regs dd2 = d * d) (hB : RatFamAt w M₀ PB B f) (hC : CsListAt M₀ CS cs f)
    (hZ : RatAt w M₀ Z 0 f) (hfit : Fits w (f + m * (d * d') + n * (d * d') + d * d)) :
    SelSpec w ppSel x M₀ f (m * (d * d')) (n * (d * d')) 30 (flatVal B cs d') := by
  intro y r c hr hc hii hjj hy hmem
  have rr : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y.regs q = x.regs q := hy
  have r_pb : y.regs pb = PB := by rw [rr pb (by decide) (by decide), hpb]
  have r_cs : y.regs csp = CS := by rw [rr csp (by decide) (by decide), hcs]
  have r_csl : y.regs csl = cs.length := by rw [rr csl (by decide) (by decide), hcsl]
  have r_zp : y.regs zp = Z := by rw [rr zp (by decide) (by decide), hzp]
  have r_one : y.regs one = 1 := by rw [rr one (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [rr two (by decide) (by decide), htwo]
  have r_nb : y.regs nb = n := by rw [rr nb (by decide) (by decide), hnb]
  have r_dd : y.regs dd = d := by rw [rr dd (by decide) (by decide), hdd]
  have r_dp : y.regs dp = d' := by rw [rr dp (by decide) (by decide), hdp]
  have r_dd2 : y.regs dd2 = d * d := by rw [rr dd2 (by decide) (by decide), hdd2]
  -- positivity of the dimensions
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hd'pos : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hDD : 0 < d * d := Nat.mul_pos hdpos hdpos
  have hd'L : d' ≤ n * (d * d') :=
    (Nat.le_mul_of_pos_left d' hdpos).trans (Nat.le_mul_of_pos_left _ hnpos)
  have hdD : d ≤ d * d := Nat.le_mul_of_pos_left d hdpos
  -- the decoded row and column
  have hr' : r < FinEnum.card ((Fin m × Fin d) × Fin d') := by rw [card_idx]; exact hr
  have hc' : c < FinEnum.card ((Fin n × Fin d) × Fin d') := by rw [card_idx]; exact hc
  obtain ⟨r₁, r₂, r₃⟩ := idx_decode (m := m) (d := d) (d' := d') r hr'
  obtain ⟨c₁, c₂, c₃⟩ := idx_decode (m := n) (d := d) (d' := d') c hc'
  obtain ⟨xr, hxr⟩ : ∃ xr : (Fin m × Fin d) × Fin d', FinEnum.equiv.symm ⟨r, hr'⟩ = xr := ⟨_, rfl⟩
  obtain ⟨yc, hyc⟩ : ∃ yc : (Fin n × Fin d) × Fin d', FinEnum.equiv.symm ⟨c, hc'⟩ = yc := ⟨_, rfl⟩
  rw [hxr] at r₁ r₂ r₃
  rw [hyc] at c₁ c₂ c₃
  have hval : flatVal B cs d' ⟨r, hr⟩ ⟨c, hc⟩ =
      pathPencil (blowup B d) cs d' ((xr.1.1, xr.1.2), xr.2) ((yc.1.1, yc.1.2), yc.2) := by
    rw [← hxr, ← hyc]
    rfl
  have hdivs : r % d' ≤ r ∧ c % d' ≤ c ∧ r / d' ≤ r ∧ c / d' ≤ c ∧ r / d' % d ≤ r ∧ c / d' % d ≤ c ∧
      r / d' / d ≤ r ∧ c / d' / d ≤ c :=
    ⟨Nat.mod_le _ _, Nat.mod_le _ _, Nat.div_le_self _ _, Nat.div_le_self _ _,
      (Nat.mod_le _ _).trans (Nat.div_le_self _ _), (Nat.mod_le _ _).trans (Nat.div_le_self _ _),
      (Nat.div_le_self _ _).trans (Nat.div_le_self _ _), (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)⟩
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈⟩ := hdivs
  have hs' : c % d' < d' := Nat.mod_lt _ hd'pos
  have hf₁ : Fits w (r % d') := hfit.of_le (by omega)
  have hf₂ : Fits w (c % d') := hfit.of_le (by omega)
  have hf₃ : Fits w (c % d' + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w ((c % d' + 1) % d') := hfit.of_le (by have := Nat.mod_le (c % d' + 1) d'; omega)
  unfold ppSel
  by_cases h₁ : r % d' = (c % d' + 1) % d'
  · have hnext : nextIdx yc.2 = xr.2 := Fin.ext (by rw [nextIdx_val, c₃, r₃]; exact h₁.symm)
    by_cases h₂ : c % d' < cs.length
    · obtain ⟨z, hz⟩ : ∃ z, cs[c % d']? = some z := ⟨_, List.getElem?_eq_getElem h₂⟩
      have hz' : cs[(yc.2 : ℕ)]? = some z := by rw [c₃]; exact hz
      have hval' := hval.trans (pathPencil_blowup_apply_some B xr.1.1 xr.1.2 xr.2 yc.1.1 yc.1.2 yc.2 hz')
      have hK := hC.get hz
      obtain ⟨K, hKe⟩ : ∃ K, (FinEnum.equiv z : ℕ) = K := ⟨_, rfl⟩
      rw [hKe] at hK
      obtain ⟨z₁, z₂, z₃⟩ := csIdx_decode z
      rw [hKe] at z₁ z₂ z₃
      have hCl : CS + cs.length < f := hC.1
      have m₁ : y.mem (CS + 1 + c % d') = K := by rw [hmem _ (by omega), hK]
      have hf₅ : Fits w (CS + 1) := hfit.of_le (by omega)
      have hf₆ : Fits w (CS + 1 + c % d') := hfit.of_le (by omega)
      have hf₇ : Fits w (r / d') := hfit.of_le (by omega)
      have hf₈ : Fits w (c / d') := hfit.of_le (by omega)
      have hf₉ : Fits w (r / d' % d) := hfit.of_le (by omega)
      have hf₁₀ : Fits w (K % (d * d)) := hfit.of_le (by have := Nat.mod_lt K hDD; omega)
      have hf₁₁ : Fits w (K % (d * d) / d) :=
        hfit.of_le (by have := Nat.mod_lt K hDD; have := Nat.div_le_self (K % (d * d)) d; omega)
      have hf₁₂ : Fits w (c / d' % d) := hfit.of_le (by omega)
      have hf₁₃ : Fits w (K % d) := hfit.of_le (by have := Nat.mod_lt K hdpos; omega)
      by_cases h₃ : r / d' % d = K % (d * d) / d
      · by_cases h₄ : c / d' % d = K % d
        · have e₁ : xr.1.2 = z.2.1 := Fin.ext (by rw [r₂, z₂]; exact h₃)
          have e₂ : yc.1.2 = z.2.2 := Fin.ext (by rw [c₂, z₃]; exact h₄)
          rw [ite_eq_left ⟨hnext, e₁, e₂⟩] at hval'
          obtain ⟨f₁, f₂', f₃'⟩ := famEntry hB z.1 xr.1.1 yc.1.1
          rw [z₁, r₁, c₁] at f₂' f₃'
          rw [z₁] at f₁
          have hzp : (z.1 : ℕ) < p := z.1.2
          rw [z₁] at hzp
          have hpf : PB + 2 + p < f := hB.1
          have m₂ : y.mem (PB + 3 + K / (d * d)) = M₀ (PB + 3 + K / (d * d)) := hmem _ f₁
          have m₃ : y.mem (M₀ (PB + 3 + K / (d * d)) + (r / d' / d * n + c / d' / d + 2)) =
              M₀ (M₀ (PB + 3 + K / (d * d)) + (r / d' / d * n + c / d' / d + 2)) := hmem _ f₂'
          have hf₁₄ : Fits w (r / d' / d) := hfit.of_le (by omega)
          have hf₁₅ : Fits w (c / d' / d) := hfit.of_le (by omega)
          have hf₁₆ : Fits w (K / (d * d)) := hfit.of_le (by omega)
          have hf₁₇ : Fits w 3 := hfit.of_le (by omega)
          have hf₁₈ : Fits w (PB + 3) := hfit.of_le (by omega)
          have hf₁₉ : Fits w (PB + 3 + K / (d * d)) := hfit.of_le (by omega)
          have hf₂₀ : Fits w (r / d' / d * n) := hfit.of_le (by omega)
          have hf₂₁ : Fits w (r / d' / d * n + c / d' / d) := hfit.of_le (by omega)
          have hf₂₂ : Fits w (r / d' / d * n + c / d' / d + 2) := hfit.of_le (by omega)
          have hf₂₃ : Fits w (M₀ (PB + 3 + K / (d * d)) + (r / d' / d * n + c / d' / d + 2)) :=
            hfit.of_le (by omega)
          wram_exec [hii, hjj, r_dp, r_one, h₁, r_csl, h₂, r_cs, m₁, r_dd, r_dd2, h₃, h₄, r_pb, r_nb, r_two,
            m₂, m₃]
          refine ⟨rfl, fun q hq hp => ?_, ?_⟩
          · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 ∧ q ≠ s6 ∧ q ≠ s7 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
            obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hq'
            wram_simp
          · wram_simp
            rw [hval']
            exact f₃'
        · have h₄' : ¬ (nextIdx yc.2 = xr.2 ∧ xr.1.2 = z.2.1 ∧ yc.1.2 = z.2.2) := fun h =>
            h₄ (by rw [← z₃, ← c₂]; exact congrArg Fin.val h.2.2)
          rw [ite_eq_right h₄'] at hval'
          wram_exec [hii, hjj, r_dp, r_one, h₁, r_csl, h₂, r_cs, m₁, r_dd, r_dd2, h₃, h₄, r_zp]
          refine ⟨rfl, fun q hq hp => ?_, ?_⟩
          · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 ∧ q ≠ s6 ∧ q ≠ s7 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
            obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hq'
            wram_simp
          · wram_simp
            rw [hval']
            exact hZ
      · have h₃' : ¬ (nextIdx yc.2 = xr.2 ∧ xr.1.2 = z.2.1 ∧ yc.1.2 = z.2.2) := fun h =>
          h₃ (by rw [← z₂, ← r₂]; exact congrArg Fin.val h.2.1)
        rw [ite_eq_right h₃'] at hval'
        wram_exec [hii, hjj, r_dp, r_one, h₁, r_csl, h₂, r_cs, m₁, r_dd, r_dd2, h₃, r_zp]
        refine ⟨rfl, fun q hq hp => ?_, ?_⟩
        · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 ∧ q ≠ s6 ∧ q ≠ s7 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
          obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hq'
          wram_simp
        · wram_simp
          rw [hval']
          exact hZ
    · have hval' := hval.trans (pathPencil_blowup_apply_none B xr.1.1 xr.1.2 xr.2 yc.1.1 yc.1.2 yc.2
        (by rw [c₃]; omega))
      wram_exec [hii, hjj, r_dp, r_one, h₁, r_csl, h₂, r_zp]
      refine ⟨rfl, fun q hq hp => ?_, ?_⟩
      · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 := by
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
        obtain ⟨n₁, n₂, n₃⟩ := hq'
        wram_simp
      · wram_simp
        rw [hval']
        exact hZ
  · have hnext : nextIdx yc.2 ≠ xr.2 := fun h =>
      h₁ (by have := congrArg Fin.val h; rw [nextIdx_val, c₃, r₃] at this; exact this.symm)
    have hval' := hval.trans (pathPencil_blowup_apply_ne B xr.1.1 xr.1.2 xr.2 yc.1.1 yc.1.2 yc.2 hnext)
    wram_exec [hii, hjj, r_dp, r_one, h₁, r_zp]
    refine ⟨rfl, fun q hq hp => ?_, ?_⟩
    · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
      obtain ⟨n₁, n₂, n₃⟩ := hq'
      wram_simp
    · wram_simp
      rw [hval']
      exact hZ

/-- **The path pencil on the word RAM.** For a family `B` of `p` rational `m × n` matrices at `pb` (`RatFamAt`), a
list `cs` of members of the blow-up family `blowup B d` at `csp` (`CsListAt`), both below the frontier `f`, and `d`,
`d'` in `dd`, `dp`, the program writes `pathPencil (blowup B d) cs d'` (`FMatAt`), whose entries point to entries of
`B` or to one rational `0`, and leaves its address in `res`, within `time m n d d'` instructions and `alloc m n d d'`
cells. Memory below `f`, `pb`, `csp`, `dd` and `dp` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {PB CS f p m n d d' : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {cs : List (Fin p × Fin d × Fin d)}
    (hf : x.regs frontier = f) (hpb : x.regs pb = PB) (hcs : x.regs csp = CS) (hdd : x.regs dd = d)
    (hdp : x.regs dp = d') (hB : RatFamAt w x.mem PB B f) (hC : CsListAt x.mem CS cs f)
    (hfit : Fits w (f + alloc m n d d')) :
    ∃ y, ExecWithin w program x y (time m n d d') ∧
      FMatAt w y.mem (y.regs res) (pathPencil (blowup B d) cs d') (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc m n d d' ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pb = PB ∧
      y.regs csp = CS ∧ y.regs dd = d ∧ y.regs dp = d' := by
  unfold alloc at hfit
  have hB' := hB
  obtain ⟨hPf, -, hmm, hmn, -⟩ := hB'
  have hC' := hC
  obtain ⟨hCf, hCl, -⟩ := hC'
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (zeroInit_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, c₃, c₄, hz, hm₁, hr₁⟩
  have r_pb : y₁.regs pb = PB := by rw [hr₁ pb (by decide), hpb]
  have r_cs : y₁.regs csp = CS := by rw [hr₁ csp (by decide), hcs]
  have r_dd : y₁.regs dd = d := by rw [hr₁ dd (by decide), hdd]
  have r_dp : y₁.regs dp = d' := by rw [hr₁ dp (by decide), hdp]
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (d * d) := hfit.of_le (by omega)
  have hf₄ : Fits w (d * d') := hfit.of_le (by omega)
  have hf₅ : Fits w (m * (d * d')) := hfit.of_le (by omega)
  have hf₆ : Fits w (n * (d * d')) := hfit.of_le (by omega)
  have m₁ : y₁.mem (PB + 1) = m := by rw [hm₁ _ (by omega), hmm]
  have m₂ : y₁.mem (PB + 2) = n := by rw [hm₁ _ (by omega), hmn]
  have m₃ : y₁.mem CS = cs.length := by rw [hm₁ _ (by omega), hCl]
  wram_exec [r_pb, c₁, c₂, m₁, m₂, m₃, r_cs, r_dd, r_dp]
  refine WP.name fun y₂ hy₂ => ?_
  have d₁ : ∀ q : Fin 40, q ≠ t → q ≠ s0 → q ≠ nb → q ≠ csl → q ≠ dd2 → q ≠ s1 → q ≠ nr → q ≠ nc →
      y₂.regs q = y₁.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by subst hy₂; wram_simp
  have d₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have d₃ : y₂.regs nr = m * (d * d') := by subst hy₂; wram_simp [r_pb, c₁, m₁, r_dd, r_dp]
  have d₄ : y₂.regs nc = n * (d * d') := by subst hy₂; wram_simp [r_pb, c₂, m₂, r_dd, r_dp]
  have d₅ : y₂.regs nb = n := by subst hy₂; wram_simp [r_pb, c₂, m₂]
  have d₆ : y₂.regs csl = cs.length := by subst hy₂; wram_simp [r_cs, m₃]
  have d₇ : y₂.regs dd2 = d * d := by subst hy₂; wram_simp [r_dd]
  have k : ∀ q : Fin 40, q ≠ t → q ≠ s0 → q ≠ nb → q ≠ csl → q ≠ dd2 → q ≠ s1 → q ≠ nr → q ≠ nc →
      q ∉ zeroRegs → y₂.regs q = x.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
    rw [d₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, hr₁ q h₉]
  have k_pb : y₂.regs pb = PB := by
    rw [k pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpb]
  have k_cs : y₂.regs csp = CS := by
    rw [k csp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hcs]
  have k_dd : y₂.regs dd = d := by
    rw [k dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdd]
  have k_dp : y₂.regs dp = d' := by
    rw [k dp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdp]
  have k_zp : y₂.regs zp = f := by
    rw [d₁ zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₃]
  have k_one : y₂.regs one = 1 := by
    rw [d₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₁]
  have k_two : y₂.regs two = 2 := by
    rw [d₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₂]
  have k_fr : y₂.regs frontier = f + 6 := by
    rw [d₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), c₄]
  have hB₂ : RatFamAt w y₂.mem PB B (f + 6) := by
    rw [d₂]; exact (hB.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hC₂ : CsListAt y₂.mem CS cs (f + 6) := by
    rw [d₂]; exact (hC.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hz₂ : RatAt w y₂.mem f 0 (f + 6) := by rw [d₂]; exact hz
  wram_call (core_exec ppSel y₂ (M₀ := y₂.mem) (f := f + 6) k_fr le_rfl d₃ d₄ k_one k_two
    (fun _ _ => rfl) (ppSel_spec y₂ k_pb k_cs d₆ k_zp k_one k_two d₅ k_dd k_dp d₇ hB₂ hC₂ hz₂
      (hfit.of_le (by omega)))
    (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  refine ⟨by unfold time; omega, by rw [k₁]; exact (fMatAt_iff_flatVal B cs d').2 k₂, by omega,
    by unfold alloc; omega, fun a ha => by rw [k₄ a (by omega), d₂, hm₁ a ha], ?_, ?_, ?_, ?_⟩
  · rw [k₅ pb (by decide) (by decide), k_pb]
  · rw [k₅ csp (by decide) (by decide), k_cs]
  · rw [k₅ dd (by decide) (by decide), k_dd]
  · rw [k₅ dp (by decide) (by decide), k_dp]

/-- `PathPencilW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB CS f p m n d d' : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {cs : List (Fin p × Fin d × Fin d)}
    (hf : x.regs (g frontier) = f) (hpb : x.regs (g pb) = PB) (hcs : x.regs (g csp) = CS)
    (hdd : x.regs (g dd) = d) (hdp : x.regs (g dp) = d') (hB : RatFamAt w x.mem PB B f)
    (hC : CsListAt x.mem CS cs f) (hfit : Fits w (f + alloc m n d d')) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n d d') ∧
      FMatAt w y.mem (y.regs (g res)) (pathPencil (blowup B d) cs d') (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n d d' ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pb) = PB ∧ y.regs (g csp) = CS ∧ y.regs (g dd) = d ∧ y.regs (g dp) = d' ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpb hcs hdd hdp hB hC hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PathPencilW

/-! ### The pencil `A₀ ⊗ I_{d'} + c C'` on the word RAM -/

namespace PencilW

/-! #### Layout -/

/-- `card (α × Fin d') = card α · d'`. -/
theorem card_prod_fin {α : Type*} [FinEnum α] {d' : ℕ} : FinEnum.card (α × Fin d') = FinEnum.card α * d' := by
  rw [finEnum_card_prod, finEnum_card_fin]

/-- Index `t` of `α × Fin d'` is `(e⁻¹ (t / d'), t % d')`. -/
theorem symm_prod_fin {α : Type*} [FinEnum α] {d' : ℕ} (t : Fin (FinEnum.card (α × Fin d')))
    (h : (t : ℕ) / d' < FinEnum.card α) :
    (FinEnum.equiv.symm t : α × Fin d').1 = FinEnum.equiv.symm ⟨t / d', h⟩ ∧
      ((FinEnum.equiv.symm t : α × Fin d').2 : ℕ) = t % d' := by
  have h1 := finEnum_equiv_symm_prod_fst_val (α := α) (β := Fin d') t
  have h2 := finEnum_equiv_symm_prod_snd_val (α := α) (β := Fin d') t
  rw [finEnum_card_fin] at h1
  rw [finEnum_equiv_fin_val, finEnum_card_fin] at h2
  exact ⟨(Equiv.eq_symm_apply _).2 (Fin.ext h1), h2⟩

/-- **The pencil on flattened matrices**: for `A₀ : K₀ × L₀` and `C : K₀ d' × L₀ d'`, entry `(r, k)` is
`A₀[r / d', k / d'] + c C[r, k]` if `r ≡ k (mod d')` and `0 + c C[r, k]` otherwise. -/
def flatVal {K₀ L₀ d' : ℕ} (A₀ : Matrix (Fin K₀) (Fin L₀) ℚ) (C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ)
    (c : ℚ) : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ :=
  fun r k => (if (r : ℕ) % d' = (k : ℕ) % d' then
    A₀ ⟨r / d', div_lt_of_lt_mul' r.2⟩ ⟨k / d', div_lt_of_lt_mul' k.2⟩ else 0) + c * C r k

/-- `C : Matrix (α × Fin d') (β × Fin d') ℚ` flattened through the enumerations. -/
def flatC {α β : Type*} [FinEnum α] [FinEnum β] {d' : ℕ} (C : Matrix (α × Fin d') (β × Fin d') ℚ) :
    Matrix (Fin (FinEnum.card α * d')) (Fin (FinEnum.card β * d')) ℚ :=
  fun r k => C (FinEnum.equiv.symm (Fin.cast card_prod_fin.symm r))
    (FinEnum.equiv.symm (Fin.cast card_prod_fin.symm k))

/-- `FMatAt C` is the flattened matrix `flatC C`. -/
theorem fMatAt_iff_flatC {w : ℕ} {mem : ℕ → ℕ} {q f : ℕ} {α β : Type*} [FinEnum α] [FinEnum β] {d' : ℕ}
    (C : Matrix (α × Fin d') (β × Fin d') ℚ) : FMatAt w mem q C f ↔ MatAt w mem q (flatC C) f :=
  matAt_congr_dims card_prod_fin card_prod_fin fun i j => by
    simp only [Matrix.submatrix_apply, flatC, Fin.cast_cast, Fin.cast_eq_self]

/-- **The layout of the pencil**: `FMatAt (A₀ ⊗ₖ I_{d'} + c • C)` is the flattened pencil of the flattened `A₀` and
`C`. -/
theorem fMatAt_iff {w : ℕ} {mem : ℕ → ℕ} {q f : ℕ} {α β : Type*} [FinEnum α] [FinEnum β] {d' : ℕ}
    (A₀ : Matrix α β ℚ) (C : Matrix (α × Fin d') (β × Fin d') ℚ) (c : ℚ) :
    FMatAt w mem q (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) f ↔
      MatAt w mem q (flatVal (A₀.submatrix FinEnum.equiv.symm FinEnum.equiv.symm) (flatC C) c) f :=
  matAt_congr_dims card_prod_fin card_prod_fin fun i j => by
    have hi : (i : ℕ) / d' < FinEnum.card α := div_lt_of_lt_mul' (lt_of_lt_of_eq i.2 card_prod_fin)
    have hj : (j : ℕ) / d' < FinEnum.card β := div_lt_of_lt_mul' (lt_of_lt_of_eq j.2 card_prod_fin)
    obtain ⟨i₁, i₂⟩ := symm_prod_fin i hi
    obtain ⟨j₁, j₂⟩ := symm_prod_fin j hj
    show _ = (if (i : ℕ) % d' = (j : ℕ) % d' then
      A₀ (FinEnum.equiv.symm ⟨(i : ℕ) / d', hi⟩) (FinEnum.equiv.symm ⟨(j : ℕ) / d', hj⟩) else 0) +
        c * C (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases h : (i : ℕ) % d' = (j : ℕ) % d'
    · rw [ite_eq_left (Fin.ext (by rw [i₂, j₂, h])), ite_eq_left h, mul_one, i₁, j₁]
    · rw [ite_eq_right (fun h' => h (i₂.symm.trans ((congrArg Fin.val h').trans j₂))), ite_eq_right h,
        mul_zero]

/-! #### Registers -/

/-- The first operand of the rational routines (bank register `RatArith.pa`). -/
abbrev rPa : Fin 101 := 57
/-- The second operand of the rational routines (bank register `RatArith.pb`). -/
abbrev rPb : Fin 101 := 58
/-- The radix of the rational routines (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 101 := 59
/-- The half width of the rational routines (bank register `RatArith.half`). -/
abbrev rHalf : Fin 101 := 60
/-- The frontier of the rational routines (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 101 := 61
/-- The result of the rational routines (bank register `RatArith.res`). -/
abbrev rRes : Fin 101 := 62
/-- Input: the matrix `A₀` (preserved). -/
abbrev pA : Fin 101 := 77
/-- Input: the matrix `C` (preserved). -/
abbrev pC : Fin 101 := 78
/-- Input: the rational `c` (preserved). -/
abbrev pc : Fin 101 := 79
/-- Input: `d'` (preserved). -/
abbrev dp : Fin 101 := 80
/-- The radix (preserved). -/
abbrev beta : Fin 101 := 81
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 101 := 82
/-- The frontier. -/
abbrev frontier : Fin 101 := 83
/-- Output: the matrix, at the initial frontier. -/
abbrev res : Fin 101 := 84
/-- Constant one. -/
abbrev one : Fin 101 := 85
/-- Constant two. -/
abbrev two : Fin 101 := 86
/-- The number `K₀` of rows of `A₀`. -/
abbrev k0 : Fin 101 := 87
/-- The number `L₀` of columns of `A₀`. -/
abbrev l0 : Fin 101 := 88
/-- `K₀ d'`. -/
abbrev nK : Fin 101 := 89
/-- `L₀ d'`. -/
abbrev nL : Fin 101 := 90
/-- The number `K₀ d' · L₀ d'` of entries. -/
abbrev cnt : Fin 101 := 91
/-- The entry pointer cells, at `f + 2`. -/
abbrev base : Fin 101 := 92
/-- The entry index `e`. -/
abbrev idx : Fin 101 := 93
/-- The row `e / (L₀ d')`. -/
abbrev rr : Fin 101 := 94
/-- The column `e % (L₀ d')`. -/
abbrev cc : Fin 101 := 95
/-- Scratch: pointers. -/
abbrev t : Fin 101 := 96
/-- Scratch. -/
abbrev s : Fin 101 := 97
/-- The product `c C[r, k]`. -/
abbrev prod : Fin 101 := 98
/-- Scratch. -/
abbrev sx : Fin 101 := 99
/-- Scratch. -/
abbrev sy : Fin 101 := 100

/-! #### The program -/

/-- The pointer store of one entry: the address in `t` goes into the entry pointer cell `base + idx`. -/
def storeP : Code .standard 101 := ram[ s ← base + idx; *s ← t; idx ← idx + one ]

/-- One entry `e`, with row `r = e / (L₀ d')` and column `k = e % (L₀ d')`: the product `c C[r, k]` (`RatMul`), the
sum `A₀[r / d', k / d'] + c C[r, k]` (`RatAdd`), and the pointer of the sum if `r ≡ k (mod d')` and of the product
otherwise in the entry pointer cell (`storeP`). -/
def entryBody : Code .standard 101 := ram[
  rr ← idx / nL; cc ← idx % nL;
  t ← pC + two; t ← t + idx; t ← *t;
  rPa ← pc; rPb ← t; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  prod ← rRes; frontier ← rFrontier;
  sx ← rr / dp; sy ← cc / dp; t ← pA + two; s ← sx * l0; s ← s + sy; t ← t + s; t ← *t;
  rPa ← t; rPb ← prod; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← rFrontier; sx ← rr % dp; sy ← cc % dp;
  if sx = sy then [ t ← rRes ] else [ t ← prod ];
  ⟪storeP⟫ ]

/-- **The pencil** `A₀ ⊗ I_{d'} + c C`, for the matrices `A₀` at `pA` and `C` at `pC`, the rational `c` at `pc` and
`d'` in `dp`: the header `K₀ d', L₀ d'` and the entry pointer cells at the frontier, then `entryBody` for every
entry. -/
def program : Code .standard 101 := ram[
  one ← #1; two ← #2;
  k0 ← *pA; t ← pA + one; l0 ← *t;
  nK ← k0 * dp; nL ← l0 * dp; cnt ← nK * nL;
  res ← frontier; *res ← nK; t ← res + one; *t ← nL; base ← res + two; frontier ← base + cnt; idx ← #0;
  while idx < cnt do [ ⟪entryBody⟫ ] ]

/-- The instruction bound of one entry, for entries of `A₀`, `C` and `c` of at most `β` bits and `ℓ` digits. -/
def entryTime (β ℓ : ℕ) : ℕ := RatMul.time (2 * β) (2 * ℓ) + RatAdd.time (3 * β) (3 * ℓ) + 33

/-- The cells allocated by one entry: a product and a sum. -/
def entryAlloc (β ℓ : ℕ) : ℕ := RatMul.alloc (2 * β) (2 * ℓ) + RatAdd.alloc (3 * β) (3 * ℓ)

/-- The number `K₀ d' · L₀ d'` of entries. -/
def ents (K₀ L₀ d' : ℕ) : ℕ := K₀ * d' * (L₀ * d')

/-- The instruction bound. -/
def time (K₀ L₀ d' β ℓ : ℕ) : ℕ := ents K₀ L₀ d' * (entryTime β ℓ + 2) + 20

/-- The cells allocated at the frontier (an upper bound). -/
def alloc (K₀ L₀ d' β ℓ : ℕ) : ℕ := ents K₀ L₀ d' * (entryAlloc β ℓ + 1) + K₀ * d' + L₀ * d' + 2

/-- The invariant of the loop over the entries after `e` rounds, for the initial data `x`, the initial frontier `f`
and the cells `Al` allocated by an entry: the registers, the header, the entries `(r, k)` with `r (L₀ d') + k < e`
(each at or above `f + 2 + K₀ d' · L₀ d'`, with its two pointers above it), the frontier and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 101) {K₀ L₀ d' : ℕ} (A₀ : Matrix (Fin K₀) (Fin L₀) ℚ)
    (C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ) (c : ℚ) (f Al e : ℕ) (y : Data 101) : Prop :=
  y.regs pA = x.regs pA ∧ y.regs pC = x.regs pC ∧ y.regs pc = x.regs pc ∧ y.regs dp = d' ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs l0 = L₀ ∧ y.regs nL = L₀ * d' ∧ y.regs cnt = ents K₀ L₀ d' ∧ y.regs base = f + 2 ∧
    f + 2 + ents K₀ L₀ d' ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + ents K₀ L₀ d' + e * Al ∧
    y.mem f = K₀ * d' ∧ y.mem (f + 1) = L₀ * d' ∧
    (∀ (r : Fin (K₀ * d')) (k : Fin (L₀ * d')), (r : ℕ) * (L₀ * d') + k < e →
      f + 2 + ents K₀ L₀ d' ≤ y.mem (f + 2 + (r * (L₀ * d') + k)) ∧
      y.mem (f + 2 + (r * (L₀ * d') + k)) + 2 ≤ y.mem (y.mem (f + 2 + (r * (L₀ * d') + k))) ∧
      y.mem (f + 2 + (r * (L₀ * d') + k)) + 2 ≤ y.mem (y.mem (f + 2 + (r * (L₀ * d') + k)) + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + (r * (L₀ * d') + k))) (flatVal A₀ C c r k) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **The pointer store.** From the data `y₀` at the start of entry `e < K₀ d' · L₀ d'` (with the invariant) and the
data `y₃` before `storeP`, which holds in `t` the address `P` of the entry `(r, k)` of the pencil (with its two
pointers above it, at or above the frontier of `y₀`), `storeP` reaches the invariant after `e + 1` rounds. -/
theorem storeP_exec {w : ℕ} (x y₀ y₃ : Data 101) {K₀ L₀ d' : ℕ} {A₀ : Matrix (Fin K₀) (Fin L₀) ℚ}
    {C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ} {c : ℚ} {f Al e P : ℕ}
    (hy₀ : Inv w x A₀ C c f Al e y₀) (he : y₀.regs idx = e) (hlt : e < ents K₀ L₀ d')
    (hfit : Fits w (f + 2 + ents K₀ L₀ d' + ents K₀ L₀ d' * Al))
    (hregs : ∀ q : Fin 101, 77 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ t → q ≠ s → q ≠ prod → q ≠ frontier →
      q ≠ sx → q ≠ sy → y₃.regs q = y₀.regs q)
    (hmem : ∀ a < y₀.regs frontier, y₃.mem a = y₀.mem a) (ht : y₃.regs t = P)
    (hP : y₀.regs frontier ≤ P) (hP₀ : P + 2 ≤ y₃.mem P) (hP₁ : P + 2 ≤ y₃.mem (P + 1))
    (r : Fin (K₀ * d')) (k : Fin (L₀ * d')) (hrk : (r : ℕ) * (L₀ * d') + k = e)
    (hR : RatAt w y₃.mem P (flatVal A₀ C c r k) (y₃.regs frontier))
    (hF : y₃.regs frontier ≤ y₀.regs frontier + Al) :
    ∃ z, ExecWithin w storeP y₃ z 3 ∧ Inv w x A₀ C c f Al (e + 1) z ∧ z.regs idx = e + 1 := by
  obtain ⟨g_pA, g_pC, g_pc, g_dp, g_beta, g_half, g_res, g_one, g_two, g_l0, g_nL, g_cnt, g_base,
    hF0, hF1, hk0, hk1, hent, hmem0⟩ := hy₀
  obtain ⟨F, hFr⟩ : ∃ F, y₀.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hent hmem hP hF
  obtain ⟨KL, hKL⟩ : ∃ v, ents K₀ L₀ d' = v := ⟨_, rfl⟩
  rw [hKL] at hlt hF0 hF1 g_cnt hent hfit
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at hR hF
  have hPF₃ : P + 1 < F₃ := hR.1
  have y₃base : y₃.regs base = f + 2 := by
    rw [hregs base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_base]
  have y₃idx : y₃.regs idx = e := by
    rw [hregs idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), he]
  have y₃one : y₃.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_one]
  have heA : (e + 1) * Al ≤ KL * Al := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * Al = e * Al + Al := Nat.succ_mul _ _
  have hfo : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfo1 : Fits w (e + 1) := hfit.of_le (by omega)
  unfold storeP
  wram_exec [y₃base, y₃idx, ht, y₃one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r' k' hrk' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hregs pA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pA]
  · wram_simp
    rw [hregs pC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pC]
  · wram_simp
    rw [hregs pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pc]
  · wram_simp
    rw [hregs dp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dp]
  · wram_simp
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · wram_simp
    rw [hregs half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · wram_simp
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_res]
  · wram_simp
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_one]
  · wram_simp
    rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_two]
  · wram_simp
    rw [hregs l0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_l0]
  · wram_simp
    rw [hregs nL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_nL]
  · wram_simp
    rw [hregs cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_cnt, hKL]
  · wram_simp
    rw [hregs base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_base]
  · wram_simp; rw [hF₃, hKL]; omega
  · wram_simp; rw [hF₃, hKL]; omega
  · wram_simp; rw [hmem f (by omega), hk0]
  · wram_simp; rw [hmem (f + 1) (by omega), hk1]
  · rw [hKL]
    by_cases hEq : (r' : ℕ) * (L₀ * d') + k' = e
    · obtain ⟨q₁, q₂⟩ := rowMajor_div_mod' (a := (r' : ℕ)) k'.2
      obtain ⟨p₁, p₂⟩ := rowMajor_div_mod' (a := (r : ℕ)) k.2
      rw [hEq] at q₁ q₂
      rw [hrk] at p₁ p₂
      have hr'' : r' = r := Fin.ext (q₁.symm.trans p₁)
      have hk'' : k' = k := Fin.ext (q₂.symm.trans p₂)
      subst hr'' hk''
      rw [hEq]
      wram_simp [hF₃]
      refine ⟨by omega, hP₀, hP₁, ?_⟩
      exact RatVec.ratAt_update_of_lt hR (by omega) (by omega) (by omega)
    · have hlt' : (r' : ℕ) * (L₀ * d') + k' < e := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent r' k' hlt'
      generalize flatVal A₀ C c r' k' = v' at h₄ ⊢
      have hP' := h₄.1
      have r₀ : y₃.mem (f + 2 + (r' * (L₀ * d') + k')) = y₀.mem (f + 2 + (r' * (L₀ * d') + k')) :=
        hmem _ (by omega)
      have r₁ : y₃.mem (y₀.mem (f + 2 + (r' * (L₀ * d') + k'))) =
          y₀.mem (y₀.mem (f + 2 + (r' * (L₀ * d') + k'))) := hmem _ (by omega)
      have r₂ : y₃.mem (y₀.mem (f + 2 + (r' * (L₀ * d') + k')) + 1) =
          y₀.mem (y₀.mem (f + 2 + (r' * (L₀ * d') + k')) + 1) := hmem _ (by omega)
      wram_simp [r₀, r₁, r₂, hF₃]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact RatVec.ratAt_update_of_lt ((h₄.mono_mem fun a ha => hmem a ha).mono (by omega)) (by omega)
        (by omega) (by omega)
  · wram_simp
    rw [hmem a (by omega), hmem0 a ha]

set_option maxHeartbeats 4000000 in
/-- **One entry.** From the invariant after `e < K₀ d' · L₀ d'` rounds, `entryBody` reaches the invariant after `e + 1`
rounds within `entryTime β ℓ` instructions. -/
theorem entryBody_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 101) {K₀ L₀ d' : ℕ}
    {A₀ : Matrix (Fin K₀) (Fin L₀) ℚ} {C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ} {c : ℚ} {f bb ℓ : ℕ}
    (hA : MatAt w x.mem (x.regs pA) A₀ f) (hC : MatAt w x.mem (x.regs pC) C f)
    (hcR : RatAt w x.mem (x.regs pc) c f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ bb) (hAd : ∀ i j, ratDigits w (A₀ i j) ≤ ℓ)
    (hCb : ∀ i j, ratBits (C i j) ≤ bb) (hCd : ∀ i j, ratDigits w (C i j) ≤ ℓ)
    (hcb : ratBits c ≤ bb) (hcd : ratDigits w c ≤ ℓ)
    (hfit : Fits w (f + 2 + ents K₀ L₀ d' + ents K₀ L₀ d' * entryAlloc bb ℓ)) (y : Data 101)
    (hy : Inv w x A₀ C c f (entryAlloc bb ℓ) (y.regs idx) y) (hlt : y.regs idx < ents K₀ L₀ d') :
    ∃ z, ExecWithin w entryBody y z (entryTime bb ℓ) ∧
      Inv w x A₀ C c f (entryAlloc bb ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  have hy₀ := hy
  obtain ⟨g_pA, g_pC, g_pc, g_dp, g_beta, g_half, -, -, g_two, g_l0, g_nL, -, -, hF0, hF, -, -, -, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF
  obtain ⟨KL, hKL⟩ : ∃ v, ents K₀ L₀ d' = v := ⟨_, rfl⟩
  obtain ⟨Al, hAl⟩ : ∃ v, entryAlloc bb ℓ = v := ⟨_, rfl⟩
  obtain ⟨MA, hMA⟩ : ∃ v, RatMul.alloc (2 * bb) (2 * ℓ) = v := ⟨_, rfl⟩
  obtain ⟨AA, hAA⟩ : ∃ v, RatAdd.alloc (3 * bb) (3 * ℓ) = v := ⟨_, rfl⟩
  have hKLdef : K₀ * d' * (L₀ * d') = KL := hKL
  have hal : Al = MA + AA := by rw [← hAl, ← hMA, ← hAA]; rfl
  have hfit' := hfit
  rw [hKL, hAl] at hfit'
  rw [hKL] at hlt hF0
  rw [hKL, hAl] at hF
  obtain ⟨PA, hPA⟩ : ∃ q, x.regs pA = q := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ q, x.regs pC = q := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ q, x.regs pc = q := ⟨_, rfl⟩
  rw [hPA] at hA g_pA
  rw [hPC] at hC g_pC
  rw [hPc] at hcR g_pc
  -- the row and the column
  have hLd : 0 < L₀ * d' :=
    Nat.pos_of_ne_zero fun h0 => by rw [← hKLdef, h0, Nat.mul_zero] at hlt; omega
  have hd' : 0 < d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hLd; omega
  obtain ⟨r, hr⟩ : ∃ r, e / (L₀ * d') = r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, e % (L₀ * d') = k := ⟨_, rfl⟩
  have hrK : r < K₀ * d' := hr ▸ (Nat.div_lt_iff_lt_mul hLd).2 (by rw [hKLdef]; exact hlt)
  have hkL : k < L₀ * d' := hk ▸ Nat.mod_lt _ hLd
  have hrk : e = r * (L₀ * d') + k := by
    rw [← hr, ← hk, Nat.mul_comm]; exact (Nat.div_add_mod e (L₀ * d')).symm
  have hre : r ≤ e := by rw [← hr]; exact Nat.div_le_self e (L₀ * d')
  have hke : k ≤ e := by rw [← hk]; exact Nat.mod_le e (L₀ * d')
  -- the quotients and remainders by `d'`, as opaque numbers
  obtain ⟨xq, hxq⟩ : ∃ v, r / d' = v := ⟨_, rfl⟩
  obtain ⟨yq, hyq⟩ : ∃ v, k / d' = v := ⟨_, rfl⟩
  obtain ⟨xm, hxm⟩ : ∃ v, r % d' = v := ⟨_, rfl⟩
  obtain ⟨ym, hym⟩ : ∃ v, k % d' = v := ⟨_, rfl⟩
  have hxK : xq < K₀ := hxq ▸ div_lt_of_lt_mul' hrK
  have hyL : yq < L₀ := hyq ▸ div_lt_of_lt_mul' hkL
  have hxr : xq ≤ r := hxq ▸ Nat.div_le_self r d'
  have hyk : yq ≤ k := hyq ▸ Nat.div_le_self k d'
  have hxmr : xm ≤ r := hxm ▸ Nat.mod_le r d'
  have hymk : ym ≤ k := hym ▸ Nat.mod_le k d'
  -- the entries read
  obtain ⟨cv, hcv⟩ : ∃ v, C ⟨r, hrK⟩ ⟨k, hkL⟩ = v := ⟨_, rfl⟩
  obtain ⟨av, hav⟩ : ∃ v, A₀ ⟨xq, hxK⟩ ⟨yq, hyL⟩ = v := ⟨_, rfl⟩
  have hcvb : ratBits cv ≤ bb := hcv ▸ hCb _ _
  have hcvd : ratDigits w cv ≤ ℓ := hcv ▸ hCd _ _
  have havb : ratBits av ≤ bb := hav ▸ hAb _ _
  have havd : ratDigits w av ≤ ℓ := hav ▸ hAd _ _
  have hval : flatVal A₀ C c ⟨r, hrK⟩ ⟨k, hkL⟩ = (if xm = ym then av else 0) + c * cv := by
    rw [← hav, ← hcv]
    subst hxq hyq hxm hym
    rfl
  have hCe : PC + 1 + K₀ * d' * (L₀ * d') < f := hC.1
  have hAe : PA + 1 + K₀ * L₀ < f := hA.1
  have hidxA : xq * L₀ + yq < K₀ * L₀ := idx_lt hxK hyL
  obtain ⟨Pcv, hPcv⟩ : ∃ v, x.mem (PC + 2 + e) = v := ⟨_, rfl⟩
  obtain ⟨Pav, hPav⟩ : ∃ v, x.mem (PA + 2 + (xq * L₀ + yq)) = v := ⟨_, rfl⟩
  have hRC : RatAt w x.mem Pcv cv f := by
    have := hC.2.2.2 ⟨r, hrK⟩ ⟨k, hkL⟩
    rw [hcv] at this
    rw [← hPcv, hrk]
    exact this
  have hRA : RatAt w x.mem Pav av f := by
    have := hA.2.2.2 ⟨xq, hxK⟩ ⟨yq, hyL⟩
    rw [hav] at this
    rw [← hPav]
    exact this
  clear hcv hav hAb hAd hCb hCd
  -- sizes
  obtain ⟨hPb, hPd⟩ := sizes_rat_mul hw c cv
  have htm := RatVec.ratMul_time_mono (show ratBits c + ratBits cv ≤ 2 * bb by omega)
    (show ratDigits w c + ratDigits w cv ≤ 2 * ℓ by omega)
  have ham := RatVec.ratMul_alloc_mono (show ratBits c + ratBits cv ≤ 2 * bb by omega)
    (show ratDigits w c + ratDigits w cv ≤ 2 * ℓ by omega)
  have hta := RatVec.ratAdd_time_mono (show ratBits av + ratBits (c * cv) ≤ 3 * bb by omega)
    (show ratDigits w av + ratDigits w (c * cv) ≤ 3 * ℓ by omega)
  have haa := RatVec.ratAdd_alloc_mono (show ratBits av + ratBits (c * cv) ≤ 3 * bb by omega)
    (show ratDigits w av + ratDigits w (c * cv) ≤ 3 * ℓ by omega)
  rw [hMA] at ham
  rw [hAA] at haa
  have heA : (e + 1) * Al ≤ KL * Al := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * Al = e * Al + Al := Nat.succ_mul _ _
  -- the first part: the product `c C[r, k]`
  have hf₁ : Fits w r := hfit'.of_le (by omega)
  have hf₂ : Fits w k := hfit'.of_le (by omega)
  have hf₃ : Fits w (PC + 2) := hfit'.of_le (by omega)
  have hf₄ : Fits w (PC + 2 + e) := hfit'.of_le (by omega)
  have m_C : y.mem (PC + 2 + e) = Pcv := by rw [hmem _ (by omega), hPcv]
  have hrr : e / (L₀ * d') = r := hr
  have hkk : e % (L₀ * d') = k := hk
  unfold entryBody
  wram_exec [he, g_nL, hrr, hkk, g_pC, g_two, m_C, g_pc, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = Pc := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = Pcv := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have x₁rr : x₁.regs rr = r := by subst hx₁; wram_simp
  have x₁cc : x₁.regs cc = k := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 101, 77 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ rPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hcF : RatAt w y.mem Pc c F := (hcR.mono_mem hmem).mono (by omega)
  have hcvF : RatAt w y.mem Pcv cv F := (hRC.mono_mem hmem).mono (by omega)
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 101) (by norm_num)))
    (q₁ := c) (q₂ := cv) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hcF)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hcvF)
    (hfit'.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (c * cv) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits c + ratBits cv) (ratDigits w c + ratDigits w cv) :=
    hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  clear hR₁ hhi₁
  have k₁ : ∀ q : Fin 101, 77 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁rr : y₁.regs rr = r := by rw [k₁ rr (by decide), x₁rr]
  have y₁cc : y₁.regs cc = k := by rw [k₁ cc (by decide), x₁cc]
  have y₁dp : y₁.regs dp = d' := by
    rw [k₁ dp (by decide), g₁ dp (by decide) (by decide) (by decide) (by decide), g_dp]
  have y₁pA : y₁.regs pA = PA := by
    rw [k₁ pA (by decide), g₁ pA (by decide) (by decide) (by decide) (by decide), g_pA]
  have y₁two : y₁.regs two = 2 := by
    rw [k₁ two (by decide), g₁ two (by decide) (by decide) (by decide) (by decide), g_two]
  have y₁l0 : y₁.regs l0 = L₀ := by
    rw [k₁ l0 (by decide), g₁ l0 (by decide) (by decide) (by decide) (by decide), g_l0]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide), g₁ half (by decide) (by decide) (by decide) (by decide), g_half]
  -- the second part: the sum `A₀[r / d', k / d'] + c C[r, k]`
  have m_A : y₁.mem (PA + 2 + (xq * L₀ + yq)) = Pav := by
    rw [hmem₁ _ (by omega), em₁, hmem _ (by omega), hPav]
  have hf₅ : Fits w xq := hfit'.of_le (by omega)
  have hf₆ : Fits w yq := hfit'.of_le (by omega)
  have hf₇ : Fits w (PA + 2) := hfit'.of_le (by omega)
  have hf₈ : Fits w (xq * L₀) := hfit'.of_le (by omega)
  have hf₉ : Fits w (xq * L₀ + yq) := hfit'.of_le (by omega)
  have hf₁₀ : Fits w (PA + 2 + (xq * L₀ + yq)) := hfit'.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁rr, y₁cc, y₁dp, hxq, hyq, y₁pA, y₁two, y₁l0, m_A, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₆ : x₂.regs rPa = Pav := by subst hx₂; wram_simp
  have e₇ : x₂.regs rPb = F := by subst hx₂; wram_simp
  have e₈ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have e₉ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have e₁₀ : x₂.regs rFrontier = F₁ := by subst hx₂; wram_simp
  have x₂prod : x₂.regs prod = F := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 101, 77 ≤ q.val → q ≠ prod → q ≠ frontier → q ≠ sx → q ≠ sy → q ≠ t → q ≠ s →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : q ≠ rPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hAF₁ : RatAt w y₁.mem Pav av F₁ :=
    (hRA.mono_mem fun a ha => by rw [hmem₁ a (by omega), em₁, hmem a ha]).mono (by omega)
  wram_call (RatAdd.exec hw (x₂.comap (natBank (k := 77) (n := 101) (by norm_num)))
    (q₁ := av) (q₂ := c * cv) (f := F₁) e₈ e₉ e₁₀
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [e₆, em₂]; exact hAF₁)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [e₇, em₂]; exact hR₁')
    (hfit'.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (av + c * cv) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatAdd.alloc (ratBits av + ratBits (c * cv)) (ratDigits w av + ratDigits w (c * cv)) :=
    hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
  clear hR₂ hhi₂
  have k₂ : ∀ q : Fin 101, 77 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have y₂rr : y₂.regs rr = r := by
    rw [k₂ rr (by decide), g₂ rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), y₁rr]
  have y₂cc : y₂.regs cc = k := by
    rw [k₂ cc (by decide), g₂ cc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), y₁cc]
  have y₂dp : y₂.regs dp = d' := by
    rw [k₂ dp (by decide), g₂ dp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), y₁dp]
  have y₂prod : y₂.regs prod = F := by rw [k₂ prod (by decide), x₂prod]
  have hfr₁ : Fits w xm := hfit'.of_le (by omega)
  have hfr₂ : Fits w ym := hfit'.of_le (by omega)
  have y₂regs : ∀ q : Fin 101, 77 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ t → q ≠ s → q ≠ prod → q ≠ frontier →
      q ≠ sx → q ≠ sy → y₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    rw [k₂ q hq, g₂ q hq h₅ h₆ h₇ h₈ h₃ h₄, k₁ q hq, g₁ q hq h₁ h₂ h₃]
  have y₂mem : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hmem₁ a ha, em₁]
  have hFAl : F₂ ≤ F + Al := by omega
  have y₂m₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  clear hout₁ hout₂ k₁ k₂ g₁ g₂ hmem₁ hmem₂ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ hcF hcvF hAF₁ hRC hRA hcR hA hC
  wram_exec [hF₂, y₂rr, y₂cc, y₂dp, hxm, hym, hres₂', y₂prod]
  · -- `r ≡ k (mod d')`: the sum
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have y₃t : y₃.regs t = F₁ := by subst hy₃; wram_simp
    have y₃fr : y₃.regs frontier = F₂ := by subst hy₃; wram_simp
    have y₃regs : ∀ q : Fin 101, 77 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ t → q ≠ s → q ≠ prod → q ≠ frontier →
        q ≠ sx → q ≠ sy → y₃.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
      have e : y₃.regs q = y₂.regs q := by subst hy₃; wram_simp
      rw [e, y₂regs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    have hv : flatVal A₀ C c ⟨r, hrK⟩ ⟨k, hkL⟩ = av + c * cv := by rw [hval, ite_eq_left hc]
    wram_call (storeP_exec x y y₃ hy₀ he (by rw [hKL]; exact hlt) hfit y₃regs
      (fun a ha => by rw [em₃, y₂mem a (hFr ▸ ha)]) y₃t (by rw [hFr]; omega)
      (by rw [em₃]; exact hp₂) (by rw [em₃]; exact hq₂) ⟨r, hrK⟩ ⟨k, hkL⟩ hrk.symm
      (by rw [hv, em₃, y₃fr]; exact hR₂') (by rw [y₃fr, hFr, hAl]; exact hFAl)) with z ⟨hz₁, hz₂⟩
    exact ⟨by unfold entryTime; omega, hz₁, hz₂⟩
  · -- otherwise: the product
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have y₃t : y₃.regs t = F := by subst hy₃; wram_simp
    have y₃fr : y₃.regs frontier = F₂ := by subst hy₃; wram_simp
    have y₃regs : ∀ q : Fin 101, 77 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ t → q ≠ s → q ≠ prod → q ≠ frontier →
        q ≠ sx → q ≠ sy → y₃.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
      have e : y₃.regs q = y₂.regs q := by subst hy₃; wram_simp
      rw [e, y₂regs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    have hv : flatVal A₀ C c ⟨r, hrK⟩ ⟨k, hkL⟩ = c * cv := by rw [hval, ite_eq_right hc, zero_add]
    have y₃m₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [em₃, y₂m₁ a ha]
    wram_call (storeP_exec x y y₃ hy₀ he (by rw [hKL]; exact hlt) hfit y₃regs
      (fun a ha => by rw [em₃, y₂mem a (hFr ▸ ha)]) y₃t hFr.le
      (by rw [y₃m₁ F (by omega)]; exact hp₁) (by rw [y₃m₁ (F + 1) (by omega)]; exact hq₁) ⟨r, hrK⟩ ⟨k, hkL⟩
      hrk.symm (by rw [hv, y₃fr]; exact (hR₁'.mono_mem y₃m₁).mono (by omega))
      (by rw [y₃fr, hFr, hAl]; exact hFAl)) with z ⟨hz₁, hz₂⟩
    exact ⟨by unfold entryTime; omega, hz₁, hz₂⟩

/-- **The pencil on flattened matrices on the word RAM.** For rational matrices `A₀ : K₀ × L₀` at `pA` and
`C : K₀ d' × L₀ d'` at `pC` (`MatAt`) and a rational `c` at `pc`, all below the frontier `f`, with entries (and `c`)
of at most `β` bits and `ℓ` digits, `d'` in `dp`, the radix in `beta` and `w / 2` in `half`, the program writes the
flattened pencil `flatVal A₀ C c` (`MatAt`) at `f` and leaves `f` in `res`, within `time K₀ L₀ d' β ℓ` instructions and
`alloc K₀ L₀ d' β ℓ` cells. Memory below `f`, `pA`, `pC`, `pc`, `dp`, the radix and `half` are unchanged. -/
theorem execFlat {w : ℕ} (hw : 2 ≤ w) (x : Data 101) {K₀ L₀ d' : ℕ} {A₀ : Matrix (Fin K₀) (Fin L₀) ℚ}
    {C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ} {c : ℚ} {f bb ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdp : x.regs dp = d') (hA : MatAt w x.mem (x.regs pA) A₀ f) (hC : MatAt w x.mem (x.regs pC) C f)
    (hcR : RatAt w x.mem (x.regs pc) c f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ bb) (hAd : ∀ i j, ratDigits w (A₀ i j) ≤ ℓ)
    (hCb : ∀ i j, ratBits (C i j) ≤ bb) (hCd : ∀ i j, ratDigits w (C i j) ≤ ℓ)
    (hcb : ratBits c ≤ bb) (hcd : ratDigits w c ≤ ℓ) (hfit : Fits w (f + alloc K₀ L₀ d' bb ℓ)) :
    ∃ y, ExecWithin w program x y (time K₀ L₀ d' bb ℓ) ∧
      MatAt w y.mem (y.regs res) (flatVal A₀ C c) (y.regs frontier) ∧ y.regs res = f ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc K₀ L₀ d' bb ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pA = x.regs pA ∧ y.regs pC = x.regs pC ∧ y.regs pc = x.regs pc ∧ y.regs dp = d' ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PA, hPA⟩ : ∃ q, x.regs pA = q := ⟨_, rfl⟩
  have hA' := hA
  rw [hPA] at hA'
  obtain ⟨hPAf, hmK, hmL, -⟩ := hA'
  obtain ⟨KL, hKL⟩ : ∃ v, ents K₀ L₀ d' = v := ⟨_, rfl⟩
  have hKLdef : K₀ * d' * (L₀ * d') = KL := hKL
  have hal : alloc K₀ L₀ d' bb ℓ = KL * (entryAlloc bb ℓ + 1) + K₀ * d' + L₀ * d' + 2 := by rw [alloc, hKL]
  rw [hal] at hfit
  have hKA' : KL * (entryAlloc bb ℓ + 1) = KL * entryAlloc bb ℓ + KL := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (PA + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (K₀ * d') := hfit.of_le (by omega)
  have hf₅ : Fits w (L₀ * d') := hfit.of_le (by omega)
  have hf₆ : Fits w KL := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + KL) := hfit.of_le (by omega)
  have hmL' : x.mem (PA + 1) = L₀ := hmL
  unfold program
  wram_exec [hf, hPA, hmK, hmL', hdp, hKLdef]
  refine WP.name fun x₁ hx₁ => ?_
  have i₀ : x₁.regs idx = 0 := by subst hx₁; wram_simp
  have hI : Inv w x A₀ C c f (entryAlloc bb ℓ) (x₁.regs idx) x₁ := by
    rw [i₀]
    unfold Inv
    refine ⟨by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp [hdp], by subst hx₁; wram_simp [hbeta], by subst hx₁; wram_simp [hhalf],
      by subst hx₁; wram_simp [hf], by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp [hPA, hmL'], by subst hx₁; wram_simp [hPA, hmL', hdp],
      by rw [hKL]; subst hx₁; wram_simp [hPA, hmK, hmL', hdp, hKLdef], by subst hx₁; wram_simp [hf], ?_, ?_,
      by subst hx₁; wram_simp [hf, hPA, hmK, hdp], by subst hx₁; wram_simp [hf, hPA, hmL', hdp],
      fun r k hrk => by omega, fun a ha => by subst hx₁; wram_simp⟩
    · rw [hKL]; subst hx₁; wram_simp [hf, hPA, hmK, hmL', hdp, hKLdef]; exact le_rfl
    · rw [hKL]; subst hx₁; wram_simp [hf, hPA, hmK, hmL', hdp, hKLdef]; omega
  obtain ⟨y, hrun, ⟨hy₁, hy₂, hy₃, hy₄, hy₅, hy₆, hy₇, -, -, -, -, -, -, hy₁₄, hy₁₅, hy₁₆, hy₁₇, hy₁₈,
      hy₁₉⟩, -⟩ :=
    ExecWithin.loop_count (index := idx) (limit := cnt) (N := KL) (T := entryTime bb ℓ) (body := entryBody)
    (Inv w x A₀ C c f (entryAlloc bb ℓ)) (fun y' hy' => by rw [hy'.2.2.2.2.2.2.2.2.2.2.2.1, hKL])
    (fun y' hy' hlt' => entryBody_exec hw x hA hC hcR hAb hAd hCb hCd hcb hcd
      (hfit.of_le (by rw [hKL]; omega)) y' hy' (by rw [hKL]; exact hlt'))
    (by omega) hI
  rw [i₀, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  rw [hKL] at hy₁₄ hy₁₅ hy₁₈
  refine ⟨by unfold time; rw [hKL]; omega, ?_, hy₇, by omega, by rw [hal]; omega, hy₁₉, hy₁, hy₂, hy₃, hy₄,
    hy₅, hy₆⟩
  rw [hy₇]
  refine ⟨by rw [hKLdef]; omega, hy₁₆, hy₁₇, fun r k => ?_⟩
  have hrc : (r : ℕ) * (L₀ * d') + k < KL := hKLdef ▸ idx_lt r.2 k.2
  exact (hy₁₈ r k hrc).2.2.2

/-- `PencilW.execFlat` on renamed registers. -/
theorem execFlat_rename {r w : ℕ} (g : Fin 101 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {K₀ L₀ d' : ℕ} {A₀ : Matrix (Fin K₀) (Fin L₀) ℚ} {C : Matrix (Fin (K₀ * d')) (Fin (L₀ * d')) ℚ} {c : ℚ}
    {f bb ℓ : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdp : x.regs (g dp) = d') (hA : MatAt w x.mem (x.regs (g pA)) A₀ f)
    (hC : MatAt w x.mem (x.regs (g pC)) C f) (hcR : RatAt w x.mem (x.regs (g pc)) c f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ bb) (hAd : ∀ i j, ratDigits w (A₀ i j) ≤ ℓ)
    (hCb : ∀ i j, ratBits (C i j) ≤ bb) (hCd : ∀ i j, ratDigits w (C i j) ≤ ℓ)
    (hcb : ratBits c ≤ bb) (hcd : ratDigits w c ≤ ℓ) (hfit : Fits w (f + alloc K₀ L₀ d' bb ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time K₀ L₀ d' bb ℓ) ∧
      MatAt w y.mem (y.regs (g res)) (flatVal A₀ C c) (y.regs (g frontier)) ∧ y.regs (g res) = f ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc K₀ L₀ d' bb ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pA) = x.regs (g pA) ∧ y.regs (g pC) = x.regs (g pC) ∧ y.regs (g pc) = x.regs (g pc) ∧
      y.regs (g dp) = d' ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (execFlat hw (x.comap g) hbeta hhalf hf hdp hA hC hcR hAb hAd hCb hCd hcb hcd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-- **The pencil of the rank increment on the word RAM.** For a matrix `A₀ : Matrix α β ℚ` at `pA` and a matrix
`C : Matrix (α × Fin d') (β × Fin d') ℚ` at `pC` (`FMatAt`; in the rank increment `C = pathPencil (blowup B d) cs d'`)
and a rational `c` at `pc`, all below the frontier `f`, with entries (and `c`) of at most `β` bits and `ℓ` digits,
`d'` in `dp`, the radix in `beta` and `w / 2` in `half`, the program writes `A₀ ⊗ₖ I_{d'} + c • C` (`FMatAt`) at `f`
and leaves `f` in `res`, within `time (card α) (card β) d' β ℓ` instructions and `alloc (card α) (card β) d' β ℓ`
cells. Memory below `f`, `pA`, `pC`, `pc`, `dp`, the radix and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 101) {α β : Type*} [FinEnum α] [FinEnum β] {d' : ℕ}
    {A₀ : Matrix α β ℚ} {C : Matrix (α × Fin d') (β × Fin d') ℚ} {c : ℚ} {f bb ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdp : x.regs dp = d') (hA : FMatAt w x.mem (x.regs pA) A₀ f) (hC : FMatAt w x.mem (x.regs pC) C f)
    (hcR : RatAt w x.mem (x.regs pc) c f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ bb) (hAd : ∀ i j, ratDigits w (A₀ i j) ≤ ℓ)
    (hCb : ∀ i j, ratBits (C i j) ≤ bb) (hCd : ∀ i j, ratDigits w (C i j) ≤ ℓ)
    (hcb : ratBits c ≤ bb) (hcd : ratDigits w c ≤ ℓ)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) d' bb ℓ)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) d' bb ℓ) ∧
      FMatAt w y.mem (y.regs res) (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) (y.regs frontier) ∧
      y.regs res = f ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) d' bb ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pA = x.regs pA ∧ y.regs pC = x.regs pC ∧ y.regs pc = x.regs pc ∧ y.regs dp = d' ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ :=
    execFlat hw x (A₀ := A₀.submatrix FinEnum.equiv.symm FinEnum.equiv.symm) (C := flatC C) (c := c)
      hbeta hhalf hf hdp hA ((fMatAt_iff_flatC C).1 hC) hcR (fun i j => hAb _ _) (fun i j => hAd _ _)
      (fun i j => hCb _ _) (fun i j => hCd _ _) hcb hcd hfit
  exact ⟨y, hy, (fMatAt_iff A₀ C c).2 h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

/-- `PencilW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 101 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type*} [FinEnum α] [FinEnum β] {d' : ℕ} {A₀ : Matrix α β ℚ} {C : Matrix (α × Fin d') (β × Fin d') ℚ}
    {c : ℚ} {f bb ℓ : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdp : x.regs (g dp) = d') (hA : FMatAt w x.mem (x.regs (g pA)) A₀ f)
    (hC : FMatAt w x.mem (x.regs (g pC)) C f) (hcR : RatAt w x.mem (x.regs (g pc)) c f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ bb) (hAd : ∀ i j, ratDigits w (A₀ i j) ≤ ℓ)
    (hCb : ∀ i j, ratBits (C i j) ≤ bb) (hCd : ∀ i j, ratDigits w (C i j) ≤ ℓ)
    (hcb : ratBits c ≤ bb) (hcd : ratDigits w c ≤ ℓ)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) d' bb ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) d' bb ℓ) ∧
      FMatAt w y.mem (y.regs (g res)) (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) (y.regs (g frontier)) ∧
      y.regs (g res) = f ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) d' bb ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pA) = x.regs (g pA) ∧ y.regs (g pC) = x.regs (g pC) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g dp) = d' ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdp hA hC hcR hAb hAd hCb hCd hcb hcd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-! #### Costs -/

/-- `ents` is monotone. -/
theorem ents_mono {K K' L L' e e' : ℕ} (hK : K ≤ K') (hL : L ≤ L') (he : e ≤ e') : ents K L e ≤ ents K' L' e' := by
  unfold ents
  exact Nat.mul_le_mul (Nat.mul_le_mul hK he) (Nat.mul_le_mul hL he)

/-- `entryTime` is monotone. -/
theorem entryTime_mono {β β' ℓ ℓ' : ℕ} (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') : entryTime β ℓ ≤ entryTime β' ℓ' := by
  unfold entryTime
  have h₁ := RatVec.ratMul_time_mono (Nat.mul_le_mul_left 2 hβ) (Nat.mul_le_mul_left 2 hℓ)
  have h₂ := RatVec.ratAdd_time_mono (Nat.mul_le_mul_left 3 hβ) (Nat.mul_le_mul_left 3 hℓ)
  omega

/-- `entryAlloc` is monotone. -/
theorem entryAlloc_mono {β β' ℓ ℓ' : ℕ} (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') : entryAlloc β ℓ ≤ entryAlloc β' ℓ' := by
  unfold entryAlloc
  have h₁ := RatVec.ratMul_alloc_mono (Nat.mul_le_mul_left 2 hβ) (Nat.mul_le_mul_left 2 hℓ)
  have h₂ := RatVec.ratAdd_alloc_mono (Nat.mul_le_mul_left 3 hβ) (Nat.mul_le_mul_left 3 hℓ)
  omega

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono {K K' L L' e e' β β' ℓ ℓ' : ℕ} (hK : K ≤ K') (hL : L ≤ L') (he : e ≤ e') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') : time K L e β ℓ ≤ time K' L' e' β' ℓ' := by
  unfold time
  have := Nat.mul_le_mul (ents_mono hK hL he) (Nat.add_le_add_right (entryTime_mono hβ hℓ) 2)
  omega

/-- **`alloc` is monotone** in all its arguments. -/
theorem alloc_mono {K K' L L' e e' β β' ℓ ℓ' : ℕ} (hK : K ≤ K') (hL : L ≤ L') (he : e ≤ e') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') : alloc K L e β ℓ ≤ alloc K' L' e' β' ℓ' := by
  unfold alloc
  have h₁ := Nat.mul_le_mul (ents_mono hK hL he) (Nat.add_le_add_right (entryAlloc_mono hβ hℓ) 1)
  have h₂ : K * e ≤ K' * e' := Nat.mul_le_mul hK he
  have h₃ : L * e ≤ L' * e' := Nat.mul_le_mul hL he
  omega

/-- The instruction bound of one entry: `entryTime β ℓ + 2 ≤ 8000 (β + 1)(ℓ + 1)²`. -/
theorem entryTime_add_le (β ℓ : ℕ) : entryTime β ℓ + 2 ≤ 8000 * ((β + 1) * (ℓ + 1) ^ 2) := by
  unfold entryTime RatMul.time RatAdd.time
  nlinarith [Nat.zero_le (β * ℓ * ℓ), Nat.zero_le (β * ℓ), Nat.zero_le (ℓ * ℓ), Nat.zero_le β, Nat.zero_le ℓ]

/-- The cells of one entry: `entryAlloc β ℓ + 1 ≤ 320 (β + 1)(ℓ + 1)`. -/
theorem entryAlloc_add_le (β ℓ : ℕ) : entryAlloc β ℓ + 1 ≤ 320 * ((β + 1) * (ℓ + 1)) := by
  unfold entryAlloc RatMul.alloc RatAdd.alloc
  nlinarith [Nat.zero_le (β * ℓ), Nat.zero_le β, Nat.zero_le ℓ]

/-- `ents K L e ≤ (K + 1)(L + 1)(e + 1)²`. -/
theorem ents_le (K L e : ℕ) : ents K L e ≤ (K + 1) * (L + 1) * (e + 1) ^ 2 := by
  unfold ents
  have h : K * e * (L * e) = K * L * (e * e) := by ring
  have h' : (K + 1) * (L + 1) * (e + 1) ^ 2 = (K + 1) * (L + 1) * ((e + 1) * (e + 1)) := by ring
  rw [h, h']
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))

/-- **Closed form of `time`**: `time K L d' β ℓ ≤ 8020 (K + 1)(L + 1)(d' + 1)² (β + 1)(ℓ + 1)²`, linear in the bit bound
and quadratic in the digit bound. -/
theorem time_le (K L e β ℓ : ℕ) :
    time K L e β ℓ ≤ 8020 * ((K + 1) * (L + 1) * (e + 1) ^ 2) * ((β + 1) * (ℓ + 1) ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R, (β + 1) * (ℓ + 1) ^ 2 = R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, (K + 1) * (L + 1) * (e + 1) ^ 2 = E := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hE1 : 1 ≤ E := hE ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₁ : ents K L e * (entryTime β ℓ + 2) ≤ E * (8000 * R) :=
    Nat.mul_le_mul (hE ▸ ents_le K L e) (hR ▸ entryTime_add_le β ℓ)
  have hER : 1 ≤ E * R := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h₃ : E * (8000 * R) = 8000 * (E * R) := by ring
  have h₄ : 8020 * E * R = 8020 * (E * R) := by ring
  unfold time
  rw [hE, hR]
  omega

/-- **Closed form of `alloc`**: `alloc K L d' β ℓ ≤ 324 (K + 1)(L + 1)(d' + 1)² (β + 1)(ℓ + 1)`. -/
theorem alloc_le (K L e β ℓ : ℕ) :
    alloc K L e β ℓ ≤ 324 * ((K + 1) * (L + 1) * (e + 1) ^ 2) * ((β + 1) * (ℓ + 1)) := by
  obtain ⟨R, hR⟩ : ∃ R, (β + 1) * (ℓ + 1) = R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, (K + 1) * (L + 1) * (e + 1) ^ 2 = E := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hE1 : 1 ≤ E := hE ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₁ : ents K L e * (entryAlloc β ℓ + 1) ≤ E * (320 * R) :=
    Nat.mul_le_mul (hE ▸ ents_le K L e) (hR ▸ entryAlloc_add_le β ℓ)
  have hKe : K * e ≤ E := by
    rw [← hE]
    have h' : (K + 1) * (L + 1) * (e + 1) ^ 2 = (K + 1) * (e + 1) * ((L + 1) * (e + 1)) := by ring
    rw [h']
    calc K * e ≤ (K + 1) * (e + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (K + 1) * (e + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hLe : L * e ≤ E := by
    rw [← hE]
    have h' : (K + 1) * (L + 1) * (e + 1) ^ 2 = (L + 1) * (e + 1) * ((K + 1) * (e + 1)) := by ring
    rw [h']
    calc L * e ≤ (L + 1) * (e + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (L + 1) * (e + 1) * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hER : E ≤ E * R := Nat.le_mul_of_pos_right E (by omega)
  have h₃ : E * (320 * R) = 320 * (E * R) := by ring
  have h₄ : 324 * E * R = 324 * (E * R) := by ring
  unfold alloc
  rw [hE, hR]
  omega

end PencilW

end ShortestVectorLIP.WordRAM.IqsW
