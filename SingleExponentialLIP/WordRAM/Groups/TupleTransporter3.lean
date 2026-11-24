import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2
import SingleExponentialLIP.WordRAM.Lattice.SpanBasis

/-!
# Lemma 11 on the word RAM, part 3: the lifting step, its iteration, and the transporters

Continuation of `WordRAM/Groups/TupleTransporter.lean` (lift indices, the combined generators, the
orbit search `SearchW`) and `WordRAM/Groups/TupleTransporter2.lean` (matrices with inverses,
`NewRepW`, `StabGensW`). This file finishes **Lemma 11** of the paper (the transporter
`{u ∈ a⟨H⟩ : u xⱼ = yⱼ}` of two tuples of vectors, by 2-adic lifting) on the word RAM: its routines
refine exactly (same outputs) the Level-F functions `TwoAdic.step`, `TwoAdic.iter`,
`vecTransporter` and `tupleTransporter` of `Algorithm/TupleTransporter.lean`.

## Representation

* An output of type `Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ))` is a flag register `ok` (`0` for
  `none`) and, for `some (a', H')`, the address of `a'` with its inverse
  (`TupleTransporterW.GLPairAt`) in `ra` and the address of `H'`
  (`TupleTransporterW.GLPairListAt`) in `rh`. The records may be shared with the input or lie in
  `[f, frontier)`.
* The rational matrix `Q` is given by its rows (`VecListAt`), integer vectors by `IntVecAt`, and a
  tuple `xs` of rational vectors by `VecListAt w m p xs.get f`.

## Level F

* `TwoAdicStepW.step_mem`, `VecTransporterW.iter_mem`, `VecTransporterW.vecTransporter_mem`: the
  outputs stay in any subgroup `G` containing `a` and `H` (the digit bounds of the routines are
  hypotheses on `G`; for `G = aut Q` they follow from Eq. (20)).
* `TwoAdicIterW.iter_succ_right`: `iter` as a left-to-right loop.
* `TupleTransW.tupleTransporter_append`, `tupleTransporter_take_succ`,
  `tupleTransporter_eq_none_of_length_ne`: `tupleTransporter` as a loop over the equations.
* `IntBoundW.steps_intBound_le`, `IntBoundW.natAbs_entry_le_of_isQIsometry`,
  `ClearDenW.natAbs_clearDen_le`: the sizes, explicit in the dimension `d` and the input height
  `b` (numerators and denominators of `Q`, entries of the vectors at most `2^b`).

## Programs

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md` and have `exec` and
`exec_rename`; `time` and `alloc` are explicit.

* `IntBoundW` (100 registers): the number of lifting steps `steps (intBound Q x y)` in a register:
  `qDen` (`HNFDen`), `qInt` (`HNFAug`), running maxima for `qMax`, `vecMax x`, `vecMax y` (`NatCmp`),
  `max (qMax Q) 1`, the factorial and the power (`NatOfWord`, `NatMul`), the products, the maximum
  with `vecMax y`, and the bit length (`NatBitLen`), as bignums; the digit counts are bounded by
  `digBound d b = ibBits d b + 1` (`intBound ≤ 2^(ibBits d b)`).
* `ClearDenW` (88 registers): the cleared integer vectors `clearDen (eqDen x y) x` and
  `clearDen (eqDen x y) y` (`HNFDen`, `HNFAug` on the two-row list `![x, y]`, then the two rows as
  `IntVecAt`); `time d b = HNFDen.time 2 d b + HNFAug.time 2 d b + 14 d + 70`.
* `TwoAdicStepW` (`32 + (C.r + 178)` registers; own registers `0, …, 31`, one bank for the
  routines it calls): one lifting step `TwoAdic.step O i x y a H`: `3^d` and `2^d`, the list of the
  matrices of `H` (`TupleTransporterW.GLListAt`) for `SearchW`, the orbit search `SearchW`, and, if
  the target lift is found, `NewRepW` and `StabGensW` (`StabGensW.exec_stabGens`, calling the
  membership code `C : MembershipCode O`);
  `time C d L s = (5d + 9) + (8s + 9) + (SearchW.time d L s + 12) +
  (NewRepW.time d L (2(3^d + 2^d)) + StabGensW.time C (3^d + 2^d) d L s + 21)`.
* `TwoAdicIterW` (`32 + (32 + (C.r + 178))`): `TwoAdic.iter O x y n 0 a H`, a loop over the levels;
  `time C d L n s = n (TwoAdicStepW.time C d L s + 16) + 7`, `alloc = n · TwoAdicStepW.alloc`.
* `VecTransporterW` (`32 + (32 + (32 + (C.r + 178)))`): `vecTransporter O Q a H x y` (`IntBoundW`,
  then `TwoAdicIterW` with `steps (intBound Q x y) ≤ ibBits d b + 2` steps);
  `time C d b L s = IntBoundW.time d b + TwoAdicIterW.time C d L (ibBits d b + 2) s + 20`.
* `TupleTransW` (`32 + (32 + (32 + (32 + (C.r + 178))))`): `tupleTransporter O Q a H xs ys`: the
  lengths are compared, then each equation is cleared (`ClearDenW`, height `(2d + 1) b`) and
  intersected (`VecTransporterW`); `time C d b L s k = k (eqTime C d b L s + 2) + 11`.

Here `d` is the dimension, `L` a digit bound on the entries of the group elements and of the
integer vectors, `s` a bound on the numbers of generators, `b` the input height and `k` the tuple
length. For `Q`-isometries (`exec_isometry`) the digit bound is explicit
(`VecTransporterW.isoL d b`, `TupleTransW.tupL d b`, from `IntBoundW.isoBits`) and `s = |H| + 2d²`
(every pruned list has at most `log₂ 3^(d²) ≤ 2d²` generators). Every bound is a polynomial in
`d`, `2^d`, `3^d`, `k`, `|H|`, `b` and the membership contract's bound `citedPolyBound C.c`.

## The hazard of cited outputs

The membership code is called only inside `StabGensW`, which handles its own arrays. No cell is
reserved and left unwritten across a routine that calls it: the list of matrices of `H` and every
output record are written before the next call, the state of the loops lives in registers, and no
routine writes below its frontier, so outputs of the cited code that share cells below the frontier
are never overwritten.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The integral step bound of `vecTransporter` in memory -/

namespace IntBoundW

open Algorithm Algorithm.TwoAdic

/-- Bank register: `HNFDen.pv`. -/
abbrev dPv : Fin 100 := 32
/-- Bank register: `HNFDen.beta`. -/
abbrev dBeta : Fin 100 := 33
/-- Bank register: `HNFDen.half`. -/
abbrev dHalf : Fin 100 := 34
/-- Bank register: `HNFDen.frontier`. -/
abbrev dFr : Fin 100 := 35
/-- Bank register: `HNFDen.res`. -/
abbrev dRes : Fin 100 := 36
/-- Bank register: `HNFAug.pv`. -/
abbrev aPv : Fin 100 := 36
/-- Bank register: `HNFAug.pd`. -/
abbrev aPd : Fin 100 := 37
/-- Bank register: `HNFAug.beta`. -/
abbrev aBeta : Fin 100 := 38
/-- Bank register: `HNFAug.half`. -/
abbrev aHalf : Fin 100 := 39
/-- Bank register: `HNFAug.frontier`. -/
abbrev aFr : Fin 100 := 40
/-- Bank register: `HNFAug.res`. -/
abbrev aRes : Fin 100 := 41
/-- Bank register: `NatCmp.pa`. -/
abbrev cPa : Fin 100 := 0
/-- Bank register: `NatCmp.pb`. -/
abbrev cPb : Fin 100 := 1
/-- Bank register: `NatCmp.ord`. -/
abbrev cOrd : Fin 100 := 4
/-- Bank register: `NatMul.pa`. -/
abbrev mPa : Fin 100 := 0
/-- Bank register: `NatMul.pb`. -/
abbrev mPb : Fin 100 := 1
/-- Bank register: `NatMul.beta`. -/
abbrev mBeta : Fin 100 := 2
/-- Bank register: `NatMul.frontier`. -/
abbrev mFr : Fin 100 := 3
/-- Bank register: `NatMul.res`. -/
abbrev mRes : Fin 100 := 4
/-- Bank register: `NatOfWord.vv`. -/
abbrev oVv : Fin 100 := 0
/-- Bank register: `NatOfWord.beta`. -/
abbrev oBeta : Fin 100 := 1
/-- Bank register: `NatOfWord.frontier`. -/
abbrev oFr : Fin 100 := 2
/-- Bank register: `NatOfWord.res`. -/
abbrev oRes : Fin 100 := 3
/-- Bank register: `NatBitLen.pa`. -/
abbrev bPa : Fin 100 := 0
/-- Bank register: `NatBitLen.half`. -/
abbrev bHalf : Fin 100 := 1
/-- Bank register: `NatBitLen.out`. -/
abbrev bOut : Fin 100 := 2
/-- The address of `Q` (`VecListAt` of its rows; preserved). -/
abbrev pq : Fin 100 := 64
/-- The address of `x` (`IntVecAt`; preserved). -/
abbrev px : Fin 100 := 65
/-- The address of `y` (`IntVecAt`; preserved). -/
abbrev py : Fin 100 := 66
/-- The radix (preserved). -/
abbrev beta : Fin 100 := 67
/-- `w / 2` (preserved). -/
abbrev half : Fin 100 := 68
/-- The frontier. -/
abbrev frontier : Fin 100 := 69
/-- Output: the number of lifting steps `steps (intBound Q x y)`. -/
abbrev nst : Fin 100 := 70
/-- The dimension `d`. -/
abbrev dd : Fin 100 := 71
/-- The address of the block of `qDen Q`. -/
abbrev pD : Fin 100 := 72
/-- The address of the table of `[qInt Q | I]`. -/
abbrev pt : Fin 100 := 73
/-- The running maximum (address of a block). -/
abbrev cur : Fin 100 := 74
/-- The address of the block of `qMax Q`. -/
abbrev qm : Fin 100 := 75
/-- The address of the block of `vecMax x`. -/
abbrev xm : Fin 100 := 76
/-- The address of the block of `vecMax y`. -/
abbrev ym : Fin 100 := 77
/-- The address of the block of `max (qMax Q) 1`. -/
abbrev m1 : Fin 100 := 78
/-- The address of the block of the factorial. -/
abbrev fac : Fin 100 := 79
/-- The address of the block of the power. -/
abbrev pw : Fin 100 := 80
/-- The address of the block `0`. -/
abbrev zb : Fin 100 := 81
/-- The address of the block `1`. -/
abbrev ob : Fin 100 := 82
/-- Loop index. -/
abbrev k : Fin 100 := 83
/-- Loop limit. -/
abbrev lim : Fin 100 := 84
/-- The address of the first entry pointer of a scanned array. -/
abbrev base : Fin 100 := 85
/-- The row stride of a scanned array. -/
abbrev nc : Fin 100 := 86
/-- Row index. -/
abbrev ii : Fin 100 := 87
/-- Column index. -/
abbrev jj : Fin 100 := 88
/-- Scratch. -/
abbrev t : Fin 100 := 89
/-- Address scratch. -/
abbrev a : Fin 100 := 90
/-- The address of the magnitude block of the current entry. -/
abbrev e : Fin 100 := 91
/-- Constant one. -/
abbrev one : Fin 100 := 92
/-- Constant zero. -/
abbrev zero : Fin 100 := 93
/-- Constant two. -/
abbrev two : Fin 100 := 94
/-- The address of the current product. -/
abbrev pr : Fin 100 := 95
/-- Fragment input: the address of a block (or a word). -/
abbrev ua : Fin 100 := 96
/-- Fragment input: the address of a block. -/
abbrev ub : Fin 100 := 97
/-- Fragment output: the address of a block. -/
abbrev uc : Fin 100 := 98
/-- The address of the block of `d`. -/
abbrev db : Fin 100 := 99

/-! #### Fragments: product, comparison, a word as a block -/

/-- The product of the blocks at `ua` and `ub` (`NatMul`) at the frontier, its address in
`uc`. -/
def mulCode : Code .standard 100 := ram[
  mPa ← ua; mPb ← ub; mBeta ← beta; mFr ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFr; uc ← mRes ]

/-- The comparison of the blocks at `ua` and `ub` (`NatCmp`), its code in `t`. -/
def cmpCode : Code .standard 100 := ram[
  cPa ← ua; cPb ← ub; ⟪NatCmp.program.rename (natBank (by norm_num))⟫; t ← cOrd ]

/-- The word in `ua` as a block (`NatOfWord`) at the frontier, its address in `uc`. -/
def owCode : Code .standard 100 := ram[
  oVv ← ua; oBeta ← beta; oFr ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  frontier ← oFr; uc ← oRes ]

/-- `NatMul.time` is monotone. -/
theorem mulTime_le {la lb L : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    NatMul.time la lb ≤ NatMul.time L L := by
  unfold NatMul.time
  have h1 := Nat.mul_le_mul ha hb
  have h2 : 13 * la * lb ≤ 13 * L * L := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  omega

/-- **Product fragment.** -/
theorem mul_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {A B F L : ℕ}
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hA : Holds w y.mem (y.regs ua) A) (hAe : blockEnd w (y.regs ua) A ≤ F)
    (hB : Holds w y.mem (y.regs ub) B) (hBe : blockEnd w (y.regs ub) B ≤ F)
    (hLA : digitLen w A ≤ L) (hLB : digitLen w B ≤ L)
    (hfit : Fits w (F + NatMul.alloc L L)) :
    ∃ z, ExecWithin w mulCode y z (NatMul.time L L + 7) ∧ z.regs uc = F ∧
      NatAt w z.mem F (A * B) (z.regs frontier) ∧ z.regs frontier ≤ F + NatMul.alloc L L ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ uc → z.regs q = y.regs q := by
  obtain ⟨PA, hPA⟩ : ∃ p, y.regs ua = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y.regs ub = p := ⟨_, rfl⟩
  rw [hPA] at hA hAe
  rw [hPB] at hB hBe
  have hal : NatMul.alloc (digitLen w A) (digitLen w B) ≤ NatMul.alloc L L := by
    unfold NatMul.alloc; omega
  have htm := mulTime_le hLA hLB
  unfold mulCode
  wram_exec [hPA, hPB, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatMul.exec hw (y₁.comap (natBank (k := 25) (n := 100) (by norm_num)))
      (A := A) (B := B) (f := F)
      (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs mFr = F; subst hy₁; wram_simp [hF])
      (by show Holds w y₁.mem (y₁.regs mPa) A; rw [em₁]; subst hy₁; wram_simp [hPA]; exact hA)
      (by show blockEnd w (y₁.regs mPa) A ≤ F; subst hy₁; wram_simp [hPA]; exact hAe)
      (by show Holds w y₁.mem (y₁.regs mPb) B; rw [em₁]; subst hy₁; wram_simp [hPB]; exact hB)
      (by show blockEnd w (y₁.regs mPb) B ≤ F; subst hy₁; wram_simp [hPB]; exact hBe)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hp₂, hbe₂, hF₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs mFr = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  replace hp₂ : NatAt w y₂.mem F (A * B) F₂ := ⟨hp₂, hF₂e ▸ hbe₂⟩
  replace hF₂ : F₂ ≤ F + NatMul.alloc (digitLen w A) (digitLen w B) := hF₂e ▸ hF₂
  have g₂ : ∀ q : Fin 100, 25 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  wram_exec [hF₂e, hres₂]
  refine ⟨by wram_simp, by wram_simp; exact hp₂, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hm₂ c hc, em₁], fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [g₂ q (by omega)]
  have n₁ : q ≠ mPa := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : q ≠ mPb := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : q ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : q ≠ mFr := Fin.ne_of_val_ne (by simp; omega)
  subst hy₁
  wram_simp

/-- **Comparison fragment.** -/
theorem cmp_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {A B L : ℕ}
    (hA : Holds w y.mem (y.regs ua) A) (hB : Holds w y.mem (y.regs ub) B)
    (hfA : Fits w (blockEnd w (y.regs ua) A)) (hfB : Fits w (blockEnd w (y.regs ub) B))
    (hLA : digitLen w A ≤ L) (hLB : digitLen w B ≤ L) :
    ∃ z, ExecWithin w cmpCode y z (NatCmp.time L L + 3) ∧
      z.regs t = (if A < B then 0 else if A = B then 1 else 2) ∧ z.mem = y.mem ∧
      ∀ q : Fin 100, 64 ≤ q.val → q ≠ t → z.regs q = y.regs q := by
  obtain ⟨PA, hPA⟩ : ∃ p, y.regs ua = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y.regs ub = p := ⟨_, rfl⟩
  rw [hPA] at hA hfA
  rw [hPB] at hB hfB
  have htm : NatCmp.time (digitLen w A) (digitLen w B) ≤ NatCmp.time L L := by
    unfold NatCmp.time; omega
  unfold cmpCode
  wram_exec [hPA, hPB]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatCmp.exec hw (y₁.comap (natBank (k := 12) (n := 100) (by norm_num)))
      (A := A) (B := B)
      (by show Holds w y₁.mem (y₁.regs cPa) A; rw [em₁]; subst hy₁; wram_simp [hPA]; exact hA)
      (by show Holds w y₁.mem (y₁.regs cPb) B; rw [em₁]; subst hy₁; wram_simp [hPB]; exact hB)
      (by show Fits w (blockEnd w (y₁.regs cPa) A); subst hy₁; wram_simp [hPA]; exact hfA)
      (by show Fits w (blockEnd w (y₁.regs cPb) B); subst hy₁; wram_simp [hPB]; exact hfB))
    renamed (natBank_injective _) with y₂ ⟨⟨hord₂, hm₂, -, -, -, -⟩, hout₂⟩
  replace hord₂ : y₂.regs cOrd = if A < B then 0 else if A = B then 1 else 2 := hord₂
  have g₂ : ∀ q : Fin 100, 12 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  wram_exec [hord₂]
  refine ⟨by wram_simp, by wram_simp; rw [hm₂, em₁], fun q hq h₁ => ?_⟩
  wram_simp
  rw [g₂ q (by omega)]
  have n₁ : q ≠ cPa := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : q ≠ cPb := Fin.ne_of_val_ne (by simp; omega)
  subst hy₁
  wram_simp

/-- **A word as a block.** -/
theorem ow_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {v F L : ℕ}
    (hv : y.regs ua = v) (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hfv : Fits w v) (hL : digitLen w v ≤ L) (hfit : Fits w (F + NatOfWord.alloc L)) :
    ∃ z, ExecWithin w owCode y z (NatOfWord.time L + 6) ∧ z.regs uc = F ∧
      NatAt w z.mem F v (z.regs frontier) ∧ z.regs frontier ≤ F + NatOfWord.alloc L ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ uc → z.regs q = y.regs q := by
  have hal : NatOfWord.alloc (digitLen w v) ≤ NatOfWord.alloc L := by
    unfold NatOfWord.alloc; omega
  have htm : NatOfWord.time (digitLen w v) ≤ NatOfWord.time L := by
    unfold NatOfWord.time; omega
  unfold owCode
  wram_exec [hv, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have e₁ : y₁.regs oVv = v := by subst hy₁; wram_simp [hv]
  wram_call (NatOfWord.exec hw (y₁.comap (natBank (k := 10) (n := 100) (by norm_num))) (f := F)
      (by show y₁.regs oBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs oFr = F; subst hy₁; wram_simp [hF])
      (by show Fits w (y₁.regs oVv); rw [e₁]; exact hfv)
      (by show Fits w (F + NatOfWord.alloc (digitLen w (y₁.regs oVv))); rw [e₁]
          exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hp₂, hbe₂, hF₂, hm₂, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs oFr = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs oRes = F := hres₂
  replace hp₂ : NatAt w y₂.mem F v F₂ := by
    have h1 : Holds w y₂.mem F (y₁.regs oVv) := hp₂
    have h2 : blockEnd w F (y₁.regs oVv) ≤ y₂.regs oFr := hbe₂
    rw [e₁] at h1 h2
    exact ⟨h1, hF₂e ▸ h2⟩
  replace hF₂ : F₂ ≤ F + NatOfWord.alloc (digitLen w v) := by
    have h : y₂.regs oFr ≤ F + NatOfWord.alloc (digitLen w (y₁.regs oVv)) := hF₂
    rw [e₁, hF₂e] at h
    exact h
  have g₂ : ∀ q : Fin 100, 10 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have e₁' : y₁.regs (natBank (k := 10) (n := 100) (by norm_num) NatOfWord.vv) = v := e₁
  wram_exec [hF₂e, hres₂, e₁']
  refine ⟨by wram_simp, by wram_simp; exact hp₂, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hm₂ c hc, em₁], fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [g₂ q (by omega)]
  have n₁ : q ≠ oVv := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : q ≠ oBeta := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : q ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
  subst hy₁
  wram_simp

/-! #### Running maxima -/

/-- One entry of a running maximum: the magnitude block of the integer whose pointer is at
`base + ((k / d) nc + k % d)`, compared with the block at `cur` (`cmpCode`), replaces it if it is
larger. -/
def maxBody : Code .standard 100 := ram[
  ii ← k / dd; jj ← k % dd; t ← ii * nc; t ← t + jj; a ← base + t; e ← *a; e ← e + one;
  ua ← cur; ub ← e; ⟪cmpCode⟫;
  if t = zero then [ cur ← e ] else [ t ← t ];
  k ← k + one ]

/-- All entries. -/
def maxLoop : Code .standard 100 := .loop (.lt k lim) maxBody

/-- The invariant of a running maximum after `j` entries `ent 0, …, ent (j - 1)`, from the block
`V₀`: the block at `cur` holds a value `V` that bounds the magnitudes seen and is `V₀` or one of
them. -/
def MaxInv (w : ℕ) (m₀ : ℕ → ℕ) (x₀ : Data 100) (F L V₀ : ℕ) (ent : ℕ → ℤ) (j : ℕ)
    (y : Data 100) : Prop :=
  y.mem = m₀ ∧
    (∀ q : Fin 100, 64 ≤ q.val → q ≠ cur → q ≠ k → q ≠ ii → q ≠ jj → q ≠ t → q ≠ a → q ≠ e →
      q ≠ ua → q ≠ ub → y.regs q = x₀.regs q) ∧
    ∃ V, Holds w m₀ (y.regs cur) V ∧ blockEnd w (y.regs cur) V ≤ F ∧ digitLen w V ≤ L ∧
      (∀ j' < j, (ent j').natAbs ≤ V) ∧ (V = V₀ ∨ ∃ j' < j, V = (ent j').natAbs)

/-- One entry. -/
theorem max_step {w : ℕ} (hw : 2 ≤ w) {m₀ : ℕ → ℕ} {x₀ : Data 100} {F L V₀ D NC B n : ℕ}
    {ent : ℕ → ℤ} (hdd : x₀.regs dd = D) (hnc : x₀.regs nc = NC) (hbase : x₀.regs base = B)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hent : ∀ j < n, IntAt w m₀ (m₀ (B + (j / D * NC + j % D))) (ent j) F)
    (hadr : ∀ j < n, B + (j / D * NC + j % D) < F)
    (hLe : ∀ j < n, digitLen w (ent j).natAbs ≤ L) (hF : Fits w F) (hnF : n ≤ F)
    (y : Data 100) (hy : MaxInv w m₀ x₀ F L V₀ ent (y.regs k) y) (hlt : y.regs k < n) :
    ∃ z, ExecWithin w maxBody y z (NatCmp.time L L + 16) ∧
      MaxInv w m₀ x₀ F L V₀ ent (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hm, hreg, V, hV, hVe, hVL, hVle, hVeq⟩ := hy
  have ydd : y.regs dd = D := (hreg dd (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdd
  have ync : y.regs nc = NC := (hreg nc (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnc
  have ybase : y.regs base = B := (hreg base (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase
  have yone : y.regs one = 1 := (hreg one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  have yzero : y.regs zero = 0 := (hreg zero (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
  obtain ⟨Pc, hPc⟩ : ∃ p, y.regs cur = p := ⟨_, rfl⟩
  rw [hPc] at hV hVe
  have had := hadr j hlt
  obtain ⟨P, hP⟩ : ∃ p, m₀ (B + (j / D * NC + j % D)) = p := ⟨_, rfl⟩
  have hI := hent j hlt
  rw [hP] at hI
  obtain ⟨-, hmag, hmagE⟩ := hI
  have hmagE' := hmagE
  unfold blockEnd at hmagE'
  have rd : y.mem (B + (j / D * NC + j % D)) = P := by rw [hm, hP]
  have f₁ : Fits w (j / D) := hF.of_le (by
    have : j / D ≤ j := Nat.div_le_self _ _
    omega)
  have f₂ : Fits w (j % D) := hF.of_le (by
    have : j % D ≤ j := Nat.mod_le _ _
    omega)
  have f₃ : Fits w (j / D * NC) := hF.of_le (by omega)
  have f₄ : Fits w (j / D * NC + j % D) := hF.of_le (by omega)
  have f₅ : Fits w (B + (j / D * NC + j % D)) := hF.of_le (by omega)
  have f₆ : Fits w (P + 1) := hF.of_le (by omega)
  have f₇ : Fits w (j + 1) := hF.of_le (by omega)
  have hVf : Fits w (blockEnd w Pc V) := hF.of_le hVe
  have hEf : Fits w (blockEnd w (P + 1) (ent j).natAbs) := hF.of_le hmagE
  unfold maxBody
  wram_exec [hj, ydd, ync, ybase, rd, yone, hPc]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, ht₂, hm₂, hreg₂⟩ := cmp_exec hw y₁ (A := V) (B := (ent j).natAbs) (L := L)
    (by rw [em₁, hm]; subst hy₁; wram_simp; exact hV)
    (by rw [em₁, hm]; subst hy₁; wram_simp; exact hmag)
    (by subst hy₁; wram_simp; exact hVf) (by subst hy₁; wram_simp; exact hEf) hVL (hLe j hlt)
  refine WP.of_execWithin hy₂ ?_
  have r₂ : ∀ q : Fin 100, 64 ≤ q.val → q ≠ cur → q ≠ k → q ≠ ii → q ≠ jj → q ≠ t → q ≠ a →
      q ≠ e → q ≠ ua → q ≠ ub → y₂.regs q = x₀.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [hreg₂ q hq h₅]
    subst hy₁
    wram_simp
    exact hreg q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have y₂z : y₂.regs zero = 0 := by
    rw [r₂ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact hzero
  have y₂one : y₂.regs one = 1 := by
    rw [r₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact hone
  have y₂k : y₂.regs k = j := by rw [hreg₂ k (by decide) (by decide)]; subst hy₁; wram_simp [hj]
  have y₂e : y₂.regs e = P + 1 := by rw [hreg₂ e (by decide) (by decide)]; subst hy₁; wram_simp
  have y₂cur : y₂.regs cur = Pc := by
    rw [hreg₂ cur (by decide) (by decide)]; subst hy₁; wram_simp [hPc]
  have hm₂' : y₂.mem = m₀ := by rw [hm₂, em₁, hm]
  by_cases hVE : V < (ent j).natAbs
  · have ht₂' : y₂.regs t = 0 := by rw [ht₂, ite_eq_left hVE]
    wram_exec [ht₂', y₂z, y₂e, y₂k, y₂one]
    refine ⟨⟨by wram_simp [hm₂'], fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_,
      (ent j).natAbs, ?_, ?_, hLe j hlt, fun j' hj' => ?_, Or.inr ⟨j, by omega, rfl⟩⟩,
      by wram_simp⟩
    · wram_simp; exact r₂ q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    · wram_simp; exact hmag
    · wram_simp; exact hmagE
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact (hVle j' h).trans hVE.le
      · exact le_rfl
  · have ht₂' : y₂.regs t ≠ 0 := by
      rw [ht₂, ite_eq_right hVE]; split <;> omega
    wram_exec [ht₂', y₂z, y₂k, y₂one]
    refine ⟨⟨by wram_simp [hm₂'], fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_,
      V, ?_, ?_, hVL, fun j' hj' => ?_, ?_⟩, by wram_simp⟩
    · wram_simp; exact r₂ q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    · wram_simp; rw [y₂cur]; exact hV
    · wram_simp; rw [y₂cur]; exact hVe
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact hVle j' h
      · omega
    · rcases hVeq with h | ⟨j', hj', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', by omega, h⟩

/-- **A running maximum.** From `k = 0` and the block `V₀` at `cur`, the loop scans the integers
`ent j` (`j < n`) whose pointers lie at `base + ((j / d) nc + j % d)` and leaves at `cur` a block
`V` bounding all their magnitudes that is `V₀` or one of them. Memory is unchanged. -/
theorem max_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 100) {F L V₀ D NC B n : ℕ} {ent : ℕ → ℤ}
    (hdd : x₀.regs dd = D) (hnc : x₀.regs nc = NC) (hbase : x₀.regs base = B)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hlim : x₀.regs lim = n)
    (hk : x₀.regs k = 0)
    (hent : ∀ j < n, IntAt w x₀.mem (x₀.mem (B + (j / D * NC + j % D))) (ent j) F)
    (hadr : ∀ j < n, B + (j / D * NC + j % D) < F)
    (hLe : ∀ j < n, digitLen w (ent j).natAbs ≤ L) (hF : Fits w F) (hnF : n ≤ F)
    (hV₀ : Holds w x₀.mem (x₀.regs cur) V₀) (hV₀e : blockEnd w (x₀.regs cur) V₀ ≤ F)
    (hV₀L : digitLen w V₀ ≤ L) :
    ∃ z, ExecWithin w maxLoop x₀ z (n * (NatCmp.time L L + 18) + 2) ∧ z.mem = x₀.mem ∧
      (∀ q : Fin 100, 64 ≤ q.val → q ≠ cur → q ≠ k → q ≠ ii → q ≠ jj → q ≠ t → q ≠ a →
        q ≠ e → q ≠ ua → q ≠ ub → z.regs q = x₀.regs q) ∧ z.regs k = n ∧
      ∃ V, Holds w x₀.mem (z.regs cur) V ∧ blockEnd w (z.regs cur) V ≤ F ∧ digitLen w V ≤ L ∧
        (∀ j < n, (ent j).natAbs ≤ V) ∧ (V = V₀ ∨ ∃ j < n, V = (ent j).natAbs) := by
  obtain ⟨z, hz, ⟨hm, hreg, hV⟩, hzk⟩ := ExecWithin.loop_count (index := k) (limit := lim)
    (N := n) (body := maxBody) (T := NatCmp.time L L + 16)
    (fun j y => MaxInv w x₀.mem x₀ F L V₀ ent j y)
    (fun y hy => (hy.2.1 lim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlim)
    (fun y hy hlt => max_step hw hdd hnc hbase hone hzero hent hadr hLe hF hnF y hy hlt)
    (by rw [hk]; exact Nat.zero_le _)
    (by rw [hk]
        exact ⟨rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, V₀, hV₀, hV₀e, hV₀L,
          fun j' hj' => absurd hj' (Nat.not_lt_zero _), Or.inl rfl⟩)
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (le_of_eq (by ring)), hm, hreg, hzk, hV⟩

/-- A finite supremum characterized by bounds: an upper bound that is `0` or a value. -/
theorem sup_eq_of_bounds {α : Type*} (s : Finset α) (f : α → ℕ) {V : ℕ}
    (h₁ : ∀ i ∈ s, f i ≤ V) (h₂ : V = 0 ∨ ∃ i ∈ s, V = f i) : s.sup f = V := by
  refine le_antisymm (Finset.sup_le h₁) ?_
  rcases h₂ with h | ⟨i, hi, h⟩
  · rw [h]; exact Nat.zero_le _
  · rw [h]; exact Finset.le_sup hi

/-- Row-major indices: `(i d + c) / d = i` for `c < d`. -/
theorem rowMajor_div {i c D : ℕ} (hc : c < D) : (i * D + c) / D = i :=
  Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- Row-major indices: `(i d + c) % d = c` for `c < d`. -/
theorem rowMajor_mod {i c D : ℕ} (hc : c < D) : (i * D + c) % D = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- **`qMax` from the bounds of a running maximum** over the entries of `qInt Q` in row-major
order. -/
theorem qMax_eq_of_bounds {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {ent : ℕ → ℤ} {V : ℕ}
    (hent : ∀ (i j : Fin d), ent (i * d + j) = qInt Q i j)
    (h₁ : ∀ j < d * d, (ent j).natAbs ≤ V) (h₂ : V = 0 ∨ ∃ j < d * d, V = (ent j).natAbs) :
    qMax Q = V := by
  unfold qMax
  refine sup_eq_of_bounds _ _ (fun p _ => ?_) ?_
  · have hlt : (p.1 : ℕ) * d + p.2 < d * d := by
      have h1 := p.1.2
      have h2 := p.2.2
      calc (p.1 : ℕ) * d + p.2 < (p.1 : ℕ) * d + d := by omega
        _ = ((p.1 : ℕ) + 1) * d := by ring
        _ ≤ d * d := Nat.mul_le_mul_right _ h1
    have := h₁ _ hlt
    rwa [hent] at this
  · rcases h₂ with h | ⟨j, hj, h⟩
    · exact Or.inl h
    · have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at hj
        · exact h0
      have hi : j / d < d := by
        rw [Nat.div_lt_iff_lt_mul hd]; exact hj
      have hc : j % d < d := Nat.mod_lt _ hd
      refine Or.inr ⟨(⟨j / d, hi⟩, ⟨j % d, hc⟩), Finset.mem_univ _, ?_⟩
      rw [h]
      show (ent j).natAbs = (qInt Q ⟨j / d, hi⟩ ⟨j % d, hc⟩).natAbs
      rw [← hent]
      congr 2
      exact (Nat.div_add_mod' j d).symm

/-- **`vecMax` from the bounds of a running maximum** over the entries in order. -/
theorem vecMax_eq_of_bounds {d : ℕ} {v : Fin d → ℤ} {V : ℕ}
    (h₁ : ∀ j < d, (finExt v j).natAbs ≤ V) (h₂ : V = 0 ∨ ∃ j < d, V = (finExt v j).natAbs) :
    vecMax v = V := by
  unfold vecMax
  refine sup_eq_of_bounds _ _ (fun j _ => ?_) ?_
  · have := h₁ j j.2
    rwa [finExt_of_lt v j.2] at this
  · rcases h₂ with h | ⟨j, hj, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
      rw [h, finExt_of_lt v hj]

/-! #### Bounds -/

/-- The bit bound of every number the routine computes: `intBound Q x y ≤ 2 ^ ibBits d b`
(`intBound_le`). -/
def ibBits (d b : ℕ) : ℕ := d * d + (d + 1) * ((d * d + 1) * b) + b + d

/-- The digit bound of every number the routine computes. -/
def digBound (d b : ℕ) : ℕ := ibBits d b + 1

/-- The fixed registers. -/
def Fx (w P X Y D : ℕ) (y : Data 100) : Prop :=
  y.regs pq = P ∧ y.regs px = X ∧ y.regs py = Y ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs dd = D ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2

/-- The fixed registers are kept when the registers listed are. -/
theorem Fx.of_regs {w P X Y D : ℕ} {y z : Data 100} (h : Fx w P X Y D y)
    (hz : ∀ q : Fin 100, q ∈ [pq, px, py, beta, half, dd, one, zero, two] →
      z.regs q = y.regs q) : Fx w P X Y D z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨(hz pq (by simp)).trans h1, (hz px (by simp)).trans h2, (hz py (by simp)).trans h3,
    (hz beta (by simp)).trans h4, (hz half (by simp)).trans h5, (hz dd (by simp)).trans h6,
    (hz one (by simp)).trans h7, (hz zero (by simp)).trans h8, (hz two (by simp)).trans h9⟩

/-! #### Phase A: the common denominator and the table of `[qInt Q | I]` -/

/-- **Phase A**: constants, `d`, the block of `qDen Q = famDen Q` (`HNFDen`) and the table of
`[qInt Q | I] = augmentId (famRows Q)` (`HNFAug`). -/
def phA : Code .standard 100 := ram[
  one ← #1; zero ← #0; two ← #2; dd ← *pq;
  dPv ← pq; dBeta ← beta; dHalf ← half; dFr ← frontier;
  ⟪HNFDen.program.rename (natBank (by norm_num))⟫;
  frontier ← dFr; pD ← dRes;
  aPv ← pq; aPd ← pD; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪HNFAug.program.rename (natBank (by norm_num))⟫;
  frontier ← aFr; pt ← aRes ]

/-- Phase A. -/
theorem phA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {d b f : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + HNFDen.alloc d d b + HNFAug.alloc d d b)) :
    ∃ y, ExecWithin w phA x y (HNFDen.time d d b + HNFAug.time d d b + 20) ∧
      Fx w (x.regs pq) (x.regs px) (x.regs py) d y ∧
      IntMatTableAt w y.mem (y.regs pt) (augmentId (famRows Q)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + HNFDen.alloc d d b + HNFAug.alloc d d b ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  rw [hPQ] at hQ ⊢
  have hQ' := hQ
  obtain ⟨hQsz, hQd, -, -⟩ := hQ'
  have hfw : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f₁ : Fits w 1 := by show 1 < 2 ^ w; omega
  have f₂ : Fits w 2 := by show 2 < 2 ^ w; omega
  unfold phA
  wram_exec [hPQ, hQd, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (HNFDen.exec hw (y₁.comap (natBank (k := 51) (n := 100) (by norm_num)))
      (m := d) (n := d) (b := b) (f := f) (P := Q) (fun a c => (hbQ a c).2)
      (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs dFr = f; subst hy₁; wram_simp [hf])
      (by show VecListAt w y₁.mem (y₁.regs dPv) Q f; rw [em₁]; subst hy₁; wram_simp [hPQ]
          exact hQ)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hD₂, hlo₂, hhi₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFr = F' := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs dRes = p := ⟨_, rfl⟩
  replace hD₂ : NatAt w y₂.mem R₂ (famDen Q) F₂ := by
    have h : NatAt w y₂.mem (y₂.regs dRes) (famDen Q) (y₂.regs dFr) := hD₂
    rw [hR₂, hF₂] at h; exact h
  replace hlo₂ : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  replace hhi₂ : F₂ ≤ f + HNFDen.alloc d d b := by rw [← hF₂]; exact hhi₂
  have g₂ : ∀ q : Fin 100, 51 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have y₂pq : y₂.regs pq = PQ := by rw [g₂ pq (by decide)]; subst hy₁; wram_simp [hPQ]
  have y₂beta : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [g₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
  have hm₂' : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  wram_exec [hF₂, hR₂, y₂pq, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (HNFAug.exec hw (y₃.comap (natBank (k := 63) (n := 100) (by norm_num)))
      (m := d) (n := d) (b := b) (f := F₂) (pD := R₂) (P := Q) hbQ
      (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs aHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs aFr = F₂; subst hy₃; wram_simp)
      (by show VecListAt w y₃.mem (y₃.regs aPv) Q F₂; rw [em₃]; subst hy₃; wram_simp
          exact (hQ.mono_mem hm₂').mono_cosets hlo₂)
      (by show y₃.regs aPd = R₂; subst hy₃; wram_simp)
      (by show NatAt w y₃.mem R₂ (famDen Q) F₂; rw [em₃]; exact hD₂)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hT₄, hlo₄, hhi₄, hm₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs aFr = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs aRes = F₂ + 5 := hres₄
  replace hT₄ : IntMatTableAt w y₄.mem (F₂ + 5) (augmentId (famRows Q)) F₄ := by
    rw [← hF₄]; exact hT₄
  replace hlo₄ : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  replace hhi₄ : F₄ ≤ F₂ + HNFAug.alloc d d b := by rw [← hF₄]; exact hhi₄
  have g₄ : ∀ q : Fin 100, 63 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  wram_exec [hF₄, hres₄]
  refine ⟨?_, by wram_simp; exact hT₄, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hm₄ c (by omega), em₃, hm₂' c hc]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;> rw [g₄ _ (by decide)] <;>
    subst hy₃ <;> wram_simp <;> rw [g₂ _ (by decide)] <;> subst hy₁ <;>
    wram_simp [hPQ, hbeta, hhalf]

/-! #### Phase B: `qMax Q`, `vecMax x`, `vecMax y` -/

/-- **Phase B**: the block `0`, then running maxima over the entries of `qInt Q` (the first `d`
columns of the table of phase A, row-major), of `x` and of `y`. -/
def phB : Code .standard 100 := ram[
  zb ← frontier; *zb ← zero; frontier ← zb + one;
  cur ← zb; base ← pt + two; t ← dd + dd; nc ← t; lim ← dd * dd; k ← #0; ⟪maxLoop⟫;
  qm ← cur;
  cur ← zb; base ← px + one; nc ← zero; lim ← dd; k ← #0; ⟪maxLoop⟫; xm ← cur;
  cur ← zb; base ← py + one; nc ← zero; lim ← dd; k ← #0; ⟪maxLoop⟫; ym ← cur ]

/-- The entries of the table of `[qInt Q | I]` in the first `d` columns. -/
theorem tableEntry_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {T : Cslib.LinearAlgebra.IntTable}
    (hTent : ∀ (i : Fin d) (j : Fin (d + d)), T.entry i j = augmentId (famRows Q) i j)
    {i c : ℕ} (hi : i < d) (hc : c < d) : T.entry i c = qInt Q ⟨i, hi⟩ ⟨c, hc⟩ := by
  have h := hTent ⟨i, hi⟩ ⟨c, by omega⟩
  rw [HNFAug.augmentId_apply_lt _ _ _ hc] at h
  exact h

/-- The entries of `qInt Q` are at most `2 ^ ((d d + 1) b)`. -/
theorem natAbs_qInt_le {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) (i j : Fin d) :
    (qInt Q i j).natAbs ≤ 2 ^ ((d * d + 1) * b) :=
  HNFAug.famRows_natAbs_le (P := Q) hbQ i j

/-- `(d d + 1) b ≤ ibBits d b`. -/
theorem qBits_le_ibBits (d b : ℕ) : (d * d + 1) * b ≤ ibBits d b := by
  unfold ibBits
  have : (d * d + 1) * b ≤ (d + 1) * ((d * d + 1) * b) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The registers written by phase B. -/
def phBRegs : List (Fin 100) := [zb, frontier, cur, base, t, nc, lim, k, qm, xm, ym, ii, jj, a, e,
  ua, ub]

set_option maxHeartbeats 4000000 in
/-- Phase B. -/
theorem phB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {d b F P X Y : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {xv yv : Fin d → ℤ}
    (hFx : Fx w P X Y d y) (hF : y.regs frontier = F)
    (hT : IntMatTableAt w y.mem (y.regs pt) (augmentId (famRows Q)) F)
    (hx : IntVecAt w y.mem X xv F) (hy : IntVecAt w y.mem Y yv F)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (F + 1)) :
    ∃ z, ExecWithin w phB y z
        ((d * d + d + d) * (NatCmp.time (digBound d b) (digBound d b) + 18) + 30) ∧
      Fx w P X Y d z ∧ z.regs frontier = F + 1 ∧ (∀ c < F, z.mem c = y.mem c) ∧
      NatAt w z.mem (z.regs qm) (qMax Q) (F + 1) ∧
      NatAt w z.mem (z.regs xm) (vecMax xv) (F + 1) ∧
      NatAt w z.mem (z.regs ym) (vecMax yv) (F + 1) := by
  have hFx' := hFx
  obtain ⟨hP, hX, hY, hbeta, hhalf, hdd, hone, hzero, htwo⟩ := hFx'
  obtain ⟨PT, hPT⟩ : ∃ p, y.regs pt = p := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain ⟨T, ⟨-, hTsz, -, -, hTe⟩, hTr, hTc, hTent⟩ := hT
  rw [hTr, hTc] at hTsz
  simp only [hTr, hTc] at hTe
  have hxsz := hx.1
  have hysz := hy.1
  have hLd : (d * d + 1) * b + 1 ≤ digBound d b := by
    unfold digBound; have := qBits_le_ibBits d b; omega
  have hLb : b + 1 ≤ digBound d b := by unfold digBound ibBits; omega
  have hdd2 : d * d ≤ d * (d + d) := Nat.mul_le_mul_left _ (by omega)
  have hd2 : d + d ≤ PT + 2 + d * (d + d) := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; omega
    · have : 1 * (d + d) ≤ d * (d + d) := Nat.mul_le_mul_right _ h0
      omega
  have fF : Fits w F := hfit.of_le (by omega)
  have fpt : Fits w (PT + 2) := hfit.of_le (by omega)
  have fdd : Fits w (d + d) := hfit.of_le (by omega)
  have fdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have fX : Fits w (X + 1) := hfit.of_le (by omega)
  have fY : Fits w (Y + 1) := hfit.of_le (by omega)
  unfold phB
  wram_exec [hF, hzero, hPT, htwo, hdd, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update y.mem F 0 := by subst hy₁; rfl
  have hlow₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega)]
  have hz₁ : y₁.mem F = 0 := by rw [em₁, Function.update_self]
  have hzF : blockEnd w F 0 ≤ F + 1 := by unfold blockEnd; rw [digitLen_zero]
  -- the first running maximum: `qMax Q`
  obtain ⟨z₁, hz₁e, hm₁, hreg₁, -, V₁, hV₁, hV₁e, -, hV₁le, hV₁eq⟩ := max_exec hw y₁
    (F := F + 1) (L := digBound d b) (V₀ := 0) (D := d) (NC := d + d) (B := PT + 2)
    (n := d * d) (ent := fun j => T.entry (j / d) (j % d))
    (by subst hy₁; wram_simp [hdd]) (by subst hy₁; wram_simp [hdd])
    (by subst hy₁; wram_simp [hPT]) (by subst hy₁; wram_simp [hone])
    (by subst hy₁; wram_simp [hzero]) (by subst hy₁; wram_simp [hdd])
    (by subst hy₁; wram_simp)
    (fun j hj => by
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at hj
        · exact h0
      have hi : j / d < d := by rw [Nat.div_lt_iff_lt_mul hd]; exact hj
      have hc : j % d < d := Nat.mod_lt _ hd
      have hlt : j / d * (d + d) + j % d < d * (d + d) := by
        have : (j / d + 1) * (d + d) ≤ d * (d + d) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h := hTe (j / d) hi (j % d) (by omega)
      rw [hlow₁ _ (by omega)]
      exact ((h.mono_mem hlow₁).mono (by omega)))
    (fun j hj => by
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at hj
        · exact h0
      have hi : j / d < d := by rw [Nat.div_lt_iff_lt_mul hd]; exact hj
      have hlt : j / d * (d + d) + j % d < d * (d + d) := by
        have : (j / d + 1) * (d + d) ≤ d * (d + d) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, Nat.one_mul] at this
        have := Nat.mod_lt j hd
        omega
      omega)
    (fun j hj => by
      have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at hj
        · exact h0
      have hi : j / d < d := by rw [Nat.div_lt_iff_lt_mul hd]; exact hj
      have hc : j % d < d := Nat.mod_lt _ hd
      show digitLen w (T.entry (j / d) (j % d)).natAbs ≤ digBound d b
      rw [tableEntry_eq hTent hi hc]
      exact (digitLen_le_of_le_two_pow hw (natAbs_qInt_le hbQ _ _)).trans hLd)
    hfit (by omega)
    (by rw [show y₁.regs cur = F by subst hy₁; wram_simp]; exact holds_zero hz₁)
    (by rw [show y₁.regs cur = F by subst hy₁; wram_simp]; exact hzF)
    (by rw [digitLen_zero]; exact Nat.zero_le _)
  have hqm : qMax Q = V₁ := qMax_eq_of_bounds (ent := fun j => T.entry (j / d) (j % d))
    (fun i j => by
      show T.entry ((i * d + j) / d) ((i * d + j) % d) = _
      rw [rowMajor_div j.2, rowMajor_mod j.2]
      exact tableEntry_eq hTent i.2 j.2)
    hV₁le hV₁eq
  obtain ⟨C₁, hC₁⟩ : ∃ p, z₁.regs cur = p := ⟨_, rfl⟩
  rw [hC₁] at hV₁ hV₁e
  refine WP.of_execWithin hz₁e ?_
  have r₁ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phBRegs → z₁.regs q = y.regs q := by
    intro q hq hS
    simp only [phBRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅, b₁₆, b₁₇⟩ := hS
    rw [hreg₁ q hq b₃ b₈ b₁₂ b₁₃ b₅ b₁₄ b₁₅ b₁₆ b₁₇]
    subst hy₁
    wram_simp
  have z₁zb : z₁.regs zb = F := by
    rw [hreg₁ zb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hF]
  have z₁px : z₁.regs px = X := (r₁ px (by decide) (by decide)).trans hX
  have z₁py : z₁.regs py = Y := (r₁ py (by decide) (by decide)).trans hY
  have z₁zero : z₁.regs zero = 0 := (r₁ zero (by decide) (by decide)).trans hzero
  have z₁one : z₁.regs one = 1 := (r₁ one (by decide) (by decide)).trans hone
  have z₁dd : z₁.regs dd = d := (r₁ dd (by decide) (by decide)).trans hdd
  wram_exec [hC₁, z₁zb, z₁px, z₁zero, z₁dd, z₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; exact hm₁
  -- the second running maximum: `vecMax x`
  obtain ⟨z₂, hz₂e, hm₂, hreg₂, -, V₂, hV₂, hV₂e, -, hV₂le, hV₂eq⟩ := max_exec hw y₂
    (F := F + 1) (L := digBound d b) (V₀ := 0) (D := d) (NC := 0) (B := X + 1)
    (n := d) (ent := finExt xv)
    (by subst hy₂; wram_simp [z₁dd]) (by subst hy₂; wram_simp [z₁zero])
    (by subst hy₂; wram_simp [z₁px]) (by subst hy₂; wram_simp [z₁one])
    (by subst hy₂; wram_simp [z₁zero]) (by subst hy₂; wram_simp [z₁dd])
    (by subst hy₂; wram_simp)
    (fun j hj => by
      rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hj, finExt_of_lt xv hj, em₂,
        hlow₁ _ (by omega)]
      exact ((hx.2.2 ⟨j, hj⟩).mono_mem hlow₁).mono (by omega))
    (fun j hj => by rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hj]; omega)
    (fun j hj => by
      rw [finExt_of_lt xv hj]; exact (digitLen_le_of_le_two_pow hw (hbx _)).trans hLb)
    hfit (by omega)
    (by rw [show y₂.regs cur = F by subst hy₂; wram_simp [z₁zb], em₂]; exact holds_zero hz₁)
    (by rw [show y₂.regs cur = F by subst hy₂; wram_simp [z₁zb]]; exact hzF)
    (by rw [digitLen_zero]; exact Nat.zero_le _)
  have hxm : vecMax xv = V₂ := vecMax_eq_of_bounds hV₂le hV₂eq
  obtain ⟨C₂, hC₂⟩ : ∃ p, z₂.regs cur = p := ⟨_, rfl⟩
  rw [hC₂] at hV₂ hV₂e
  refine WP.of_execWithin hz₂e ?_
  have r₂ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phBRegs → z₂.regs q = z₁.regs q := by
    intro q hq hS
    simp only [phBRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅, b₁₆, b₁₇⟩ := hS
    rw [hreg₂ q hq b₃ b₈ b₁₂ b₁₃ b₅ b₁₄ b₁₅ b₁₆ b₁₇]
    subst hy₂
    wram_simp
  have z₂zb : z₂.regs zb = F := by
    rw [hreg₂ zb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁zb]
  have z₂qm : z₂.regs qm = C₁ := by
    rw [hreg₂ qm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp
  have z₂py : z₂.regs py = Y := (r₂ py (by decide) (by decide)).trans z₁py
  have z₂zero : z₂.regs zero = 0 := (r₂ zero (by decide) (by decide)).trans z₁zero
  have z₂one : z₂.regs one = 1 := (r₂ one (by decide) (by decide)).trans z₁one
  have z₂dd : z₂.regs dd = d := (r₂ dd (by decide) (by decide)).trans z₁dd
  wram_exec [hC₂, z₂zb, z₂py, z₂zero, z₂dd, z₂one]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₁.mem := by subst hy₃; rw [← em₂]; exact hm₂
  -- the third running maximum: `vecMax y`
  obtain ⟨z₃, hz₃e, hm₃, hreg₃, -, V₃, hV₃, hV₃e, -, hV₃le, hV₃eq⟩ := max_exec hw y₃
    (F := F + 1) (L := digBound d b) (V₀ := 0) (D := d) (NC := 0) (B := Y + 1)
    (n := d) (ent := finExt yv)
    (by subst hy₃; wram_simp [z₂dd]) (by subst hy₃; wram_simp [z₂zero])
    (by subst hy₃; wram_simp [z₂py]) (by subst hy₃; wram_simp [z₂one])
    (by subst hy₃; wram_simp [z₂zero]) (by subst hy₃; wram_simp [z₂dd])
    (by subst hy₃; wram_simp)
    (fun j hj => by
      rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hj, finExt_of_lt yv hj, em₃,
        hlow₁ _ (by omega)]
      exact ((hy.2.2 ⟨j, hj⟩).mono_mem hlow₁).mono (by omega))
    (fun j hj => by rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hj]; omega)
    (fun j hj => by
      rw [finExt_of_lt yv hj]; exact (digitLen_le_of_le_two_pow hw (hby _)).trans hLb)
    hfit (by omega)
    (by rw [show y₃.regs cur = F by subst hy₃; wram_simp [z₂zb], em₃]; exact holds_zero hz₁)
    (by rw [show y₃.regs cur = F by subst hy₃; wram_simp [z₂zb]]; exact hzF)
    (by rw [digitLen_zero]; exact Nat.zero_le _)
  have hym : vecMax yv = V₃ := vecMax_eq_of_bounds hV₃le hV₃eq
  obtain ⟨C₃, hC₃⟩ : ∃ p, z₃.regs cur = p := ⟨_, rfl⟩
  rw [hC₃] at hV₃ hV₃e
  refine WP.of_execWithin hz₃e ?_
  have r₃ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phBRegs → z₃.regs q = z₂.regs q := by
    intro q hq hS
    simp only [phBRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅, b₁₆, b₁₇⟩ := hS
    rw [hreg₃ q hq b₃ b₈ b₁₂ b₁₃ b₅ b₁₄ b₁₅ b₁₆ b₁₇]
    subst hy₃
    wram_simp
  have z₃qm : z₃.regs qm = C₁ := by
    rw [hreg₃ qm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₃; wram_simp [z₂qm]
  have z₃xm : z₃.regs xm = C₂ := by
    rw [hreg₃ xm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₃; wram_simp
  have z₃fr : z₃.regs frontier = F + 1 := by
    rw [hreg₃ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₃; wram_simp
    rw [hreg₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp
    rw [hreg₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hF]
  have em₄ : z₃.mem = y₁.mem := by rw [hm₃, em₃]
  have htm : (d * d + d + d) * (NatCmp.time (digBound d b) (digBound d b) + 18) =
      d * d * (NatCmp.time (digBound d b) (digBound d b) + 18) +
        d * (NatCmp.time (digBound d b) (digBound d b) + 18) +
        d * (NatCmp.time (digBound d b) (digBound d b) + 18) := by ring
  wram_exec [hC₃]
  refine ⟨?_, ?_, fun c hc => ?_, ?_, ?_, ?_⟩
  · refine hFx.of_regs fun q hq => ?_
    have h64 : 64 ≤ q.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hS : q ∉ phBRegs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have n₁ : q ≠ ym := fun h => hS (by rw [h]; simp [phBRegs])
    wram_simp
    rw [r₃ q h64 hS, r₂ q h64 hS, r₁ q h64 hS]
  · wram_simp; exact z₃fr
  · wram_simp; rw [em₄, hlow₁ c hc]
  · wram_simp; rw [z₃qm, em₄, hqm]; exact ⟨hV₁, hV₁e⟩
  · wram_simp; rw [z₃xm, em₄, hxm, ← em₂]; exact ⟨hV₂, hV₂e⟩
  · wram_simp; rw [em₄, hym, ← em₃]; exact ⟨hV₃, hV₃e⟩

/-! #### Phase C: `max (qMax Q) 1`, `d!` and `max (qMax Q) 1 ^ d` -/

/-- One factor of the factorial: `fac ← fac · (k + 1)` (`owCode`, `mulCode`). -/
def facBody : Code .standard 100 := ram[
  t ← k + one; ua ← t; ⟪owCode⟫; ua ← fac; ub ← uc; ⟪mulCode⟫; fac ← uc; k ← k + one ]

/-- The factorial loop. -/
def facLoop : Code .standard 100 := .loop (.lt k dd) facBody

/-- One factor of the power: `pw ← pw · m1` (`mulCode`). -/
def powBody : Code .standard 100 := ram[ ua ← pw; ub ← m1; ⟪mulCode⟫; pw ← uc; k ← k + one ]

/-- The power loop. -/
def powLoop : Code .standard 100 := .loop (.lt k dd) powBody

/-- The invariant of the factorial loop after `j` factors. -/
def FacInv (w : ℕ) (x₀ : Data 100) (F₀ L : ℕ) (j : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ fac → q ≠ k → q ≠ t → q ≠ ua → q ≠ ub →
      q ≠ uc → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + j * (NatOfWord.alloc L + NatMul.alloc L L) ∧
    (∀ c < F₀, y.mem c = x₀.mem c) ∧
    NatAt w y.mem (y.regs fac) j.factorial (y.regs frontier)

/-- One factor of the factorial. -/
theorem fac_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 100} {F₀ L D : ℕ}
    (hone : x₀.regs one = 1) (hbeta : x₀.regs beta = radix w)
    (hL : ∀ j ≤ D, digitLen w j.factorial ≤ L ∧ digitLen w j ≤ L)
    (hfit : Fits w (F₀ + D * (NatOfWord.alloc L + NatMul.alloc L L)))
    (y : Data 100) (hy : FacInv w x₀ F₀ L (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w facBody y z (NatOfWord.time L + NatMul.time L L + 19) ∧
      FacInv w x₀ F₀ L (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hreg, hlo, hhi, hmem, hfac⟩ := hy
  have yone : y.regs one = 1 := (hreg one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hone
  have ybeta : y.regs beta = radix w := (hreg beta (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbeta
  obtain ⟨Fj, hFj⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ p, y.regs fac = p := ⟨_, rfl⟩
  rw [hFj, hPf] at hfac
  rw [hFj] at hlo hhi
  obtain ⟨A, hA⟩ : ∃ A, NatOfWord.alloc L + NatMul.alloc L L = A := ⟨_, rfl⟩
  rw [hA] at hfit hhi
  have hjD : j + 1 ≤ D := hlt
  have hstep : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hle : (j + 1) * A ≤ D * A := Nat.mul_le_mul_right _ hjD
  have hA1 : 1 ≤ A := by rw [← hA]; unfold NatOfWord.alloc; omega
  have hDA : D ≤ D * A := Nat.le_mul_of_pos_right _ hA1
  have f₁ : Fits w (j + 1) := hfit.of_le (by omega)
  have hfacE := hfac.2
  unfold facBody
  wram_exec [hj, yone]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, huc₂, hN₂, hF₂, hm₂, hreg₂⟩ := ow_exec hw y₁ (v := j + 1) (F := Fj)
    (L := L) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hFj])
    (by subst hy₁; wram_simp [ybeta]) f₁ (hL (j + 1) hjD).2
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂e] at hN₂ hF₂
  have hFjF₂ : Fj < F₂ := by have := hN₂.lt; omega
  have y₂fac : y₂.regs fac = Pf := by
    rw [hreg₂ fac (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hPf]
  have y₂beta : y₂.regs beta = radix w := by
    rw [hreg₂ beta (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [ybeta]
  have y₂one : y₂.regs one = 1 := by
    rw [hreg₂ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [yone]
  have y₂k : y₂.regs k = j := by
    rw [hreg₂ k (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hj]
  have hm₂' : ∀ c < Fj, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have hfac₂ : NatAt w y₂.mem Pf j.factorial F₂ :=
    (hfac.mono_mem hm₂').mono (by omega)
  wram_exec [y₂fac, huc₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, huc₄, hN₄, hF₄, hm₄, hreg₄⟩ := mul_exec hw y₃ (A := j.factorial) (B := j + 1)
    (F := F₂) (L := L) (by subst hy₃; wram_simp [hF₂e]) (by subst hy₃; wram_simp [y₂beta])
    (by rw [em₃]; subst hy₃; wram_simp; exact hfac₂.1)
    (by subst hy₃; wram_simp; exact hfac₂.2)
    (by rw [em₃]; subst hy₃; wram_simp; exact hN₂.1)
    (by subst hy₃; wram_simp; exact hN₂.2)
    (hL j (by omega)).1 (hL (j + 1) hjD).2
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄e] at hN₄ hF₄
  have hF₂F₄ : F₂ < F₄ := by have := hN₄.lt; omega
  have y₄one : y₄.regs one = 1 := by
    rw [hreg₄ one (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂one]
  have y₄k : y₄.regs k = j := by
    rw [hreg₄ k (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂k]
  have hval : j.factorial * (j + 1) = (j + 1).factorial := by
    rw [Nat.factorial_succ, Nat.mul_comm]
  wram_exec [huc₄, y₄one, y₄k]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, ?_, fun c hc => ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hreg₄ q hq h₁ h₇]
    subst hy₃
    wram_simp
    rw [hreg₂ q hq h₁ h₇]
    subst hy₁
    wram_simp
    exact hreg q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp; rw [hF₄e]; omega
  · wram_simp; rw [hF₄e, hA]; omega
  · wram_simp; rw [hm₄ c (by omega), em₃, hm₂ c (by omega), em₁]; exact hmem c hc
  · wram_simp; rw [← hval, hF₄e]; exact hN₄

/-- **The factorial loop.** From `k = 0` and the block `1` at `fac`, the loop leaves at `fac`
the block of `D!`. -/
theorem fac_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 100) {F₀ L D : ℕ}
    (hdd : x₀.regs dd = D) (hone : x₀.regs one = 1) (hbeta : x₀.regs beta = radix w)
    (hk : x₀.regs k = 0) (hF₀ : x₀.regs frontier = F₀)
    (hfac : NatAt w x₀.mem (x₀.regs fac) 1 F₀)
    (hL : ∀ j ≤ D, digitLen w j.factorial ≤ L ∧ digitLen w j ≤ L)
    (hfit : Fits w (F₀ + D * (NatOfWord.alloc L + NatMul.alloc L L))) :
    ∃ z, ExecWithin w facLoop x₀ z (D * (NatOfWord.time L + NatMul.time L L + 21) + 2) ∧
      (∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ fac → q ≠ k → q ≠ t → q ≠ ua → q ≠ ub →
        q ≠ uc → z.regs q = x₀.regs q) ∧
      F₀ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₀ + D * (NatOfWord.alloc L + NatMul.alloc L L) ∧
      (∀ c < F₀, z.mem c = x₀.mem c) ∧ NatAt w z.mem (z.regs fac) D.factorial (z.regs frontier) := by
  obtain ⟨z, hz, ⟨hreg, hlo, hhi, hmem, hfz⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := dd) (N := D) (body := facBody) (T := NatOfWord.time L + NatMul.time L L + 19)
    (fun j y => FacInv w x₀ F₀ L j y)
    (fun y hy => (hy.1 dd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hdd)
    (fun y hy hlt => fac_step hw hone hbeta hL hfit y hy hlt)
    (by rw [hk]; exact Nat.zero_le _)
    (by rw [hk]
        exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by rw [hF₀], by rw [hF₀]; omega,
          fun _ _ => rfl, by rw [hF₀]; exact hfac⟩)
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (le_of_eq (by ring)), hreg, hlo, hhi, hmem, hfz⟩

/-- The invariant of the power loop after `j` factors. -/
def PowInv (w : ℕ) (x₀ : Data 100) (F₀ L M : ℕ) (j : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ pw → q ≠ k → q ≠ ua → q ≠ ub → q ≠ uc →
      y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * NatMul.alloc L L ∧
    (∀ c < F₀, y.mem c = x₀.mem c) ∧ NatAt w y.mem (y.regs pw) (M ^ j) (y.regs frontier)

/-- One factor of the power. -/
theorem pow_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 100} {F₀ L D M : ℕ}
    (hone : x₀.regs one = 1) (hbeta : x₀.regs beta = radix w)
    (hM : NatAt w x₀.mem (x₀.regs m1) M F₀)
    (hL : ∀ j ≤ D, digitLen w (M ^ j) ≤ L) (hLM : digitLen w M ≤ L)
    (hfit : Fits w (F₀ + D * NatMul.alloc L L))
    (y : Data 100) (hy : PowInv w x₀ F₀ L M (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w powBody y z (NatMul.time L L + 11) ∧
      PowInv w x₀ F₀ L M (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hreg, hlo, hhi, hmem, hpw⟩ := hy
  have yone : y.regs one = 1 := (hreg one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hone
  have ybeta : y.regs beta = radix w := (hreg beta (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hbeta
  have ym1 : y.regs m1 = x₀.regs m1 := hreg m1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Fj, hFj⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ p, y.regs pw = p := ⟨_, rfl⟩
  rw [hFj, hPp] at hpw
  rw [hFj] at hlo hhi
  obtain ⟨A, hA⟩ : ∃ A, NatMul.alloc L L = A := ⟨_, rfl⟩
  rw [hA] at hfit hhi
  have hjD : j + 1 ≤ D := hlt
  have hstep : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hle : (j + 1) * A ≤ D * A := Nat.mul_le_mul_right _ hjD
  have hM' : NatAt w y.mem (x₀.regs m1) M Fj :=
    (hM.mono_mem fun c hc => hmem c hc).mono hlo
  have hA1 : 1 ≤ A := by rw [← hA]; unfold NatMul.alloc; omega
  have hDA : D ≤ D * A := Nat.le_mul_of_pos_right _ hA1
  have f₁ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold powBody
  wram_exec [hPp, ym1]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, huc₂, hN₂, hF₂, hm₂, hreg₂⟩ := mul_exec hw y₁ (A := M ^ j) (B := M)
    (F := Fj) (L := L) (by subst hy₁; wram_simp [hFj]) (by subst hy₁; wram_simp [ybeta])
    (by rw [em₁]; subst hy₁; wram_simp; exact hpw.1)
    (by subst hy₁; wram_simp; exact hpw.2)
    (by rw [em₁]; subst hy₁; wram_simp; exact hM'.1)
    (by subst hy₁; wram_simp; exact hM'.2)
    (hL j (by omega)) hLM (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂e] at hN₂ hF₂
  have hFjF₂ : Fj < F₂ := by have := hN₂.lt; omega
  have y₂one : y₂.regs one = 1 := by
    rw [hreg₂ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [yone]
  have y₂k : y₂.regs k = j := by
    rw [hreg₂ k (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hj]
  wram_exec [huc₂, y₂one, y₂k]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_, ?_, ?_, fun c hc => ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hreg₂ q hq h₁ h₆]
    subst hy₁
    wram_simp
    exact hreg q hq h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp; rw [hF₂e]; omega
  · wram_simp; rw [hF₂e, hA]; omega
  · wram_simp; rw [hm₂ c (by omega), em₁]; exact hmem c hc
  · wram_simp; rw [pow_succ, hF₂e]; exact hN₂

/-- **The power loop.** From `k = 0` and the block `1` at `pw`, the loop leaves at `pw` the block
of `M ^ D` for the block `M` at `m1`. -/
theorem pow_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 100) {F₀ L D M : ℕ}
    (hdd : x₀.regs dd = D) (hone : x₀.regs one = 1) (hbeta : x₀.regs beta = radix w)
    (hk : x₀.regs k = 0) (hF₀ : x₀.regs frontier = F₀)
    (hpw : NatAt w x₀.mem (x₀.regs pw) 1 F₀) (hM : NatAt w x₀.mem (x₀.regs m1) M F₀)
    (hL : ∀ j ≤ D, digitLen w (M ^ j) ≤ L) (hLM : digitLen w M ≤ L)
    (hfit : Fits w (F₀ + D * NatMul.alloc L L)) :
    ∃ z, ExecWithin w powLoop x₀ z (D * (NatMul.time L L + 13) + 2) ∧
      (∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ pw → q ≠ k → q ≠ ua → q ≠ ub →
        q ≠ uc → z.regs q = x₀.regs q) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + D * NatMul.alloc L L ∧
      (∀ c < F₀, z.mem c = x₀.mem c) ∧ NatAt w z.mem (z.regs pw) (M ^ D) (z.regs frontier) := by
  obtain ⟨z, hz, ⟨hreg, hlo, hhi, hmem, hpz⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := dd) (N := D) (body := powBody) (T := NatMul.time L L + 11)
    (fun j y => PowInv w x₀ F₀ L M j y)
    (fun y hy => (hy.1 dd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hdd)
    (fun y hy hlt => pow_step hw hone hbeta hM hL hLM hfit y hy hlt)
    (by rw [hk]; exact Nat.zero_le _)
    (by rw [hk]
        exact ⟨fun _ _ _ _ _ _ _ _ => rfl, by rw [hF₀], by rw [hF₀]; omega,
          fun _ _ => rfl, by rw [hF₀, pow_zero]; exact hpw⟩)
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (le_of_eq (by ring)), hreg, hlo, hhi, hmem, hpz⟩

/-! #### Level F: the sizes of the numbers computed -/

/-- `d! ≤ 2 ^ (d d)`. -/
theorem factorial_le_two_pow (d : ℕ) : d.factorial ≤ 2 ^ (d * d) :=
  (Nat.factorial_le_pow d).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)

/-- **`qMax Q ≤ 2 ^ ((d d + 1) b)`** for entries of `Q` with numerators and denominators at most
`2 ^ b`. -/
theorem qMax_le {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) :
    qMax Q ≤ 2 ^ ((d * d + 1) * b) :=
  Finset.sup_le fun p _ => natAbs_qInt_le hbQ p.1 p.2

/-- `vecMax v ≤ 2 ^ b` for entries at most `2 ^ b`. -/
theorem vecMax_le {d b : ℕ} {v : Fin d → ℤ} (hb : ∀ j, (v j).natAbs ≤ 2 ^ b) :
    vecMax v ≤ 2 ^ b :=
  Finset.sup_le fun j _ => hb j

/-- `max (qMax Q) 1 ^ j ≤ 2 ^ (d (d d + 1) b)` for `j ≤ d`. -/
theorem pow_qMax_le {d b j : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) (hj : j ≤ d) :
    max (qMax Q) 1 ^ j ≤ 2 ^ (d * ((d * d + 1) * b)) :=
  calc max (qMax Q) 1 ^ j ≤ max (qMax Q) 1 ^ d :=
        Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) hj
    _ ≤ (2 ^ ((d * d + 1) * b)) ^ d :=
        Nat.pow_le_pow_left (max_le (qMax_le hbQ) Nat.one_le_two_pow) d
    _ = 2 ^ (d * ((d * d + 1) * b)) := by rw [← pow_mul, Nat.mul_comm]

/-- A product of numbers at most `2 ^ p` and `2 ^ q` is at most `2 ^ (p + q)`. -/
theorem mul_le_two_pow {x y p q : ℕ} (hx : x ≤ 2 ^ p) (hy : y ≤ 2 ^ q) : x * y ≤ 2 ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

/-- **The products of `intBound`** are at most `2 ^ ibBits d b`. -/
theorem prods_le {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {xv : Fin d → ℤ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) :
    d.factorial * max (qMax Q) 1 ^ d ≤ 2 ^ ibBits d b ∧
      d.factorial * max (qMax Q) 1 ^ d * qMax Q ≤ 2 ^ ibBits d b ∧
      d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv ≤ 2 ^ ibBits d b ∧
      d * (d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv) ≤ 2 ^ ibBits d b := by
  have h₁ := mul_le_two_pow (factorial_le_two_pow d) (pow_qMax_le hbQ (le_refl d))
  have h₂ := mul_le_two_pow h₁ (qMax_le hbQ)
  have h₃ := mul_le_two_pow h₂ (vecMax_le (b := b) hbx)
  have h₄ := mul_le_two_pow (Nat.lt_two_pow_self (n := d)).le h₃
  have e : (d + 1) * ((d * d + 1) * b) = d * ((d * d + 1) * b) + (d * d + 1) * b := by ring
  have mono : ∀ {x p : ℕ}, x ≤ 2 ^ p → p ≤ ibBits d b → x ≤ 2 ^ ibBits d b := fun hx hp =>
    hx.trans (Nat.pow_le_pow_right (by norm_num) hp)
  refine ⟨mono h₁ ?_, mono h₂ ?_, mono h₃ ?_, mono h₄ ?_⟩ <;> unfold ibBits <;> omega

/-- **`intBound Q x y ≤ 2 ^ ibBits d b`**. -/
theorem intBound_le {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {xv yv : Fin d → ℤ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b) :
    intBound Q xv yv ≤ 2 ^ ibBits d b :=
  max_le ((vecMax_le hby).trans (Nat.pow_le_pow_right (by norm_num) (by unfold ibBits; omega)))
    (prods_le hbQ hbx).2.2.2

/-- **The number of lifting steps** of `vecTransporter` is at most `ibBits d b + 2`. -/
theorem steps_intBound_le {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {xv yv : Fin d → ℤ}
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b) :
    steps (intBound Q xv yv) ≤ ibBits d b + 2 := by
  have h := intBound_le hbQ hbx hby
  have h2 : Nat.size (intBound Q xv yv) ≤ ibBits d b + 1 := by
    rw [Nat.size_le]
    calc intBound Q xv yv ≤ 2 ^ ibBits d b := h
      _ < 2 ^ (ibBits d b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold steps
  omega

/-- The bit bound of the entries of `Q`-isometries. -/
def isoBits (d b : ℕ) : ℕ := d * d + (d + 1) * ((d * d + 1) * b)

/-- **Entries of `Q`-isometries** (Eq. (20) with `entryBound_le_of_int` for `qInt Q`): at most
`2 ^ isoBits d b` for a positive definite `Q` whose entries have numerators and denominators at
most `2 ^ b`. -/
theorem natAbs_entry_le_of_isQIsometry {d b : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) (r c : Fin d) : (g.1 r c).natAbs ≤ 2 ^ isoBits d b := by
  refine (natAbs_entry_le_entryBound hQ hg r c).trans
    ((entryBound_le_of_int hQ (qDen_pos Q) (qInt_cast Q) (abs_qInt_le Q) r c).trans ?_)
  have h₁ := mul_le_two_pow (factorial_le_two_pow d) (pow_qMax_le hbQ (le_refl d))
  have h₂ := mul_le_two_pow h₁ (qMax_le hbQ)
  refine h₂.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have e : (d + 1) * ((d * d + 1) * b) = d * ((d * d + 1) * b) + (d * d + 1) * b := by ring
  unfold isoBits
  omega

/-! #### Selection -/

/-- `dst ← s₁` if `t = 0`, and `dst ← s₂` otherwise. -/
def selCode (dst s₁ s₂ : Fin 100) : Code .standard 100 :=
  ram[ if t = zero then [ dst ← s₁ ] else [ dst ← s₂ ] ]

/-- The selection. -/
theorem sel_exec {w : ℕ} (y : Data 100) (dst s₁ s₂ : Fin 100) (hz : y.regs zero = 0) :
    ∃ z, ExecWithin w (selCode dst s₁ s₂) y z 3 ∧
      z = y.set dst (if y.regs t = 0 then y.regs s₁ else y.regs s₂) := by
  unfold selCode
  by_cases h : y.regs t = 0
  · wram_exec [h, hz]
    rw [ite_eq_left h]
  · wram_exec [h, hz]
    rw [ite_eq_right h]

/-- A number at most `2 ^ ibBits d b` has at most `digBound d b` digits. -/
theorem digitLen_le_digBound {w d b N : ℕ} (hw : 2 ≤ w) (h : N ≤ 2 ^ ibBits d b) :
    digitLen w N ≤ digBound d b :=
  digitLen_le_of_le_two_pow hw h

/-- Monotonicity of the bound in the exponent. -/
theorem le_two_pow_ibBits {d b N p : ℕ} (h : N ≤ 2 ^ p) (hp : p ≤ ibBits d b) :
    N ≤ 2 ^ ibBits d b :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hp)

/-! #### Phase C: `max (qMax Q) 1`, `d!` and `max (qMax Q) 1 ^ d` -/

/-- **Phase C**: the block `1`, `m1 ← max (qMax Q) 1` (by pointer), the factorial loop and the
power loop. -/
def phC : Code .standard 100 := ram[
  ob ← frontier; *ob ← one; t ← ob + one; *t ← one; frontier ← ob + two;
  ua ← qm; ub ← ob; ⟪cmpCode⟫; ⟪selCode m1 ob qm⟫;
  fac ← ob; k ← #0; ⟪facLoop⟫;
  pw ← ob; k ← #0; ⟪powLoop⟫ ]

/-- The registers written by phase C. -/
def phCRegs : List (Fin 100) := [ob, t, frontier, ua, ub, uc, m1, fac, k, pw]

set_option maxHeartbeats 4000000 in
/-- Phase C. -/
theorem phC_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {d b F P X Y : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ}
    (hFx : Fx w P X Y d y) (hF : y.regs frontier = F)
    (hqm : NatAt w y.mem (y.regs qm) (qMax Q) F)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hfit : Fits w (F + 2 + d * (NatOfWord.alloc (digBound d b) +
      NatMul.alloc (digBound d b) (digBound d b)) +
      d * NatMul.alloc (digBound d b) (digBound d b))) :
    ∃ z, ExecWithin w phC y z (NatCmp.time (digBound d b) (digBound d b) +
        d * (NatOfWord.time (digBound d b) + NatMul.time (digBound d b) (digBound d b) + 21) +
        d * (NatMul.time (digBound d b) (digBound d b) + 13) + 30) ∧
      (∀ q : Fin 100, 64 ≤ q.val → q ∉ phCRegs → z.regs q = y.regs q) ∧
      F + 2 ≤ z.regs frontier ∧
      z.regs frontier ≤ F + 2 + d * (NatOfWord.alloc (digBound d b) +
        NatMul.alloc (digBound d b) (digBound d b)) +
        d * NatMul.alloc (digBound d b) (digBound d b) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      NatAt w z.mem (z.regs fac) d.factorial (z.regs frontier) ∧
      NatAt w z.mem (z.regs pw) (max (qMax Q) 1 ^ d) (z.regs frontier) := by
  obtain ⟨hP, hX, hY, hbeta, hhalf, hdd, hone, hzero, htwo⟩ := hFx
  -- digit bounds
  have hLq : digitLen w (qMax Q) ≤ digBound d b :=
    digitLen_le_digBound hw (le_two_pow_ibBits (qMax_le hbQ) (qBits_le_ibBits d b))
  have hL1 : digitLen w 1 ≤ digBound d b := by
    rw [digitLen_one_of_two_le hw]; unfold digBound; omega
  have hLM : digitLen w (max (qMax Q) 1) ≤ digBound d b := by
    rcases le_total (qMax Q) 1 with h | h
    · rw [max_eq_right h]; exact hL1
    · rw [max_eq_left h]; exact hLq
  have hLfac : ∀ j ≤ d, digitLen w j.factorial ≤ digBound d b ∧ digitLen w j ≤ digBound d b :=
    fun j hj => ⟨digitLen_le_digBound hw (le_two_pow_ibBits
        ((Nat.factorial_le hj).trans (factorial_le_two_pow d)) (by unfold ibBits; omega)),
      digitLen_le_digBound hw (le_two_pow_ibBits (hj.trans (Nat.lt_two_pow_self (n := d)).le)
        (by unfold ibBits; omega))⟩
  have hLpow : ∀ j ≤ d, digitLen w (max (qMax Q) 1 ^ j) ≤ digBound d b := fun j hj =>
    digitLen_le_digBound hw (le_two_pow_ibBits (pow_qMax_le hbQ hj) (by
      have e : (d + 1) * ((d * d + 1) * b) = d * ((d * d + 1) * b) + (d * d + 1) * b := by ring
      unfold ibBits; omega))
  obtain ⟨L, hL⟩ : ∃ L, digBound d b = L := ⟨_, rfl⟩
  rw [hL] at hfit hLq hL1 hLM hLfac hLpow ⊢
  obtain ⟨QM, hQM⟩ : ∃ p, y.regs qm = p := ⟨_, rfl⟩
  rw [hQM] at hqm
  have hqmE := hqm.2
  unfold blockEnd at hqmE
  have fF2 : Fits w (F + 2) := hfit.of_le (by omega)
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold phC
  wram_exec [hF, hone, htwo, hQM]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update (Function.update y.mem F 1) (F + 1) 1 := by
    subst hy₁; rfl
  have hlow₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hob : NatAt w y₁.mem F 1 (F + 2) := by
    refine ⟨holds_one_of hw ?_ ?_, by unfold blockEnd; rw [digitLen_one_of_two_le hw]⟩
    · rw [em₁, Function.update_of_ne (by omega), Function.update_self]
    · rw [em₁, Function.update_self]
  have hqm₁ : NatAt w y₁.mem QM (qMax Q) F := hqm.mono_mem hlow₁
  have y₁ua : y₁.regs ua = QM := by subst hy₁; wram_simp [hQM]
  have y₁ub : y₁.regs ub = F := by subst hy₁; wram_simp [hF]
  obtain ⟨y₂, hy₂, ht₂, hm₂, hreg₂⟩ := cmp_exec hw y₁ (A := qMax Q) (B := 1) (L := L)
    (by rw [y₁ua]; exact hqm₁.1) (by rw [y₁ub]; exact hob.1)
    (by rw [y₁ua]; exact hfit.of_le (by unfold blockEnd; omega))
    (by rw [y₁ub]; exact hfit.of_le (by
      unfold blockEnd; rw [digitLen_one_of_two_le hw]; omega)) hLq hL1
  refine WP.of_execWithin hy₂ ?_
  have r₂ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phCRegs → y₂.regs q = y.regs q := by
    intro q hq hS
    simp only [phCRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS
    rw [hreg₂ q hq b₂]
    subst hy₁
    wram_simp
  have y₂zero : y₂.regs zero = 0 := (r₂ zero (by decide) (by decide)).trans hzero
  have y₂ob : y₂.regs ob = F := by rw [hreg₂ ob (by decide) (by decide)]; subst hy₁; wram_simp [hF]
  have y₂qm : y₂.regs qm = QM := (r₂ qm (by decide) (by decide)).trans hQM
  have em₂ : y₂.mem = y₁.mem := hm₂
  obtain ⟨y₃, hy₃, hy₃e⟩ := sel_exec (w := w) y₂ m1 ob qm y₂zero
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  have em₃ : y₃.mem = y₁.mem := by rw [hy₃e]; exact em₂
  have hM1 : NatAt w y₃.mem (y₃.regs m1) (max (qMax Q) 1) (F + 2) := by
    rw [em₃, hy₃e, Data.set_regs_self, ht₂, y₂ob, y₂qm]
    by_cases h0 : qMax Q < 1
    · rw [ite_eq_left h0, ite_eq_left rfl, max_eq_right h0.le]; exact hob
    · rw [ite_eq_right h0, max_eq_left (not_lt.1 h0)]
      have hne : (if qMax Q = 1 then 1 else 2) ≠ 0 := by split <;> omega
      rw [ite_eq_right hne]
      exact hqm₁.mono (by omega)
  have r₃ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phCRegs → y₃.regs q = y.regs q := by
    intro q hq hS
    have n₁ : q ≠ m1 := fun h => hS (by rw [h]; simp [phCRegs])
    rw [hy₃e, Data.set_regs_of_ne n₁]
    exact r₂ q hq hS
  have y₃ob : y₃.regs ob = F := by
    rw [hy₃e, Data.set_regs_of_ne (by decide)]; exact y₂ob
  have y₃dd : y₃.regs dd = d := (r₃ dd (by decide) (by decide)).trans hdd
  have y₃one : y₃.regs one = 1 := (r₃ one (by decide) (by decide)).trans hone
  have y₃beta : y₃.regs beta = radix w := (r₃ beta (by decide) (by decide)).trans hbeta
  have y₃fr : y₃.regs frontier = F + 2 := by
    rw [hy₃e, Data.set_regs_of_ne (by decide), hreg₂ frontier (by decide) (by decide)]
    subst hy₁; wram_simp [hF]
  wram_exec [y₃ob]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₁.mem := by subst hy₄; exact em₃
  obtain ⟨z₄, hz₄, hreg₄, hlo₄, hhi₄, hm₄, hfac₄⟩ := fac_exec hw y₄ (F₀ := F + 2) (L := L)
    (D := d) (by subst hy₄; wram_simp [y₃dd]) (by subst hy₄; wram_simp [y₃one])
    (by subst hy₄; wram_simp [y₃beta]) (by subst hy₄; wram_simp)
    (by subst hy₄; wram_simp [y₃fr])
    (by rw [show y₄.regs fac = F by subst hy₄; wram_simp, em₄]; exact hob) hLfac
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ F', z₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hlo₄ hhi₄ hfac₄
  have r₄ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phCRegs → z₄.regs q = y.regs q := by
    intro q hq hS
    simp only [phCRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS
    rw [hreg₄ q hq b₃ b₈ b₉ b₂ b₄ b₅ b₆]
    subst hy₄
    wram_simp
    exact r₃ q hq (by simp [phCRegs]; exact ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩)
  have z₄ob : z₄.regs ob = F := by
    rw [hreg₄ ob (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    subst hy₄; wram_simp [y₃ob]
  have z₄m1 : z₄.regs m1 = y₃.regs m1 := by
    rw [hreg₄ m1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    subst hy₄; wram_simp
  have z₄fac : z₄.regs fac = z₄.regs fac := rfl
  have z₄dd : z₄.regs dd = d := (r₄ dd (by decide) (by decide)).trans hdd
  have z₄one : z₄.regs one = 1 := (r₄ one (by decide) (by decide)).trans hone
  have z₄beta : z₄.regs beta = radix w := (r₄ beta (by decide) (by decide)).trans hbeta
  have hm₄' : ∀ c < F + 2, z₄.mem c = y₁.mem c := fun c hc => by rw [hm₄ c hc, em₄]
  wram_exec [z₄ob]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = z₄.mem := by subst hy₅; rfl
  obtain ⟨z₅, hz₅, hreg₅, hlo₅, hhi₅, hm₅, hpw₅⟩ := pow_exec hw y₅ (F₀ := F₄) (L := L) (D := d)
    (M := max (qMax Q) 1) (by subst hy₅; wram_simp [z₄dd]) (by subst hy₅; wram_simp [z₄one])
    (by subst hy₅; wram_simp [z₄beta]) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp [hF₄])
    (by rw [show y₅.regs pw = F by subst hy₅; wram_simp, em₅]
        exact (hob.mono_mem fun c hc => hm₄' c hc).mono (by omega))
    (by rw [show y₅.regs m1 = y₃.regs m1 by subst hy₅; wram_simp [z₄m1], em₅]
        exact (hM1.mono_mem fun c hc => by rw [hm₄' c hc, em₃]).mono (by omega))
    hLpow hLM (hfit.of_le (by omega))
  refine WP.of_execWithin hz₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ F', z₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅] at hlo₅ hhi₅ hpw₅
  have z₅fac : z₅.regs fac = z₄.regs fac := by
    rw [hreg₅ fac (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    subst hy₅; wram_simp
  refine ⟨by omega, fun q hq hS => ?_, by rw [hF₅]; omega, by rw [hF₅]; omega,
    fun c hc => ?_, ?_, by rw [hF₅]; exact hpw₅⟩
  · simp only [phCRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := hS
    rw [hreg₅ q hq b₃ b₁₀ b₉ b₄ b₅ b₆]
    subst hy₅
    wram_simp
    exact r₄ q hq (by simp [phCRegs]; exact ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩)
  · rw [hm₅ c (by omega), em₅, hm₄' c (by omega), hlow₁ c hc]
  · rw [z₅fac, hF₅]
    exact (hfac₄.mono_mem fun c hc => by rw [hm₅ c hc, em₅]).mono hlo₅

/-! #### Phase D: the products, `intBound Q x y` and the number of steps -/

/-- **Phase D**: `d! · max(qMax, 1)^d · qMax · vecMax x`, the block of `d` and the product with it
(`mulCode`, `owCode`), the maximum with `vecMax y` (`cmpCode`, `selCode`, by pointer), and
`steps B = Nat.size B + 1` (`NatBitLen`). -/
def phD : Code .standard 100 := ram[
  ua ← fac; ub ← pw; ⟪mulCode⟫; pr ← uc;
  ua ← pr; ub ← qm; ⟪mulCode⟫; pr ← uc;
  ua ← pr; ub ← xm; ⟪mulCode⟫; pr ← uc;
  ua ← dd; ⟪owCode⟫; db ← uc;
  ua ← db; ub ← pr; ⟪mulCode⟫; pr ← uc;
  ua ← ym; ub ← pr; ⟪cmpCode⟫; ⟪selCode cur pr ym⟫;
  bPa ← cur; bHalf ← half; ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  t ← bOut; nst ← t + one ]

/-- The registers written by phase D. -/
def phDRegs : List (Fin 100) := [ua, ub, uc, pr, db, t, cur, nst, frontier]

/-- The bit length of `NatBitLen` is `Nat.size`. -/
theorem bitLen_eq_size (A : ℕ) : (if A = 0 then 0 else Nat.log 2 A + 1) = Nat.size A := by
  split
  · next h => subst h; rfl
  · next h => exact (size_eq_log_add_one h).symm

set_option maxHeartbeats 4000000 in
/-- Phase D. -/
theorem phD_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 100) {d b F P X Y : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {xv yv : Fin d → ℤ}
    (hFx : Fx w P X Y d y) (hF : y.regs frontier = F)
    (hfac : NatAt w y.mem (y.regs fac) d.factorial F)
    (hpw : NatAt w y.mem (y.regs pw) (max (qMax Q) 1 ^ d) F)
    (hqm : NatAt w y.mem (y.regs qm) (qMax Q) F)
    (hxm : NatAt w y.mem (y.regs xm) (vecMax xv) F)
    (hym : NatAt w y.mem (y.regs ym) (vecMax yv) F)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hfd : Fits w d)
    (hfit : Fits w (F + 4 * NatMul.alloc (digBound d b) (digBound d b) +
      NatOfWord.alloc (digBound d b) + digBound d b + 2)) :
    ∃ z, ExecWithin w phD y z (4 * NatMul.time (digBound d b) (digBound d b) +
        NatOfWord.time (digBound d b) + NatCmp.time (digBound d b) (digBound d b) +
        NatBitLen.time (digBound d b) + 60) ∧
      z.regs nst = steps (intBound Q xv yv) ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + 4 * NatMul.alloc (digBound d b) (digBound d b) +
        NatOfWord.alloc (digBound d b) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z.regs q = y.regs q) := by
  obtain ⟨hP, hX, hY, hbeta, hhalf, hdd, hone, hzero, htwo⟩ := hFx
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := prods_le hbQ hbx
  have e : (d + 1) * ((d * d + 1) * b) = d * ((d * d + 1) * b) + (d * d + 1) * b := by ring
  have hLfac := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (factorial_le_two_pow d) (by unfold ibBits; omega))
  have hLpw := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (pow_qMax_le hbQ (le_refl d)) (by unfold ibBits; omega))
  have hLq := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (qMax_le hbQ) (qBits_le_ibBits d b))
  have hLx := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (vecMax_le (b := b) hbx) (by unfold ibBits; omega))
  have hLy := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (vecMax_le (b := b) hby) (by unfold ibBits; omega))
  have hLd := digitLen_le_digBound (w := w) (d := d) (b := b) hw
    (le_two_pow_ibBits (Nat.lt_two_pow_self (n := d)).le (by unfold ibBits; omega))
  have hL₁ := digitLen_le_digBound (w := w) (d := d) (b := b) hw hp₁
  have hL₂ := digitLen_le_digBound (w := w) (d := d) (b := b) hw hp₂
  have hL₃ := digitLen_le_digBound (w := w) (d := d) (b := b) hw hp₃
  have hL₄ := digitLen_le_digBound (w := w) (d := d) (b := b) hw hp₄
  have hBv : intBound Q xv yv ≤ 2 ^ ibBits d b := intBound_le hbQ hbx hby
  have hlogB : Nat.log 2 (intBound Q xv yv) + 1 ≤ digBound d b := by
    have := log_le_of_le_two_pow hBv; unfold digBound; omega
  obtain ⟨L, hL⟩ : ∃ L, digBound d b = L := ⟨_, rfl⟩
  rw [hL] at hfit hLfac hLpw hLq hLx hLy hLd hL₁ hL₂ hL₃ hL₄ hlogB ⊢
  obtain ⟨Am, hAm⟩ : ∃ A, NatMul.alloc L L = A := ⟨_, rfl⟩
  obtain ⟨Ao, hAo⟩ : ∃ A, NatOfWord.alloc L = A := ⟨_, rfl⟩
  rw [hAm, hAo] at hfit ⊢
  obtain ⟨PF, hPF⟩ : ∃ p, y.regs fac = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, y.regs pw = p := ⟨_, rfl⟩
  obtain ⟨QM, hQM⟩ : ∃ p, y.regs qm = p := ⟨_, rfl⟩
  obtain ⟨XM, hXM⟩ : ∃ p, y.regs xm = p := ⟨_, rfl⟩
  obtain ⟨YM, hYM⟩ : ∃ p, y.regs ym = p := ⟨_, rfl⟩
  rw [hPF] at hfac
  rw [hPW] at hpw
  rw [hQM] at hqm
  rw [hXM] at hxm
  rw [hYM] at hym
  -- the registers kept by phase D
  have keep : ∀ (z : Data 100) (v : ℕ) (r : Fin 100), r ∈ phDRegs →
      (∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z.regs q = y.regs q) →
      ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → (z.set r v).regs q = y.regs q := by
    intro z v r hr hz q hq hS
    have hne : q ≠ r := fun h => hS (h ▸ hr)
    rw [Data.set_regs_of_ne hne]
    exact hz q hq hS
  have keepU : ∀ (z z' : Data 100),
      (∀ q : Fin 100, 64 ≤ q.val → q ≠ frontier → q ≠ uc → z'.regs q = z.regs q) →
      (∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z.regs q = y.regs q) →
      ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z'.regs q = y.regs q := by
    intro z z' h hz q hq hS
    have n₁ : q ≠ frontier := fun h => hS (by rw [h]; simp [phDRegs])
    have n₂ : q ≠ uc := fun h => hS (by rw [h]; simp [phDRegs])
    rw [h q hq n₁ n₂]
    exact hz q hq hS
  have keepT : ∀ (z z' : Data 100),
      (∀ q : Fin 100, 64 ≤ q.val → q ≠ t → z'.regs q = z.regs q) →
      (∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z.regs q = y.regs q) →
      ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → z'.regs q = y.regs q := by
    intro z z' h hz q hq hS
    have n₁ : q ≠ t := fun h => hS (by rw [h]; simp [phDRegs])
    rw [h q hq n₁]
    exact hz q hq hS
  have r₀ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y.regs q = y.regs q := fun _ _ _ => rfl
  unfold phD
  -- the first product: `d! · max(qMax, 1)^d`
  wram_exec [hPF, hPW]
  refine WP.name fun y₁ hy₁ => ?_
  have r₁ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₁.regs q = y.regs q := by
    rw [hy₁]; exact keep _ _ ub (by simp [phDRegs]) (keep _ _ ua (by simp [phDRegs]) r₀)
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, huc₂, hN₂, hF₂, hm₂, hreg₂⟩ := mul_exec hw y₁ (A := d.factorial)
    (B := max (qMax Q) 1 ^ d) (F := F) (L := L) (by subst hy₁; wram_simp [hF])
    ((r₁ beta (by decide) (by decide)).trans hbeta)
    (by rw [show y₁.regs ua = PF by subst hy₁; wram_simp, em₁]; exact hfac.1)
    (by rw [show y₁.regs ua = PF by subst hy₁; wram_simp]; exact hfac.2)
    (by rw [show y₁.regs ub = PW by subst hy₁; wram_simp, em₁]; exact hpw.1)
    (by rw [show y₁.regs ub = PW by subst hy₁; wram_simp]; exact hpw.2)
    hLfac hLpw (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hN₂ hF₂
  have hFF₂ : F < F₂ := by have := hN₂.lt; omega
  have r₂ := keepU y₁ y₂ hreg₂ r₁
  have hm₂' : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have y₂qm : y₂.regs qm = QM := (r₂ qm (by decide) (by decide)).trans hQM
  -- the second product: `· qMax Q`
  wram_exec [huc₂, y₂qm]
  refine WP.name fun y₃ hy₃ => ?_
  have r₃ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₃.regs q = y.regs q := by
    rw [hy₃]
    exact keep _ _ ub (by simp [phDRegs]) (keep _ _ ua (by simp [phDRegs])
      (keep _ _ pr (by simp [phDRegs]) r₂))
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, huc₄, hN₄, hF₄, hm₄, hreg₄⟩ := mul_exec hw y₃
    (A := d.factorial * max (qMax Q) 1 ^ d) (B := qMax Q) (F := F₂) (L := L)
    (by subst hy₃; wram_simp [hF₂e]) ((r₃ beta (by decide) (by decide)).trans hbeta)
    (by rw [show y₃.regs ua = F by subst hy₃; wram_simp, em₃]; exact hN₂.1)
    (by rw [show y₃.regs ua = F by subst hy₃; wram_simp]; exact hN₂.2)
    (by rw [show y₃.regs ub = QM by subst hy₃; wram_simp, em₃]
        exact (hqm.mono_mem hm₂').1)
    (by rw [show y₃.regs ub = QM by subst hy₃; wram_simp]; have := hqm.2; omega)
    hL₁ hLq (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄e] at hN₄ hF₄
  have hF₂F₄ : F₂ < F₄ := by have := hN₄.lt; omega
  have r₄ := keepU y₃ y₄ hreg₄ r₃
  have hm₄' : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by
    rw [hm₄ c (by omega), em₃, hm₂' c hc]
  have y₄xm : y₄.regs xm = XM := (r₄ xm (by decide) (by decide)).trans hXM
  -- the third product: `· vecMax x`
  wram_exec [huc₄, y₄xm]
  refine WP.name fun y₅ hy₅ => ?_
  have r₅ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₅.regs q = y.regs q := by
    rw [hy₅]
    exact keep _ _ ub (by simp [phDRegs]) (keep _ _ ua (by simp [phDRegs])
      (keep _ _ pr (by simp [phDRegs]) r₄))
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, huc₆, hN₆, hF₆, hm₆, hreg₆⟩ := mul_exec hw y₅
    (A := d.factorial * max (qMax Q) 1 ^ d * qMax Q) (B := vecMax xv) (F := F₄) (L := L)
    (by subst hy₅; wram_simp [hF₄e]) ((r₅ beta (by decide) (by decide)).trans hbeta)
    (by rw [show y₅.regs ua = F₂ by subst hy₅; wram_simp, em₅]; exact hN₄.1)
    (by rw [show y₅.regs ua = F₂ by subst hy₅; wram_simp]; exact hN₄.2)
    (by rw [show y₅.regs ub = XM by subst hy₅; wram_simp, em₅]
        exact (hxm.mono_mem hm₄').1)
    (by rw [show y₅.regs ub = XM by subst hy₅; wram_simp]; have := hxm.2; omega)
    hL₂ hLx (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₆e] at hN₆ hF₆
  have hF₄F₆ : F₄ < F₆ := by have := hN₆.lt; omega
  have r₆ := keepU y₅ y₆ hreg₆ r₅
  have em₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hm₆ c hc, em₅]
  have y₆dd : y₆.regs dd = d := (r₆ dd (by decide) (by decide)).trans hdd
  -- the block of `d`
  wram_exec [huc₆, y₆dd]
  refine WP.name fun y₇ hy₇ => ?_
  have r₇ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₇.regs q = y.regs q := by
    rw [hy₇]
    exact keep _ _ ua (by simp [phDRegs]) (keep _ _ pr (by simp [phDRegs]) r₆)
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  obtain ⟨y₈, hy₈, huc₈, hN₈, hF₈, hm₈, hreg₈⟩ := ow_exec hw y₇ (v := d) (F := F₆) (L := L)
    (by subst hy₇; wram_simp [y₆dd]) (by subst hy₇; wram_simp [hF₆e])
    ((r₇ beta (by decide) (by decide)).trans hbeta) hfd hLd (hfit.of_le (by omega))
  refine WP.of_execWithin hy₈ ?_
  obtain ⟨F₈, hF₈e⟩ : ∃ F', y₈.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₈e] at hN₈ hF₈
  have hF₆F₈ : F₆ < F₈ := by have := hN₈.lt; omega
  have r₈ := keepU y₇ y₈ hreg₈ r₇
  have em₈ : ∀ c < F₆, y₈.mem c = y₆.mem c := fun c hc => by rw [hm₈ c hc, em₇]
  have y₈pr : y₈.regs pr = F₄ := by
    rw [hreg₈ pr (by decide) (by decide) (by decide)]; subst hy₇; wram_simp [huc₆]
  -- the fourth product: `d · …`
  wram_exec [huc₈, y₈pr]
  refine WP.name fun y₉ hy₉ => ?_
  have r₉ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₉.regs q = y.regs q := by
    rw [hy₉]
    exact keep _ _ ub (by simp [phDRegs]) (keep _ _ ua (by simp [phDRegs])
      (keep _ _ db (by simp [phDRegs]) r₈))
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hP3 : NatAt w y₈.mem F₄ (d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv) F₈ :=
    (hN₆.mono_mem fun c hc => em₈ c hc).mono (by omega)
  obtain ⟨y₁₀, hy₁₀, huc₁₀, hN₁₀, hF₁₀, hm₁₀, hreg₁₀⟩ := mul_exec hw y₉ (A := d)
    (B := d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv) (F := F₈) (L := L)
    (by subst hy₉; wram_simp [hF₈e]) ((r₉ beta (by decide) (by decide)).trans hbeta)
    (by rw [show y₉.regs ua = F₆ by subst hy₉; wram_simp, em₉]; exact hN₈.1)
    (by rw [show y₉.regs ua = F₆ by subst hy₉; wram_simp]; exact hN₈.2)
    (by rw [show y₉.regs ub = F₄ by subst hy₉; wram_simp, em₉]; exact hP3.1)
    (by rw [show y₉.regs ub = F₄ by subst hy₉; wram_simp]; exact hP3.2)
    hLd hL₃ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₀ ?_
  obtain ⟨F₁₀, hF₁₀e⟩ : ∃ F', y₁₀.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁₀e] at hN₁₀ hF₁₀
  have hF₈F₁₀ : F₈ < F₁₀ := by have := hN₁₀.lt; omega
  have r₁₀ := keepU y₉ y₁₀ hreg₁₀ r₉
  have em₁₀ : ∀ c < F₈, y₁₀.mem c = y₈.mem c := fun c hc => by rw [hm₁₀ c hc, em₉]
  have y₁₀ym : y₁₀.regs ym = YM := (r₁₀ ym (by decide) (by decide)).trans hYM
  -- the maximum with `vecMax y`
  wram_exec [huc₁₀, y₁₀ym]
  refine WP.name fun y₁₁ hy₁₁ => ?_
  have r₁₁ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₁₁.regs q = y.regs q := by
    rw [hy₁₁]
    exact keep _ _ ub (by simp [phDRegs]) (keep _ _ ua (by simp [phDRegs])
      (keep _ _ pr (by simp [phDRegs]) r₁₀))
  have em₁₁ : y₁₁.mem = y₁₀.mem := by subst hy₁₁; rfl
  have hm₁₀F : ∀ c < F, y₁₀.mem c = y.mem c := fun c hc => by
    rw [em₁₀ c (by omega), em₈ c (by omega), em₆ c (by omega), hm₄' c hc]
  have hYv : NatAt w y₁₀.mem YM (vecMax yv) F₁₀ := (hym.mono_mem hm₁₀F).mono (by omega)
  obtain ⟨y₁₂, hy₁₂, ht₁₂, hm₁₂, hreg₁₂⟩ := cmp_exec hw y₁₁ (A := vecMax yv)
    (B := d * (d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv)) (L := L)
    (by rw [show y₁₁.regs ua = YM by subst hy₁₁; wram_simp, em₁₁]; exact hYv.1)
    (by rw [show y₁₁.regs ub = F₈ by subst hy₁₁; wram_simp, em₁₁]; exact hN₁₀.1)
    (by rw [show y₁₁.regs ua = YM by subst hy₁₁; wram_simp]
        exact hfit.of_le (by have := hYv.2; omega))
    (by rw [show y₁₁.regs ub = F₈ by subst hy₁₁; wram_simp]
        exact hfit.of_le (by have := hN₁₀.2; omega))
    hLy hL₄
  refine WP.of_execWithin hy₁₂ ?_
  have r₁₂ := keepT y₁₁ y₁₂ hreg₁₂ r₁₁
  have y₁₂zero : y₁₂.regs zero = 0 := (r₁₂ zero (by decide) (by decide)).trans hzero
  obtain ⟨y₁₃, hy₁₃, hy₁₃e⟩ := sel_exec (w := w) y₁₂ cur pr ym y₁₂zero
  refine WP.seq (WP.of_execWithin hy₁₃ ?_)
  have em₁₃ : y₁₃.mem = y₁₀.mem := by rw [hy₁₃e]; show y₁₂.mem = _; rw [hm₁₂, em₁₁]
  set P4 := d * (d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax xv) with hP4
  have y₁₂pr : y₁₂.regs pr = F₈ := by
    rw [hreg₁₂ pr (by decide) (by decide)]; subst hy₁₁; wram_simp
  have y₁₂ym : y₁₂.regs ym = YM := (r₁₂ ym (by decide) (by decide)).trans hYM
  have hBv : NatAt w y₁₃.mem (y₁₃.regs cur) (intBound Q xv yv) F₁₀ := by
    rw [em₁₃, hy₁₃e, Data.set_regs_self, ht₁₂, y₁₂pr, y₁₂ym]
    show NatAt w y₁₀.mem _ (max (vecMax yv) P4) F₁₀
    by_cases hYP : vecMax yv < P4
    · rw [ite_eq_left hYP, ite_eq_left rfl, max_eq_right hYP.le]; exact hN₁₀
    · rw [ite_eq_right hYP, max_eq_left (not_lt.1 hYP)]
      have hne : (if vecMax yv = P4 then 1 else 2) ≠ 0 := by split <;> omega
      rw [ite_eq_right hne]
      exact hYv
  have r₁₃ : ∀ q : Fin 100, 64 ≤ q.val → q ∉ phDRegs → y₁₃.regs q = y.regs q := by
    rw [hy₁₃e]; exact keep _ _ cur (by simp [phDRegs]) r₁₂
  have y₁₃half : y₁₃.regs half = w / 2 := (r₁₃ half (by decide) (by decide)).trans hhalf
  obtain ⟨PB, hPB⟩ : ∃ p, y₁₃.regs cur = p := ⟨_, rfl⟩
  rw [hPB] at hBv
  have hfB : Fits w (blockEnd w PB (intBound Q xv yv)) := hfit.of_le (by have := hBv.2; omega)
  have hfL : Fits w (Nat.log 2 (intBound Q xv yv) + 1) := hfit.of_le (by omega)
  have htmB : NatBitLen.time (Nat.log 2 (intBound Q xv yv) + 1) ≤ NatBitLen.time L := by
    unfold NatBitLen.time; omega
  -- the bit length
  wram_exec [hPB, y₁₃half]
  refine WP.name fun y₁₄ hy₁₄ => ?_
  have em₁₄ : y₁₄.mem = y₁₃.mem := by subst hy₁₄; rfl
  wram_call (NatBitLen.exec hw (y₁₄.comap (natBank (k := 9) (n := 100) (by norm_num)))
      (A := intBound Q xv yv)
      (by show y₁₄.regs bHalf = w / 2; subst hy₁₄; wram_simp [y₁₃half])
      (by show Holds w y₁₄.mem (y₁₄.regs bPa) (intBound Q xv yv); rw [em₁₄]; subst hy₁₄
          wram_simp; exact hBv.1)
      (by show Fits w (blockEnd w (y₁₄.regs bPa) (intBound Q xv yv)); subst hy₁₄; wram_simp
          exact hfB)
      hfL)
    renamed (natBank_injective _) with y₁₅ ⟨⟨hout₁₅, hm₁₅, -, -⟩, hframe₁₅⟩
  replace hout₁₅ : y₁₅.regs bOut = Nat.size (intBound Q xv yv) := by
    rw [← bitLen_eq_size]; exact hout₁₅
  have g₁₅ : ∀ q : Fin 100, 9 ≤ q.val → y₁₅.regs q = y₁₄.regs q := fun q hq =>
    hframe₁₅ q (natBank_ne _ hq)
  have hsz : Nat.size (intBound Q xv yv) ≤ L := by
    have := Nat.size_le_log_two_add_one (intBound Q xv yv); omega
  have hfs : Fits w (Nat.size (intBound Q xv yv) + 1) := hfit.of_le (by omega)
  have y₁₅one : y₁₅.regs one = 1 := by
    rw [g₁₅ one (by decide)]; subst hy₁₄; wram_simp
    exact (r₁₃ one (by decide) (by decide)).trans hone
  wram_exec [hout₁₅, y₁₅one]
  refine ⟨by wram_simp; rfl, ?_, ?_, fun c hc => ?_, fun q hq hS => ?_⟩
  · wram_simp
    rw [g₁₅ frontier (by decide)]; subst hy₁₄; wram_simp
    rw [hy₁₃e, Data.set_regs_of_ne (by decide), hreg₁₂ frontier (by decide) (by decide)]
    subst hy₁₁; wram_simp [hF₁₀e]; omega
  · wram_simp
    rw [g₁₅ frontier (by decide)]; subst hy₁₄; wram_simp
    rw [hy₁₃e, Data.set_regs_of_ne (by decide), hreg₁₂ frontier (by decide) (by decide)]
    subst hy₁₁; wram_simp [hF₁₀e]; omega
  · wram_simp
    rw [hm₁₅, em₁₄, em₁₃, hm₁₀F c hc]
  · have n₁ : q ≠ nst := fun h => hS (by rw [h]; simp [phDRegs])
    have n₂ : q ≠ t := fun h => hS (by rw [h]; simp [phDRegs])
    wram_simp
    rw [g₁₅ q (by omega)]
    have n₃ : q ≠ bPa := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ bHalf := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁₄
    wram_simp
    exact r₁₃ q hq hS

/-! #### The routine -/

/-- **The number of lifting steps of `vecTransporter` on the word RAM**: phases A–D compute
`qDen Q`, the table of `qInt Q`, `qMax Q`, `vecMax x`, `vecMax y`, `max (qMax Q) 1`, `d!`, the
power, the products, `intBound Q x y` and `steps (intBound Q x y)`. -/
def program : Code .standard 100 := ram[ ⟪phA⟫; ⟪phB⟫; ⟪phC⟫; ⟪phD⟫ ]

/-- The instruction bound for dimension `d` and input height `b` (numerators and denominators of
`Q` and entries of `x`, `y` at most `2 ^ b`). -/
def time (d b : ℕ) : ℕ :=
  (HNFDen.time d d b + HNFAug.time d d b + 20) +
    ((d * d + d + d) * (NatCmp.time (digBound d b) (digBound d b) + 18) + 30) +
    (NatCmp.time (digBound d b) (digBound d b) +
      d * (NatOfWord.time (digBound d b) + NatMul.time (digBound d b) (digBound d b) + 21) +
      d * (NatMul.time (digBound d b) (digBound d b) + 13) + 30) +
    (4 * NatMul.time (digBound d b) (digBound d b) + NatOfWord.time (digBound d b) +
      NatCmp.time (digBound d b) (digBound d b) + NatBitLen.time (digBound d b) + 60)

/-- The cells allocated at the frontier (the last summand only makes the bit length of the
result fit a word). -/
def alloc (d b : ℕ) : ℕ :=
  HNFDen.alloc d d b + HNFAug.alloc d d b + 1 +
    (2 + d * (NatOfWord.alloc (digBound d b) + NatMul.alloc (digBound d b) (digBound d b)) +
      d * NatMul.alloc (digBound d b) (digBound d b)) +
    (4 * NatMul.alloc (digBound d b) (digBound d b) + NatOfWord.alloc (digBound d b)) +
    (digBound d b + 2)

/-- **`steps (intBound Q x y)` on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, a rational `d × d` matrix `Q` at `pq` (`VecListAt` of its rows) and integer vectors `x`
at `px`, `y` at `py` (`IntVecAt`), all below the frontier `f`, with numerators and denominators
of `Q` and entries of `x`, `y` at most `2 ^ b`, and `f + alloc d b` fitting a word, the program
leaves `TwoAdic.steps (TwoAdic.intBound Q x y)` in `nst` within `time d b` instructions. All new
cells lie in `[f, f + alloc d b)`; memory below `f` and the registers `beta`, `half`, `pq`, `px`,
`py` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {d b f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {xv yv : Fin d → ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w program x y (time d b) ∧
      y.regs nst = steps (intBound Q xv yv) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d b ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pq = x.regs pq ∧ y.regs px = x.regs px ∧ y.regs py = x.regs py := by
  have hQsz := hQ.1
  have hfd : Fits w d := hfit.of_le (by omega)
  obtain ⟨yA, hyA, FxA, hTA, hloA, hhiA, hmA⟩ := phA_exec hw x hbeta hhalf hf hQ hbQ
    (hfit.of_le (by unfold alloc; omega))
  obtain ⟨FA, hFA⟩ : ∃ F', yA.regs frontier = F' := ⟨_, rfl⟩
  rw [hFA] at hTA hloA hhiA
  obtain ⟨yB, hyB, FxB, hFB, hmB, hqmB, hxmB, hymB⟩ := phB_exec hw yA (b := b) (Q := Q)
    FxA hFA hTA ((hx.mono_mem hmA).mono hloA) ((hy.mono_mem hmA).mono hloA) hbQ hbx hby
    (hfit.of_le (by unfold alloc; omega))
  obtain ⟨yC, hyC, hregC, hloC, hhiC, hmC, hfacC, hpwC⟩ := phC_exec hw yB (b := b) FxB hFB
    hqmB hbQ (hfit.of_le (by unfold alloc; omega))
  obtain ⟨FC, hFC⟩ : ∃ F', yC.regs frontier = F' := ⟨_, rfl⟩
  rw [hFC] at hloC hhiC hfacC hpwC
  have FxC : Fx w (x.regs pq) (x.regs px) (x.regs py) d yC := FxB.of_regs fun q hq => by
    have h64 : 64 ≤ q.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hS : q ∉ phCRegs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hregC q h64 hS
  have kC : ∀ r : Fin 100, r ∈ [qm, xm, ym] → yC.regs r = yB.regs r := fun r hr => by
    have h64 : 64 ≤ r.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    have hS : r ∉ phCRegs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    exact hregC r h64 hS
  have mC : ∀ c < FA + 1, yC.mem c = yB.mem c := hmC
  obtain ⟨yD, hyD, hnstD, hloD, hhiD, hmD, hregD⟩ := phD_exec hw yC (b := b) (Q := Q)
    (xv := xv) (yv := yv) FxC hFC hfacC hpwC
    (by rw [kC qm (by simp)]; exact (hqmB.mono_mem mC).mono (by omega))
    (by rw [kC xm (by simp)]; exact (hxmB.mono_mem mC).mono (by omega))
    (by rw [kC ym (by simp)]; exact (hymB.mono_mem mC).mono (by omega))
    hbQ hbx hby hfd (hfit.of_le (by unfold alloc at *; omega))
  have kD : ∀ r : Fin 100, r ∈ [beta, half, pq, px, py] → yD.regs r = yC.regs r := fun r hr => by
    have h64 : 64 ≤ r.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have hS : r ∉ phDRegs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact hregD r h64 hS
  obtain ⟨c₁, c₂, c₃, c₄, c₅, -, -, -, -⟩ := FxC
  refine ⟨yD, (hyA.seq (hyB.seq (hyC.seq hyD))).mono (by unfold time; omega), hnstD,
    by omega, by unfold alloc at *; omega, fun c hc => ?_, by rw [kD beta (by simp), c₄],
    by rw [kD half (by simp), c₅], by rw [kD pq (by simp), c₁], by rw [kD px (by simp), c₂],
    by rw [kD py (by simp), c₃]⟩
  rw [hmD c (by omega), hmC c (by omega), hmB c (by omega), hmA c hc]

/-- **`steps (intBound Q x y)` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 100 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d b f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {xv yv : Fin d → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hQ : VecListAt w x.mem (x.regs (g pq)) Q f)
    (hx : IntVecAt w x.mem (x.regs (g px)) xv f) (hy : IntVecAt w x.mem (x.regs (g py)) yv f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d b) ∧
      y.regs (g nst) = steps (intBound Q xv yv) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d b ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g py) = x.regs (g py) ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy', ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hQ hx hy hbQ hbx hby hfit)
  exact ⟨y, hy', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IntBoundW

/-! ### Clearing the common denominator of an equation `u x = y` -/

namespace ClearDenW

open Algorithm

/-- **`eqDen` as a common denominator of a family**: for the family `![x, y]`,
`famDen ![x, y] = eqDen x y`. -/
theorem famDen_pair {d : ℕ} (xr yr : Fin d → ℚ) : famDen ![xr, yr] = eqDen xr yr := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun p _ => ?_
    rcases p with ⟨i, j⟩
    fin_cases i
    · exact den_dvd_eqDen_left xr yr j
    · exact den_dvd_eqDen_right xr yr j
  · refine Nat.lcm_dvd (Finset.lcm_dvd fun j _ => ?_) (Finset.lcm_dvd fun j _ => ?_)
    · exact Finset.dvd_lcm (s := (Finset.univ : Finset (Fin 2 × Fin d)))
        (f := fun p => ((![xr, yr] : Fin 2 → Vec d) p.1 p.2).den) (Finset.mem_univ (0, j))
    · exact Finset.dvd_lcm (s := (Finset.univ : Finset (Fin 2 × Fin d)))
        (f := fun p => ((![xr, yr] : Fin 2 → Vec d) p.1 p.2).den) (Finset.mem_univ (1, j))

/-- The first row of `famRows ![x, y]` is `clearDen (eqDen x y) x`. -/
theorem famRows_pair_zero {d : ℕ} (xr yr : Fin d → ℚ) (j : Fin d) :
    famRows ![xr, yr] 0 j = clearDen (eqDen xr yr) xr j := by
  show ((famDen ![xr, yr] / (xr j).den : ℕ) : ℤ) * (xr j).num = _
  rw [famDen_pair]; rfl

/-- The second row of `famRows ![x, y]` is `clearDen (eqDen x y) y`. -/
theorem famRows_pair_one {d : ℕ} (xr yr : Fin d → ℚ) (j : Fin d) :
    famRows ![xr, yr] 1 j = clearDen (eqDen xr yr) yr j := by
  show ((famDen ![xr, yr] / (yr j).den : ℕ) : ℤ) * (yr j).num = _
  rw [famDen_pair]; rfl

/-- The heights of the family `![x, y]`. -/
theorem pair_bound {d b : ℕ} {xr yr : Fin d → ℚ}
    (hbx : ∀ j, (xr j).num.natAbs ≤ 2 ^ b ∧ (xr j).den ≤ 2 ^ b)
    (hby : ∀ j, (yr j).num.natAbs ≤ 2 ^ b ∧ (yr j).den ≤ 2 ^ b) :
    ∀ (a : Fin 2) (c : Fin d), ((![xr, yr] : Fin 2 → Vec d) a c).num.natAbs ≤ 2 ^ b ∧
      ((![xr, yr] : Fin 2 → Vec d) a c).den ≤ 2 ^ b := by
  intro a c
  fin_cases a
  · exact hbx c
  · exact hby c

/-- **Heights after clearing denominators**: the entries of `clearDen (eqDen x y) x` and
`clearDen (eqDen x y) y` are at most `2 ^ ((2 d + 1) b)`. -/
theorem natAbs_clearDen_le {d b : ℕ} {xr yr : Fin d → ℚ}
    (hbx : ∀ j, (xr j).num.natAbs ≤ 2 ^ b ∧ (xr j).den ≤ 2 ^ b)
    (hby : ∀ j, (yr j).num.natAbs ≤ 2 ^ b ∧ (yr j).den ≤ 2 ^ b) (j : Fin d) :
    (clearDen (eqDen xr yr) xr j).natAbs ≤ 2 ^ ((2 * d + 1) * b) ∧
      (clearDen (eqDen xr yr) yr j).natAbs ≤ 2 ^ ((2 * d + 1) * b) := by
  have h := HNFAug.famRows_natAbs_le (P := (![xr, yr] : Fin 2 → Vec d)) (pair_bound hbx hby)
  exact ⟨by rw [← famRows_pair_zero]; exact h 0 j, by rw [← famRows_pair_one]; exact h 1 j⟩

/-- Bank register: `HNFDen.pv`. -/
abbrev dPv : Fin 88 := 32
/-- Bank register: `HNFDen.beta`. -/
abbrev dBeta : Fin 88 := 33
/-- Bank register: `HNFDen.half`. -/
abbrev dHalf : Fin 88 := 34
/-- Bank register: `HNFDen.frontier`. -/
abbrev dFr : Fin 88 := 35
/-- Bank register: `HNFDen.res`. -/
abbrev dRes : Fin 88 := 36
/-- Bank register: `HNFAug.pv`. -/
abbrev aPv : Fin 88 := 36
/-- Bank register: `HNFAug.pd`. -/
abbrev aPd : Fin 88 := 37
/-- Bank register: `HNFAug.beta`. -/
abbrev aBeta : Fin 88 := 38
/-- Bank register: `HNFAug.half`. -/
abbrev aHalf : Fin 88 := 39
/-- Bank register: `HNFAug.frontier`. -/
abbrev aFr : Fin 88 := 40
/-- Bank register: `HNFAug.res`. -/
abbrev aRes : Fin 88 := 41
/-- The address of `x` (`VecAt`; preserved). -/
abbrev px : Fin 88 := 64
/-- The address of `y` (`VecAt`; preserved). -/
abbrev py : Fin 88 := 65
/-- The radix (preserved). -/
abbrev beta : Fin 88 := 66
/-- `w / 2` (preserved). -/
abbrev half : Fin 88 := 67
/-- The frontier. -/
abbrev frontier : Fin 88 := 68
/-- Output: the address of `clearDen (eqDen x y) x` (`IntVecAt`). -/
abbrev rx : Fin 88 := 69
/-- Output: the address of `clearDen (eqDen x y) y` (`IntVecAt`). -/
abbrev ry : Fin 88 := 70
/-- The dimension `d`. -/
abbrev dd : Fin 88 := 71
/-- The address of the family `![x, y]` (`VecListAt`). -/
abbrev hd : Fin 88 := 72
/-- The address of the block of `eqDen x y`. -/
abbrev pD : Fin 88 := 73
/-- The address of the table of `[famRows ![x, y] | I]`. -/
abbrev tA : Fin 88 := 74
/-- The source of a copy. -/
abbrev sb : Fin 88 := 75
/-- The destination of a copy. -/
abbrev dst : Fin 88 := 76
/-- Loop index. -/
abbrev jj : Fin 88 := 77
/-- Scratch. -/
abbrev t : Fin 88 := 78
/-- Address scratch. -/
abbrev a : Fin 88 := 79
/-- Constant one. -/
abbrev one : Fin 88 := 80
/-- Constant two. -/
abbrev two : Fin 88 := 81

/-- Copy one cell. -/
def cpBody : Code .standard 88 := ram[ a ← sb + jj; t ← *a; a ← dst + jj; *a ← t; jj ← jj + one ]

/-- Copy `d` cells from `sb` to `dst`. -/
def cpLoop : Code .standard 88 := .loop (.lt jj dd) cpBody

/-- **A copy** of `n` cells from `S` to `D ≥ S + n`. -/
theorem cp_exec {w : ℕ} (y : Data 88) {S D n : ℕ}
    (hsb : y.regs sb = S) (hdst : y.regs dst = D) (hdd : y.regs dd = n) (hj : y.regs jj = 0)
    (hone : y.regs one = 1) (hSD : S + n ≤ D) (hfit : Fits w (D + n)) :
    ∃ z, ExecWithin w cpLoop y z (n * 7 + 2) ∧
      (∀ j < n, z.mem (D + j) = y.mem (S + j)) ∧
      (∀ c, ¬(D ≤ c ∧ c < D + n) → z.mem c = y.mem c) ∧
      (∀ q : Fin 88, q ≠ a → q ≠ t → q ≠ jj → z.regs q = y.regs q) ∧ z.regs jj = n := by
  have hbody : ∀ z : Data 88,
      ((∀ q : Fin 88, q ≠ a → q ≠ t → q ≠ jj → z.regs q = y.regs q) ∧
        (∀ j' < z.regs jj, z.mem (D + j') = y.mem (S + j')) ∧
        ∀ c, ¬(D ≤ c ∧ c < D + z.regs jj) → z.mem c = y.mem c) →
      z.regs jj < n →
      ∃ z', ExecWithin w cpBody z z' 5 ∧
        ((∀ q : Fin 88, q ≠ a → q ≠ t → q ≠ jj → z'.regs q = y.regs q) ∧
          (∀ j' < z.regs jj + 1, z'.mem (D + j') = y.mem (S + j')) ∧
          ∀ c, ¬(D ≤ c ∧ c < D + (z.regs jj + 1)) → z'.mem c = y.mem c) ∧
        z'.regs jj = z.regs jj + 1 := by
    intro z hz hlt
    obtain ⟨j, hjz⟩ : ∃ j, z.regs jj = j := ⟨_, rfl⟩
    rw [hjz] at hz hlt ⊢
    obtain ⟨hreg, hdone, hrest⟩ := hz
    have zsb : z.regs sb = S := (hreg sb (by decide) (by decide) (by decide)).trans hsb
    have zdst : z.regs dst = D := (hreg dst (by decide) (by decide) (by decide)).trans hdst
    have zone : z.regs one = 1 := (hreg one (by decide) (by decide) (by decide)).trans hone
    have rS : z.mem (S + j) = y.mem (S + j) := hrest _ (by omega)
    have f₁ : Fits w (S + j) := hfit.of_le (by omega)
    have f₂ : Fits w (D + j) := hfit.of_le (by omega)
    have f₃ : Fits w (j + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y.mem) (e := fun j' => y.mem (S + j'))
      hdone hrest rfl
    unfold cpBody
    wram_exec [zsb, hjz, rS, zdst, zone]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp; exact hreg q h₁ h₂ h₃
    · wram_simp; exact hc'
    · wram_simp; exact hr'
  obtain ⟨z, hz, ⟨hreg, hdone, hrest⟩, hzj⟩ := ExecWithin.loop_count (index := jj) (limit := dd)
    (N := n) (body := cpBody) (T := 5)
    (fun j z => (∀ q : Fin 88, q ≠ a → q ≠ t → q ≠ jj → z.regs q = y.regs q) ∧
      (∀ j' < j, z.mem (D + j') = y.mem (S + j')) ∧
      ∀ c, ¬(D ≤ c ∧ c < D + j) → z.mem c = y.mem c)
    (fun z hz => (hz.1 dd (by decide) (by decide) (by decide)).trans hdd) hbody
    (by rw [hj]; exact Nat.zero_le _)
    (by rw [hj]
        exact ⟨fun _ _ _ _ => rfl, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
          fun _ _ => rfl⟩)
  rw [hj, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (le_of_eq (by ring)), hdone, hrest, hreg, hzj⟩

/-- **First phase**: the family `![x, y]` at the frontier (`VecListAt`: `2`, `d`, the two
pointers), its common denominator `famDen ![x, y] = eqDen x y` (`HNFDen`) and the table of
`[famRows ![x, y] | I]` (`HNFAug`). -/
def ph1 : Code .standard 88 := ram[
  one ← #1; two ← #2; dd ← *px; hd ← frontier; *hd ← two; a ← hd + one; *a ← dd;
  a ← a + one; *a ← px; a ← a + one; *a ← py; frontier ← a + one;
  dPv ← hd; dBeta ← beta; dHalf ← half; dFr ← frontier;
  ⟪HNFDen.program.rename (natBank (by norm_num))⟫;
  frontier ← dFr; pD ← dRes;
  aPv ← hd; aPd ← pD; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪HNFAug.program.rename (natBank (by norm_num))⟫;
  frontier ← aFr; tA ← aRes ]

set_option maxHeartbeats 4000000 in
/-- The first phase. -/
theorem ph1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 88) {d b f : ℕ} {xr yr : Fin d → ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hx : VecAt w x.mem (x.regs px) xr f) (hy : VecAt w x.mem (x.regs py) yr f)
    (hb : ∀ (a : Fin 2) (c : Fin d), ((![xr, yr] : Fin 2 → Vec d) a c).num.natAbs ≤ 2 ^ b ∧
      ((![xr, yr] : Fin 2 → Vec d) a c).den ≤ 2 ^ b)
    (hfit : Fits w (f + 4 + HNFDen.alloc 2 d b + HNFAug.alloc 2 d b)) :
    ∃ y, ExecWithin w ph1 x y (HNFDen.time 2 d b + HNFAug.time 2 d b + 40) ∧
      IntMatTableAt w y.mem (y.regs tA) (augmentId (famRows (![xr, yr] : Fin 2 → Vec d)))
        (y.regs frontier) ∧
      f + 4 ≤ y.regs frontier ∧
      y.regs frontier ≤ f + 4 + HNFDen.alloc 2 d b + HNFAug.alloc 2 d b ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs dd = d ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs px = x.regs px ∧
      y.regs py = x.regs py := by
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.regs py = p := ⟨_, rfl⟩
  rw [hPX] at hx ⊢
  rw [hPY] at hy ⊢
  have hx' := hx
  obtain ⟨hxsz, hxd, -⟩ := hx'
  have hfw : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f₁ : Fits w 1 := by show 1 < 2 ^ w; omega
  have f₂ : Fits w 2 := by show 2 < 2 ^ w; omega
  have fa : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold ph1
  wram_exec [hPX, hPY, hxd, hf, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update (Function.update (Function.update
      (Function.update x.mem f 2) (f + 1) d) (f + 1 + 1) PX) (f + 1 + 1 + 1) PY := by
    subst hy₁; rfl
  have hlow₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hP : VecListAt w y₁.mem f (![xr, yr] : Fin 2 → Vec d) (f + 4) := by
    refine ⟨by omega, ?_, ?_, fun j => ?_⟩
    · rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · fin_cases j
      · show VecAt w y₁.mem (y₁.mem (f + 2 + 0)) xr (f + 4)
        rw [show y₁.mem (f + 2 + 0) = PX by
          rw [show f + 2 + 0 = f + 1 + 1 by omega, em₁, Function.update_of_ne (by omega),
            Function.update_self]]
        exact (hx.mono_mem hlow₁).mono (by omega)
      · show VecAt w y₁.mem (y₁.mem (f + 2 + 1)) yr (f + 4)
        rw [show y₁.mem (f + 2 + 1) = PY by
          rw [show f + 2 + 1 = f + 1 + 1 + 1 by omega, em₁, Function.update_self]]
        exact (hy.mono_mem hlow₁).mono (by omega)
  wram_call (HNFDen.exec hw (y₁.comap (natBank (k := 51) (n := 88) (by norm_num)))
      (m := 2) (n := d) (b := b) (f := f + 4) (P := (![xr, yr] : Fin 2 → Vec d))
      (fun a c => (hb a c).2)
      (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs dFr = f + 4; subst hy₁; wram_simp [hf])
      (by show VecListAt w y₁.mem (y₁.regs dPv) _ (f + 4)
          rw [show y₁.regs dPv = f by subst hy₁; wram_simp [hf]]; exact hP)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hD₂, hlo₂, hhi₂, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFr = F' := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs dRes = p := ⟨_, rfl⟩
  replace hD₂ : NatAt w y₂.mem R₂ (famDen (![xr, yr] : Fin 2 → Vec d)) F₂ := by
    have h : NatAt w y₂.mem (y₂.regs dRes) (famDen (![xr, yr] : Fin 2 → Vec d))
      (y₂.regs dFr) := hD₂
    rw [hR₂, hF₂] at h; exact h
  replace hlo₂ : f + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  replace hhi₂ : F₂ ≤ f + 4 + HNFDen.alloc 2 d b := by rw [← hF₂]; exact hhi₂
  have g₂ : ∀ q : Fin 88, 51 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have y₂hd : y₂.regs hd = f := by rw [g₂ hd (by decide)]; subst hy₁; wram_simp [hf]
  have y₂beta : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [g₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
  have hm₂' : ∀ c < f + 4, y₂.mem c = y₁.mem c := hm₂
  wram_exec [hF₂, hR₂, y₂hd, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (HNFAug.exec hw (y₃.comap (natBank (k := 63) (n := 88) (by norm_num)))
      (m := 2) (n := d) (b := b) (f := F₂) (pD := R₂) (P := (![xr, yr] : Fin 2 → Vec d)) hb
      (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs aHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs aFr = F₂; subst hy₃; wram_simp)
      (by show VecListAt w y₃.mem (y₃.regs aPv) _ F₂
          rw [show y₃.regs aPv = f by subst hy₃; wram_simp, em₃]
          exact (hP.mono_mem hm₂').mono_cosets hlo₂)
      (by show y₃.regs aPd = R₂; subst hy₃; wram_simp)
      (by show NatAt w y₃.mem R₂ _ F₂; rw [em₃]; exact hD₂)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hT₄, hlo₄, hhi₄, hm₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs aFr = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs aRes = F₂ + 5 := hres₄
  replace hT₄ : IntMatTableAt w y₄.mem (F₂ + 5)
      (augmentId (famRows (![xr, yr] : Fin 2 → Vec d))) F₄ := by
    rw [← hF₄]; exact hT₄
  replace hlo₄ : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  replace hhi₄ : F₄ ≤ F₂ + HNFAug.alloc 2 d b := by rw [← hF₄]; exact hhi₄
  have g₄ : ∀ q : Fin 88, 63 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  wram_exec [hF₄, hres₄]
  refine ⟨by wram_simp; exact hT₄, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hm₄ c (by omega), em₃, hm₂ c (by omega), hlow₁ c hc],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;> rw [g₄ _ (by decide)] <;>
    subst hy₃ <;> wram_simp <;> rw [g₂ _ (by decide)] <;> subst hy₁ <;>
    wram_simp [hbeta, hhalf, hPX, hPY, hxd]

/-- **Clearing the common denominator of `u x = y`**: the first phase, then the integer vectors
of the two rows of `famRows ![x, y]` (`IntVecAt`, entries shared with the table). -/
def program : Code .standard 88 := ram[
  ⟪ph1⟫;
  rx ← frontier; *rx ← dd; dst ← rx + one; sb ← tA + two; jj ← #0; ⟪cpLoop⟫;
  frontier ← dst + dd;
  ry ← frontier; *ry ← dd; dst ← ry + one; t ← dd + two; sb ← sb + t; jj ← #0; ⟪cpLoop⟫;
  frontier ← dst + dd ]

/-- The instruction bound for dimension `d` and height `b`. -/
def time (d b : ℕ) : ℕ := HNFDen.time 2 d b + HNFAug.time 2 d b + 14 * d + 70

/-- The cells allocated at the frontier. -/
def alloc (d b : ℕ) : ℕ := 4 + HNFDen.alloc 2 d b + HNFAug.alloc 2 d b + 2 * (d + 1)

/-- The entries of the table of `[famRows ![x, y] | I]` in the first `d` columns. -/
theorem tableEntry_eq {d : ℕ} {xr yr : Fin d → ℚ} {T : Cslib.LinearAlgebra.IntTable}
    (hTent : ∀ (i : Fin 2) (j : Fin (d + 2)),
      T.entry i j = augmentId (famRows (![xr, yr] : Fin 2 → Vec d)) i j)
    {j : ℕ} (hj : j < d) :
    T.entry 0 j = clearDen (eqDen xr yr) xr ⟨j, hj⟩ ∧
      T.entry 1 j = clearDen (eqDen xr yr) yr ⟨j, hj⟩ := by
  have h0 := hTent 0 ⟨j, by omega⟩
  have h1 := hTent 1 ⟨j, by omega⟩
  rw [HNFAug.augmentId_apply_lt _ _ _ hj] at h0 h1
  exact ⟨h0.trans (famRows_pair_zero xr yr ⟨j, hj⟩), h1.trans (famRows_pair_one xr yr ⟨j, hj⟩)⟩

set_option maxHeartbeats 4000000 in
/-- **Clearing denominators on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, rational vectors `x` at `px` and `y` at `py` of length `d` (`VecAt`) below the frontier
`f`, with numerators and denominators at most `2 ^ b`, and `f + alloc d b` fitting a word, the
program writes `clearDen (eqDen x y) x` (address in `rx`) and `clearDen (eqDen x y) y` (address in
`ry`) as `IntVecAt`, within `time d b` instructions. All new cells lie in `[f, f + alloc d b)`;
memory below `f` and the registers `beta`, `half`, `px`, `py` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 88) {d b f : ℕ} {xr yr : Fin d → ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hx : VecAt w x.mem (x.regs px) xr f) (hy : VecAt w x.mem (x.regs py) yr f)
    (hbx : ∀ j, (xr j).num.natAbs ≤ 2 ^ b ∧ (xr j).den ≤ 2 ^ b)
    (hby : ∀ j, (yr j).num.natAbs ≤ 2 ^ b ∧ (yr j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w program x y (time d b) ∧
      IntVecAt w y.mem (y.regs rx) (clearDen (eqDen xr yr) xr) (y.regs frontier) ∧
      IntVecAt w y.mem (y.regs ry) (clearDen (eqDen xr yr) yr) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d b ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs px = x.regs px ∧ y.regs py = x.regs py := by
  obtain ⟨y₁, hy₁, hT₁, hlo₁, hhi₁, hm₁, hdd₁, hone₁, htwo₁, hbeta₁, hhalf₁, hpx₁, hpy₁⟩ :=
    ph1_exec hw x hbeta hhalf hf hx hy (pair_bound hbx hby)
      (hfit.of_le (by unfold alloc; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨TA, hTA⟩ : ∃ p, y₁.regs tA = p := ⟨_, rfl⟩
  rw [hF₁, hTA] at hT₁
  rw [hF₁] at hlo₁ hhi₁
  obtain ⟨T, ⟨-, hTsz, -, -, hTe⟩, hTr, hTc, hTent⟩ := hT₁
  rw [hTr, hTc] at hTsz
  simp only [hTr, hTc] at hTe
  have hal : alloc d b = 4 + HNFDen.alloc 2 d b + HNFAug.alloc 2 d b + 2 * (d + 1) := rfl
  have fA : Fits w (F₁ + 1 + d + 1 + d) := hfit.of_le (by omega)
  have fT : Fits w (TA + 2 + (d + 2)) := hfit.of_le (by omega)
  unfold program
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hy₁ ?_))
  wram_exec [hF₁, hdd₁, hone₁, hTA, htwo₁]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update y₁.mem F₁ d := by subst hy₂; rfl
  obtain ⟨z₂, hz₂, hc₂, hr₂, hreg₂, hj₂⟩ := cp_exec (w := w) y₂ (S := TA + 2) (D := F₁ + 1)
    (n := d) (by subst hy₂; wram_simp) (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [hdd₁])
    (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [hone₁]) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₂ ?_
  have z₂dst : z₂.regs dst = F₁ + 1 := by
    rw [hreg₂ dst (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
  have z₂dd : z₂.regs dd = d := by
    rw [hreg₂ dd (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hdd₁]
  have z₂one : z₂.regs one = 1 := by
    rw [hreg₂ one (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hone₁]
  have z₂two : z₂.regs two = 2 := by
    rw [hreg₂ two (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [htwo₁]
  have z₂sb : z₂.regs sb = TA + 2 := by
    rw [hreg₂ sb (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hTA]
  wram_exec [z₂dst, z₂dd, z₂one, z₂two, z₂sb]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = Function.update z₂.mem (F₁ + 1 + d) d := by subst hy₃; rfl
  obtain ⟨z₃, hz₃, hc₃, hr₃, hreg₃, hj₃⟩ := cp_exec (w := w) y₃ (S := TA + 2 + (d + 2))
    (D := F₁ + 1 + d + 1) (n := d) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp [z₂dd]) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp [z₂one]) (by omega) fA
  refine WP.of_execWithin hz₃ ?_
  have z₃dst : z₃.regs dst = F₁ + 1 + d + 1 := by
    rw [hreg₃ dst (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have z₃dd : z₃.regs dd = d := by
    rw [hreg₃ dd (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [z₂dd]
  -- the final memory
  have mem₁ : ∀ c < F₁, z₃.mem c = y₁.mem c := fun c hc => by
    rw [hr₃ c (by omega), em₃, Function.update_of_ne (by omega), hr₂ c (by omega), em₂,
      Function.update_of_ne (by omega)]
  have memF : z₃.mem F₁ = d := by
    rw [hr₃ F₁ (by omega), em₃, Function.update_of_ne (by omega), hr₂ F₁ (by omega), em₂,
      Function.update_self]
  have memG : z₃.mem (F₁ + 1 + d) = d := by
    rw [hr₃ _ (by omega), em₃, Function.update_self]
  have mem₀ : ∀ j < d, z₃.mem (F₁ + 1 + j) = y₁.mem (TA + 2 + j) := fun j hj => by
    rw [hr₃ _ (by omega), em₃, Function.update_of_ne (by omega), hc₂ j hj, em₂,
      Function.update_of_ne (by omega)]
  have memR : ∀ j < d, z₃.mem (F₁ + 1 + d + 1 + j) = y₁.mem (TA + 2 + (d + 2) + j) := fun j hj => by
    rw [hc₃ j hj, em₃, Function.update_of_ne (by omega), hr₂ _ (by omega), em₂,
      Function.update_of_ne (by omega)]
  have hlowF : ∀ c < F₁, z₃.mem c = y₁.mem c := mem₁
  have z₃rx : z₃.regs rx = F₁ := by
    rw [hreg₃ rx (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [hreg₂ rx (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
  have z₃ry : z₃.regs ry = F₁ + 1 + d := by
    rw [hreg₃ ry (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  wram_exec [z₃dst, z₃dd, z₃rx, z₃ry]
  refine ⟨by unfold time; omega, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [z₃rx]
    refine ⟨by omega, memF, fun j => ?_⟩
    rw [mem₀ j j.2]
    have h := hTe 0 (by norm_num) j (by omega)
    rw [Nat.zero_mul, Nat.zero_add, (tableEntry_eq hTent j.2).1] at h
    exact (h.mono_mem hlowF).mono (by omega)
  · wram_simp
    rw [z₃ry]
    refine ⟨by omega, memG, fun j => ?_⟩
    rw [memR j j.2]
    have h := hTe 1 (by norm_num) j (by omega)
    rw [Nat.one_mul, ← Nat.add_assoc, (tableEntry_eq hTent j.2).2] at h
    exact (h.mono_mem hlowF).mono (by omega)
  · wram_simp; rw [mem₁ c (by omega), hm₁ c hc]
  · wram_simp
    rw [hreg₃ beta (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [hreg₂ beta (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hbeta₁]
  · wram_simp
    rw [hreg₃ half (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [hreg₂ half (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hhalf₁]
  · wram_simp
    rw [hreg₃ px (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [hreg₂ px (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hpx₁]
  · wram_simp
    rw [hreg₃ py (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
    rw [hreg₂ py (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [hpy₁]

/-- **Clearing denominators on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 88 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d b f : ℕ} {xr yr : Fin d → ℚ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hx : VecAt w x.mem (x.regs (g px)) xr f)
    (hy : VecAt w x.mem (x.regs (g py)) yr f)
    (hbx : ∀ j, (xr j).num.natAbs ≤ 2 ^ b ∧ (xr j).den ≤ 2 ^ b)
    (hby : ∀ j, (yr j).num.natAbs ≤ 2 ^ b ∧ (yr j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d b) ∧
      IntVecAt w y.mem (y.regs (g rx)) (clearDen (eqDen xr yr) xr) (y.regs (g frontier)) ∧
      IntVecAt w y.mem (y.regs (g ry)) (clearDen (eqDen xr yr) yr) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d b ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g py) = x.regs (g py) ∧ ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy', ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hx hy hbx hby hfit)
  exact ⟨y, hy', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ClearDenW

/-! ### One lifting step -/

namespace TwoAdicStepW

open Algorithm Algorithm.TwoAdic Algorithm.PermGroup TupleTransporterW

/-! #### Level F -/

/-- The entry found by the orbit search is an entry of the orbit list. -/
theorem mem_of_search_eq_some {d i : ℕ} {x y : Fin d → ℤ} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)} {e : Fin (3 ^ d + 2 ^ d) × SLP} (h : search i x y a H = some e) :
    e ∈ orbitTransversal (H.map (comb i x)) (pt i x x) :=
  List.mem_of_find?_eq_some h

/-- The program of the entry found has at most `2 (3^d + 2^d)` instructions. -/
theorem length_of_search_eq_some {d i : ℕ} {x y : Fin d → ℤ} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)} {e : Fin (3 ^ d + 2 ^ d) × SLP} (h : search i x y a H = some e) :
    e.2.length ≤ 2 * (3 ^ d + 2 ^ d) :=
  (Algorithm.TwoAdic.length_orbitTransversal_le i x H).2 e (mem_of_search_eq_some h)

/-- A step whose search finds `e`. -/
theorem step_eq_of_search_eq_some (O : MembershipOracle) {d i : ℕ} {x y : Fin d → ℤ}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} {e : Fin (3 ^ d + 2 ^ d) × SLP}
    (h : search i x y a H = some e) :
    TwoAdic.step O i x y a H = some (a * SLP.eval H e.2, stabGens O i x H) := by
  rw [TwoAdic.step, h]
  rfl

/-- A step whose search finds nothing. -/
theorem step_eq_none_of_search_eq_none (O : MembershipOracle) {d i : ℕ} {x y : Fin d → ℤ}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (h : search i x y a H = none) :
    TwoAdic.step O i x y a H = none := by
  rw [TwoAdic.step, h]
  rfl

/-- The generators of the next stabilizer lie in the group generated by `H`. -/
theorem mem_closure_of_mem_stabGens (O : MembershipOracle) {d i : ℕ} {x : Fin d → ℤ}
    {H : List (GL (Fin d) ℤ)} {k : GL (Fin d) ℤ} (hk : k ∈ stabGens O i x H) :
    k ∈ Subgroup.closure {h | h ∈ H} := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 (mem_of_mem_pruneBy O permOf3 hk)
  exact SLP.eval_mem_closure H z.2

/-- **A step stays in a subgroup `G`**: if `a ∈ G` and `H ⊆ G`, the output of a step lies in `G`,
and it has at most `log₂ 3^(d²)` generators. -/
theorem step_mem (O : MembershipOracle) {d i : ℕ} {x y : Fin d → ℤ} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)} {G : Subgroup (GL (Fin d) ℤ)} (ha : a ∈ G) (hH : ∀ h ∈ H, h ∈ G)
    {p : GL (Fin d) ℤ × List (GL (Fin d) ℤ)} (hp : TwoAdic.step O i x y a H = some p) :
    p.1 ∈ G ∧ (∀ h ∈ p.2, h ∈ G) ∧ p.2.length ≤ Nat.log 2 (3 ^ (d * d)) := by
  have hcl : Subgroup.closure {h | h ∈ H} ≤ G := (Subgroup.closure_le G).2 fun h hh => hH h hh
  have hlen := length_of_step_eq_some hp
  rw [TwoAdic.step, Option.map_eq_some_iff] at hp
  obtain ⟨e, -, rfl⟩ := hp
  exact ⟨G.mul_mem ha (hcl (SLP.eval_mem_closure H e.2)),
    fun k hk => hcl (mem_closure_of_mem_stabGens O hk), hlen⟩

/-! #### Registers -/

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the representative `a` (`GLPairAt`; preserved). -/
abbrev pa : Fin (32 + (C.r + 178)) := ⟨0, by omega⟩
/-- The address of the generators `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (C.r + 178)) := ⟨1, by omega⟩
/-- The address of the vector `x` (`IntVecAt`; preserved). -/
abbrev px : Fin (32 + (C.r + 178)) := ⟨2, by omega⟩
/-- The address of the vector `y` (`IntVecAt`; preserved). -/
abbrev py : Fin (32 + (C.r + 178)) := ⟨3, by omega⟩
/-- The level `i` (preserved). -/
abbrev ii : Fin (32 + (C.r + 178)) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (C.r + 178)) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (C.r + 178)) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (C.r + 178)) := ⟨7, by omega⟩
/-- Output: `1` if the step returns a pair, `0` if it returns `none`. -/
abbrev ok : Fin (32 + (C.r + 178)) := ⟨8, by omega⟩
/-- Output: the address of the new representative (`GLPairAt`). -/
abbrev ra : Fin (32 + (C.r + 178)) := ⟨9, by omega⟩
/-- Output: the address of the new generators (`GLPairListAt`). -/
abbrev rh : Fin (32 + (C.r + 178)) := ⟨10, by omega⟩
/-- The dimension `d`. -/
abbrev dd : Fin (32 + (C.r + 178)) := ⟨11, by omega⟩
/-- `3^d`. -/
abbrev p3 : Fin (32 + (C.r + 178)) := ⟨12, by omega⟩
/-- `2^d`. -/
abbrev p2 : Fin (32 + (C.r + 178)) := ⟨13, by omega⟩
/-- `3^d + 2^d`. -/
abbrev nn : Fin (32 + (C.r + 178)) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (C.r + 178)) := ⟨15, by omega⟩
/-- Constant three. -/
abbrev three : Fin (32 + (C.r + 178)) := ⟨16, by omega⟩
/-- The address of the list of the matrices of `H` (`TupleTransporterW.GLListAt`). -/
abbrev vw : Fin (32 + (C.r + 178)) := ⟨17, by omega⟩
/-- The address of the combined generators. -/
abbrev gens : Fin (32 + (C.r + 178)) := ⟨18, by omega⟩
/-- The address of the program found. -/
abbrev prog : Fin (32 + (C.r + 178)) := ⟨19, by omega⟩
/-- The flag of the search. -/
abbrev t : Fin (32 + (C.r + 178)) := ⟨20, by omega⟩
/-- A loop index. -/
abbrev k : Fin (32 + (C.r + 178)) := ⟨21, by omega⟩
/-- The length of `H`. -/
abbrev n : Fin (32 + (C.r + 178)) := ⟨22, by omega⟩
/-- The first pointer of `H`. -/
abbrev sq1 : Fin (32 + (C.r + 178)) := ⟨23, by omega⟩
/-- The first pointer of the list of matrices. -/
abbrev sd1 : Fin (32 + (C.r + 178)) := ⟨24, by omega⟩
/-- Scratch. -/
abbrev u : Fin (32 + (C.r + 178)) := ⟨25, by omega⟩

/-- The bank of a routine with `k ≤ M` registers: its register `j` is register `32 + j`. -/
def bank {M k : ℕ} (h : k ≤ M) (j : Fin k) : Fin (32 + M) := ⟨32 + j.val, by have := j.2; omega⟩

/-- Banks are injective. -/
theorem bank_injective {M k : ℕ} (h : k ≤ M) : (bank h).Injective := fun a b hab =>
  Fin.ext (by have := congrArg Fin.val hab; simp only [bank] at this; omega)

/-- A bank register is none of the own registers `0, …, 31`. -/
theorem bank_ne {M k : ℕ} (h : k ≤ M) (j : Fin k) {r : Fin (32 + M)} (hr : r.val < 32) :
    bank h j ≠ r := fun hj => by
  have := congrArg Fin.val hj
  simp only [bank] at this
  omega

/-- The bank of `SearchW`. -/
abbrev sbank (C : MembershipCode O) : Fin 137 → Fin (32 + (C.r + 178)) := bank (by omega)
/-- Bank register `SearchW.ph`. -/
abbrev sPh : Fin (32 + (C.r + 178)) := ⟨140, by omega⟩
/-- Bank register `SearchW.px`. -/
abbrev sPx : Fin (32 + (C.r + 178)) := ⟨141, by omega⟩
/-- Bank register `SearchW.py`. -/
abbrev sPy : Fin (32 + (C.r + 178)) := ⟨142, by omega⟩
/-- Bank register `SearchW.pa`. -/
abbrev sPa : Fin (32 + (C.r + 178)) := ⟨143, by omega⟩
/-- Bank register `SearchW.ii`. -/
abbrev sIi : Fin (32 + (C.r + 178)) := ⟨144, by omega⟩
/-- Bank register `SearchW.beta`. -/
abbrev sBeta : Fin (32 + (C.r + 178)) := ⟨145, by omega⟩
/-- Bank register `SearchW.half`. -/
abbrev sHalf : Fin (32 + (C.r + 178)) := ⟨146, by omega⟩
/-- Bank register `SearchW.frontier`. -/
abbrev sFr : Fin (32 + (C.r + 178)) := ⟨147, by omega⟩
/-- Bank register `SearchW.gens`. -/
abbrev sGens : Fin (32 + (C.r + 178)) := ⟨152, by omega⟩
/-- Bank register `SearchW.found`. -/
abbrev sFound : Fin (32 + (C.r + 178)) := ⟨157, by omega⟩
/-- Bank register `SearchW.prog`. -/
abbrev sProg : Fin (32 + (C.r + 178)) := ⟨167, by omega⟩

/-- The bank of `NewRepW`. -/
abbrev nbank (C : MembershipCode O) : Fin 106 → Fin (32 + (C.r + 178)) := bank (by omega)
/-- Bank register `NewRepW.pa`. -/
abbrev nPa : Fin (32 + (C.r + 178)) := ⟨130, by omega⟩
/-- Bank register `NewRepW.ph`. -/
abbrev nPh : Fin (32 + (C.r + 178)) := ⟨131, by omega⟩
/-- Bank register `NewRepW.pp`. -/
abbrev nPp : Fin (32 + (C.r + 178)) := ⟨132, by omega⟩
/-- Bank register `NewRepW.dd`. -/
abbrev nDd : Fin (32 + (C.r + 178)) := ⟨133, by omega⟩
/-- Bank register `NewRepW.beta`. -/
abbrev nBeta : Fin (32 + (C.r + 178)) := ⟨134, by omega⟩
/-- Bank register `NewRepW.frontier`. -/
abbrev nFr : Fin (32 + (C.r + 178)) := ⟨135, by omega⟩
/-- Bank register `NewRepW.res`. -/
abbrev nRes : Fin (32 + (C.r + 178)) := ⟨136, by omega⟩

/-- The bank of `StabGensW`. -/
abbrev gbank (C : MembershipCode O) : Fin (64 + (C.r + 114)) → Fin (32 + (C.r + 178)) :=
  bank (by omega)
/-- Bank register `StabGensW.ps`. -/
abbrev gPs : Fin (32 + (C.r + 178)) := ⟨32, by omega⟩
/-- Bank register `StabGensW.ph`. -/
abbrev gPh : Fin (32 + (C.r + 178)) := ⟨33, by omega⟩
/-- Bank register `StabGensW.nn`. -/
abbrev gNn : Fin (32 + (C.r + 178)) := ⟨34, by omega⟩
/-- Bank register `StabGensW.bp`. -/
abbrev gBp : Fin (32 + (C.r + 178)) := ⟨35, by omega⟩
/-- Bank register `StabGensW.dd`. -/
abbrev gDd : Fin (32 + (C.r + 178)) := ⟨36, by omega⟩
/-- Bank register `StabGensW.beta`. -/
abbrev gBeta : Fin (32 + (C.r + 178)) := ⟨37, by omega⟩
/-- Bank register `StabGensW.half`. -/
abbrev gHalf : Fin (32 + (C.r + 178)) := ⟨38, by omega⟩
/-- Bank register `StabGensW.frontier`. -/
abbrev gFr : Fin (32 + (C.r + 178)) := ⟨39, by omega⟩
/-- Bank register `StabGensW.res`. -/
abbrev gRes : Fin (32 + (C.r + 178)) := ⟨40, by omega⟩

/-! #### Programs -/

/-- One factor of `3^d` and of `2^d`. -/
def powBody : Code .standard (32 + (C.r + 178)) := ram[ p3 ← p3 * three; p2 ← p2 + p2; k ← k + one ]

/-- The powers. -/
def powLoop : Code .standard (32 + (C.r + 178)) := .loop (.lt k dd) powBody

/-- Read `d`, compute `3^d`, `2^d` and `3^d + 2^d`. -/
def powCode : Code .standard (32 + (C.r + 178)) := ram[
  one ← #1; three ← #3; dd ← *px; p3 ← #1; p2 ← #1; k ← #0; ⟪powLoop⟫; nn ← p3 + p2 ]

/-- Copy the pointer to the matrix of the next element. -/
def viewBody : Code .standard (32 + (C.r + 178)) := ram[
  t ← sq1 + k; t ← *t; t ← *t; u ← sd1 + k; *u ← t; k ← k + one ]

/-- All elements. -/
def viewLoop : Code .standard (32 + (C.r + 178)) := .loop (.lt k n) viewBody

/-- **The matrices of `H`**: the pointers to the matrices of the records of `H`, as a list at the
frontier (address in `vw`), for `SearchW`. -/
def viewCode : Code .standard (32 + (C.r + 178)) := ram[
  n ← *ph; vw ← frontier; *vw ← n; sq1 ← ph + one; sd1 ← vw + one; frontier ← sd1 + n;
  k ← #0; ⟪viewLoop⟫ ]

/-- The orbit search (`SearchW`). -/
def searchCode : Code .standard (32 + (C.r + 178)) := ram[
  sPh ← vw; sPx ← px; sPy ← py; sPa ← pa; sIi ← ii; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪SearchW.program.rename (sbank C)⟫;
  frontier ← sFr; t ← sFound; gens ← sGens; prog ← sProg ]

/-- The new representative (`NewRepW`) and the generators of the next stabilizer
(`StabGensW`). -/
def foundCode (C : MembershipCode O) : Code .standard (32 + (C.r + 178)) := ram[
  nPa ← pa; nPh ← ph; nPp ← prog; nDd ← dd; nBeta ← beta; nFr ← frontier;
  ⟪NewRepW.program.rename (nbank C)⟫;
  frontier ← nFr; ra ← nRes;
  gPs ← gens; gPh ← ph; gNn ← nn; gBp ← p3; gDd ← dd; gBeta ← beta; gHalf ← half;
  gFr ← frontier;
  ⟪(StabGensW.program C).rename (gbank C)⟫;
  frontier ← gFr; rh ← gRes; ok ← one ]

/-- **One lifting step of Lemma 11** (`TwoAdic.step`). -/
def program (C : MembershipCode O) : Code .standard (32 + (C.r + 178)) := ram[
  ⟪powCode⟫; ⟪viewCode⟫; ⟪searchCode⟫; if t = one then [ ⟪foundCode C⟫ ] else [ ok ← #0 ] ]

/-! #### Costs -/

/-- The instruction bound, for dimension `d`, digit bound `L` and `s` generators. -/
def time (C : MembershipCode O) (d L s : ℕ) : ℕ :=
  (5 * d + 9) + (8 * s + 9) + (SearchW.time d L s + 12) +
    (NewRepW.time d L (2 * (3 ^ d + 2 ^ d)) + StabGensW.time C (3 ^ d + 2 ^ d) d L s + 21)

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (d L s : ℕ) : ℕ :=
  (1 + s) + SearchW.alloc d L s + NewRepW.alloc d L (2 * (3 ^ d + 2 ^ d)) +
    StabGensW.alloc C (3 ^ d + 2 ^ d) d L s

/-! #### The phases -/

/-- The invariant of `powLoop`. -/
def PowInv (x₀ : Data (32 + (C.r + 178))) (D : ℕ) (m : ℕ → ℕ) (j : ℕ)
    (y : Data (32 + (C.r + 178))) : Prop :=
  (∀ r : Fin (32 + (C.r + 178)), r ≠ p3 → r ≠ p2 → r ≠ k → y.regs r = x₀.regs r) ∧
    y.regs dd = D ∧ y.regs one = 1 ∧ y.regs three = 3 ∧ y.mem = m ∧ y.regs p3 = 3 ^ j ∧
    y.regs p2 = 2 ^ j

/-- One power. -/
theorem pow_step {w D : ℕ} {m : ℕ → ℕ} {x₀ : Data (32 + (C.r + 178))}
    (hfit : Fits w (3 ^ D + 2 ^ D)) (y : Data (32 + (C.r + 178)))
    (hy : PowInv x₀ D m (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w (powBody (C := C)) y z 3 ∧ PowInv x₀ D m (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hreg, hd, hone, hthree, hm, hp3, hp2⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hp3 hp2 hlt ⊢
  have h1 : 3 ^ (j + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlt
  have h2 : 2 ^ (j + 1) ≤ 2 ^ D := Nat.pow_le_pow_right two_pos hlt
  have e3 : 3 ^ (j + 1) = 3 ^ j * 3 := pow_succ 3 j
  have e2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  have hf3 : Fits w (3 ^ j * 3) := hfit.of_le (by omega)
  have hf2 : Fits w (2 ^ j + 2 ^ j) := hfit.of_le (by omega)
  have hfn : Fits w (j + 1) :=
    hfit.of_le (by have := Nat.lt_two_pow_self (n := j + 1); omega)
  unfold powBody
  wram_exec [hp3, hthree, hp2, hj, hone]
  refine ⟨⟨fun r h₁ h₂ h₃ => ?_, by wram_simp [hd], by wram_simp [hone], by wram_simp [hthree],
    by wram_simp [hm], by wram_simp [e3], by wram_simp [e2]⟩, by wram_simp⟩
  wram_simp
  exact hreg r h₁ h₂ h₃

/-- **The powers.** -/
theorem pow_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 178))) {dim : ℕ}
    (hd : x.mem (x.regs px) = dim) (hfit : Fits w (3 ^ dim + 2 ^ dim)) :
    ∃ y, ExecWithin w (powCode (C := C)) x y (5 * dim + 9) ∧ y.regs one = 1 ∧
      y.regs three = 3 ∧ y.regs dd = dim ∧ y.regs p3 = 3 ^ dim ∧ y.regs p2 = 2 ^ dim ∧
      y.regs nn = 3 ^ dim + 2 ^ dim ∧ y.mem = x.mem ∧
      ∀ r : Fin (32 + (C.r + 178)), r.val < 11 → y.regs r = x.regs r := by
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : Fits w 1 := h3.of_le (by norm_num)
  unfold powCode
  wram_exec [hd]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hP₁ : PowInv y₁ dim x.mem (y₁.regs k) y₁ := by
    rw [hk₁]
    subst hy₁
    exact ⟨fun _ _ _ _ => rfl, by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [pow_zero], by wram_simp [pow_zero]⟩
  obtain ⟨y₂, hy₂, ⟨hreg₂, -, -, -, hm₂, hp3, hp2⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := dd) (body := powBody) (PowInv y₁ dim x.mem) (fun y hy => hy.2.1) (pow_step hfit)
    (by omega) hP₁
  rw [hk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hf₂ : Fits w (3 ^ dim + 2 ^ dim) := hfit
  wram_exec [hp3, hp2]
  have e₁ : y₂.regs one = 1 := by rw [hreg₂ one (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have e₂ : y₂.regs three = 3 := by
    rw [hreg₂ three (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have e₃ : y₂.regs dd = dim := by
    rw [hreg₂ dd (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hd]
  refine ⟨by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃], by wram_simp [hp3],
    by wram_simp [hp2], by wram_simp, by wram_simp [hm₂], fun r hr => ?_⟩
  have n₁ : r ≠ nn := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ p3 := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ p2 := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : r ≠ k := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
  have n₆ : r ≠ three := Fin.ne_of_val_ne (by simp; omega)
  have n₇ : r ≠ dd := Fin.ne_of_val_ne (by simp; omega)
  wram_simp
  rw [hreg₂ r n₂ n₃ n₄]
  subst hy₁
  wram_simp

/-- A list of matrices written from a list of elements with inverses. -/
theorem glListAt_of_cells {w : ℕ} {m₁ m₂ : ℕ → ℕ} {q F F' d : ℕ} {l : List (GL (Fin d) ℤ)}
    (hl : GLPairListAt w m₁ q l F) (hlo : ∀ a < F, m₂ a = m₁ a) (hcl : m₂ F = l.length)
    (hcells : ∀ j < l.length, m₂ (F + 1 + j) = m₁ (m₁ (q + 1 + j)))
    (hF' : F + 1 + l.length ≤ F') : TupleTransporterW.GLListAt w m₂ F l F' := by
  refine ⟨hF', hcl, fun j hj => ?_⟩
  rw [hcells j hj]
  exact (((hl.2.2 j hj).2.1).mono_mem hlo).mono (by omega)

/-- **The matrices of `H`.** For elements `H` at `q` (`GLPairListAt`) below the frontier `F`, the
fragment writes at `F` the list of the pointers to their matrices
(`TupleTransporterW.GLListAt`, address in `vw`). -/
theorem view_exec {w : ℕ} (x : Data (32 + (C.r + 178))) {dim : ℕ} {H : List (GL (Fin dim) ℤ)}
    {q F : ℕ} (hq : x.regs ph = q) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hH : GLPairListAt w x.mem q H F) (hfit : Fits w (F + 1 + H.length)) :
    ∃ y, ExecWithin w (viewCode (C := C)) x y (8 * H.length + 9) ∧ y.regs vw = F ∧
      y.regs frontier = F + 1 + H.length ∧
      TupleTransporterW.GLListAt w y.mem F H (F + 1 + H.length) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 178)), r.val < 17 → r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨hqF, hql, hel⟩ := hH
  have hp : ∀ j < H.length, x.mem (q + 1 + j) + 1 < F := fun j hj => (hel j hj).1
  have hfq : Fits w (q + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  unfold viewCode
  wram_exec [hq, hF, hql, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs k = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = Function.update x.mem F H.length := by subst hy₁; rfl
  have y₁sq1 : y₁.regs sq1 = q + 1 := by subst hy₁; wram_simp [hq]
  have y₁sd1 : y₁.regs sd1 = F + 1 := by subst hy₁; wram_simp [hF]
  have y₁n : y₁.regs n = H.length := by subst hy₁; wram_simp [hq, hql]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [hone]
  have hbody : ∀ z : Data (32 + (C.r + 178)),
      ((∀ r : Fin (32 + (C.r + 178)), r ≠ t → r ≠ u → r ≠ k → z.regs r = y₁.regs r) ∧
        (∀ j' < z.regs k, z.mem (F + 1 + j') = x.mem (x.mem (q + 1 + j'))) ∧
        ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + z.regs k) → z.mem a = y₁.mem a) →
      z.regs k < H.length →
      ∃ z', ExecWithin w (viewBody (C := C)) z z' 6 ∧
        ((∀ r : Fin (32 + (C.r + 178)), r ≠ t → r ≠ u → r ≠ k → z'.regs r = y₁.regs r) ∧
          (∀ j' < z.regs k + 1, z'.mem (F + 1 + j') = x.mem (x.mem (q + 1 + j'))) ∧
          ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + (z.regs k + 1)) → z'.mem a = y₁.mem a) ∧
        z'.regs k = z.regs k + 1 := by
    intro z hz hlt
    obtain ⟨j, hj⟩ : ∃ j, z.regs k = j := ⟨_, rfl⟩
    rw [hj] at hz hlt ⊢
    obtain ⟨hreg, hdone, hrest⟩ := hz
    have zsq1 : z.regs sq1 = q + 1 := by rw [hreg sq1 (by simp) (by simp) (by simp), y₁sq1]
    have zsd1 : z.regs sd1 = F + 1 := by rw [hreg sd1 (by simp) (by simp) (by simp), y₁sd1]
    have zone : z.regs one = 1 := by rw [hreg one (by simp) (by simp) (by simp), y₁one]
    have hpj := hp j hlt
    have rP : z.mem (q + 1 + j) = x.mem (q + 1 + j) := by
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega)]
    have rM : z.mem (x.mem (q + 1 + j)) = x.mem (x.mem (q + 1 + j)) := by
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega)]
    have f1 : Fits w (q + 1 + j) := hfit.of_le (by omega)
    have f3 : Fits w (F + 1 + j) := hfit.of_le (by omega)
    have f4 : Fits w (j + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y₁.mem)
      (e := fun j' => x.mem (x.mem (q + 1 + j'))) hdone hrest rfl
    unfold viewBody
    wram_exec [zsq1, hj, rP, rM, zsd1, zone]
    refine ⟨⟨fun r h₁ h₂ h₃ => ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp
      exact hreg r h₁ h₂ h₃
    · wram_simp
      exact hc'
    · wram_simp
      exact hr'
  obtain ⟨z, hz, ⟨hreg, hdone, hrest⟩, -⟩ := ExecWithin.loop_count (index := k) (limit := n)
    (N := H.length) (body := viewBody) (T := 6)
    (fun j z => (∀ r : Fin (32 + (C.r + 178)), r ≠ t → r ≠ u → r ≠ k → z.regs r = y₁.regs r) ∧
      (∀ j' < j, z.mem (F + 1 + j') = x.mem (x.mem (q + 1 + j'))) ∧
      ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + j) → z.mem a = y₁.mem a)
    (fun z hz => (hz.1 n (by simp) (by simp) (by simp)).trans y₁n) hbody
    (by rw [hk₁]; exact Nat.zero_le _)
    ⟨fun r _ _ _ => rfl, fun j' hj' => absurd hj' (by rw [hk₁]; omega), fun a _ => rfl⟩
  rw [hk₁, Nat.sub_zero] at hz
  have hlow : ∀ a < F, z.mem a = x.mem a := fun a ha => by
    rw [hrest a (by omega), em₁, Function.update_of_ne (by omega)]
  refine WP.of_execWithin hz ⟨by omega, ?_, ?_, ?_, hlow, ?_⟩
  · rw [hreg vw (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF]
  · rw [hreg frontier (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF, hq, hql]
  · exact glListAt_of_cells ⟨hqF, hql, hel⟩ hlow
      (by rw [hrest F (by omega), em₁, Function.update_self]) (fun j hj => hdone j hj) le_rfl
  · intro r hr hfr
    have n₁ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ k := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ vw := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ sq1 := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ sd1 := Fin.ne_of_val_ne (by simp; omega)
    rw [hreg r n₁ n₂ n₃]
    subst hy₁
    wram_simp

/-- **The orbit search** (`SearchW` in its bank). -/
theorem search_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 178))) {dim L i F : ℕ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ} {a : GL (Fin dim) ℤ}
    (hF : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hi : x.regs ii = i) (hfi : Fits w i)
    (hV : TupleTransporterW.GLListAt w x.mem (x.regs vw) H F)
    (hx : IntVecAt w x.mem (x.regs px) xv F) (hy : IntVecAt w x.mem (x.regs py) yv F)
    (ha : GLPairAt w x.mem (x.regs pa) a F)
    (hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hLa : ∀ r c, digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + SearchW.alloc dim L H.length)) :
    ∃ y, ExecWithin w (searchCode (C := C)) x y (SearchW.time dim L H.length + 12) ∧
      y.regs gens = F ∧ PermListAt w y.mem F (H.map (comb i xv)) (y.regs frontier) ∧
      (match search i xv yv a H with
        | none => y.regs t = 0
        | some e => y.regs t = 1 ∧ SLPAt y.mem (y.regs prog) e.2 (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + SearchW.alloc dim L H.length ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 178)), r.val < 18 → r ≠ frontier → y.regs r = x.regs r := by
  unfold searchCode
  wram_exec [hF, hbeta, hhalf, hi]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ sPh := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sPx := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ sPy := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sPa := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sIi := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ sBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ sHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ sFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hgens₂, hS₂, -, hmatch₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, hout₂⟩ :=
    SearchW.exec_rename (sbank C) (bank_injective _) hw x₁ (dim := dim) (i := i) (L := L)
      (f := F) (H := H) (xv := xv) (yv := yv) (a := a)
      (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs sFr = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs sIi = i; subst hx₁; wram_simp [hi]) hfi
      (by show TupleTransporterW.GLListAt w x₁.mem (x₁.regs sPh) H F
          rw [em₁]; subst hx₁; wram_simp; exact hV)
      (by show IntVecAt w x₁.mem (x₁.regs sPx) xv F; rw [em₁]; subst hx₁; wram_simp; exact hx)
      (by show IntVecAt w x₁.mem (x₁.regs sPy) yv F; rw [em₁]; subst hx₁; wram_simp; exact hy)
      (by show GLPairAt w x₁.mem (x₁.regs sPa) a F; rw [em₁]; subst hx₁; wram_simp; exact ha)
      hLH hLx hLy hLa hfit
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs sFr = F' := ⟨_, rfl⟩
  have hgens₂' : y₂.regs sGens = F := hgens₂
  have hS₂' : PermListAt w y₂.mem F (H.map (comb i xv)) F₂ := by rw [← hF₂]; exact hS₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SearchW.alloc dim L H.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → y₂.regs r = x.regs r :=
    fun r hr => (hout₂ r fun j => bank_ne _ j hr).trans (g₁ r hr)
  have hmem₂' : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hF₂, hgens₂']
  refine ⟨by wram_simp, by wram_simp; exact hS₂', ?_, by wram_simp; exact hlo₂',
    by wram_simp; exact hhi₂', fun c hc => by wram_simp; exact hmem₂' c hc, fun r hr hfr => ?_⟩
  · cases hs : search i xv yv a H with
    | none =>
      rw [hs] at hmatch₂
      have h₀ : y₂.regs sFound = 0 := hmatch₂
      wram_simp [h₀]
    | some e =>
      rw [hs] at hmatch₂
      obtain ⟨h₁, -, h₂, -⟩ := hmatch₂
      have h₁' : y₂.regs sFound = 1 := h₁
      have h₂' : SLPAt y₂.mem (y₂.regs sProg) e.2 F₂ := by rw [← hF₂]; exact h₂
      exact ⟨by wram_simp [h₁'], by wram_simp; exact h₂'⟩
  · have n₁ : r ≠ prog := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gens := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact k₂ r (by omega)

/-- **The new representative and the next stabilizer** (`NewRepW` and `StabGensW` in the
bank). -/
theorem found_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 178)))
    {dim L i F : ℕ} {H : List (GL (Fin dim) ℤ)} {xv : Fin dim → ℤ} {a : GL (Fin dim) ℤ}
    {P : SLP}
    (hF : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hdd : x.regs dd = dim) (hnn : x.regs nn = 3 ^ dim + 2 ^ dim) (hp3 : x.regs p3 = 3 ^ dim)
    (hone : x.regs one = 1)
    (ha : GLPairAt w x.mem (x.regs pa) a F) (hH : GLPairListAt w x.mem (x.regs ph) H F)
    (hP : SLPAt x.mem (x.regs prog) P F)
    (hS : PermListAt w x.mem (x.regs gens) (H.map (comb i xv)) F)
    (hLa : ∀ r c, digitLen w (a.1 r c).natAbs ≤ L ∧ digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hPlen : P.length ≤ 2 * (3 ^ dim + 2 ^ dim))
    (hfit : Fits w (F + NewRepW.alloc dim L (2 * (3 ^ dim + 2 ^ dim)) +
      StabGensW.alloc C (3 ^ dim + 2 ^ dim) dim L H.length)) :
    ∃ y, ExecWithin w (foundCode C) x y
        (NewRepW.time dim L (2 * (3 ^ dim + 2 ^ dim)) +
          StabGensW.time C (3 ^ dim + 2 ^ dim) dim L H.length + 19) ∧
      y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) (a * SLP.eval H P) (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs rh) (stabGens O i xv H) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NewRepW.alloc dim L (2 * (3 ^ dim + 2 ^ dim)) +
        StabGensW.alloc C (3 ^ dim + 2 ^ dim) dim L H.length ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 178)), r.val < 7 → y.regs r = x.regs r := by
  have htm := StabGensW.evTime_mono dim L hPlen
  have hea := StabGensW.evAlloc_mono dim L hPlen
  have hNt : NewRepW.time dim L P.length ≤ NewRepW.time dim L (2 * (3 ^ dim + 2 ^ dim)) := by
    unfold NewRepW.time; omega
  have hNa : NewRepW.alloc dim L P.length ≤ NewRepW.alloc dim L (2 * (3 ^ dim + 2 ^ dim)) := by
    unfold NewRepW.alloc; omega
  unfold foundCode
  wram_exec [hF, hdd, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ nPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ nPh := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ nPp := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ nDd := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ nBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ nFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hR₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, hout₂⟩ :=
    NewRepW.exec_rename (nbank C) (bank_injective _) hw x₁ (dim := dim) (L := L) (a := a)
      (H := H) (P := P) (f := F)
      (by show x₁.regs nFr = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs nDd = dim; subst hx₁; wram_simp [hdd])
      (by show x₁.regs nBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show GLPairAt w x₁.mem (x₁.regs nPa) a F; rw [em₁]; subst hx₁; wram_simp; exact ha)
      (by show GLPairListAt w x₁.mem (x₁.regs nPh) H F; rw [em₁]; subst hx₁; wram_simp
          exact hH)
      (by show SLPAt x₁.mem (x₁.regs nPp) P F; rw [em₁]; subst hx₁; wram_simp; exact hP)
      hLa hL (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs nFr = F' := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₂.regs nRes = p := ⟨_, rfl⟩
  have hR₂' : GLPairAt w y₂.mem R₁ (a * SLP.eval H P) F₁ := by rw [← hR₁, ← hF₁]; exact hR₂
  have hlo₂' : F ≤ R₁ := by rw [← hR₁]; exact hlo₂
  have hF₁lo : F ≤ F₁ := by have := hR₂'.1; omega
  have hhi₂' : F₁ ≤ F + NewRepW.alloc dim L P.length := by rw [← hF₁]; exact hhi₂
  have k₂ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → y₂.regs r = x.regs r :=
    fun r hr => (hout₂ r fun j => bank_ne _ j hr).trans (g₁ r hr)
  have hmem₂' : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂gens : y₂.regs gens = x.regs gens := k₂ gens (by simp)
  have y₂ph : y₂.regs ph = x.regs ph := k₂ ph (by simp)
  have y₂nn : y₂.regs nn = 3 ^ dim + 2 ^ dim := (k₂ nn (by simp)).trans hnn
  have y₂p3 : y₂.regs p3 = 3 ^ dim := (k₂ p3 (by simp)).trans hp3
  have y₂dd : y₂.regs dd = dim := (k₂ dd (by simp)).trans hdd
  have y₂beta : y₂.regs beta = radix w := (k₂ beta (by simp)).trans hbeta
  have y₂half : y₂.regs half = w / 2 := (k₂ half (by simp)).trans hhalf
  have y₂one : y₂.regs one = 1 := (k₂ one (by simp)).trans hone
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hF₁, hR₁, y₂gens, y₂ph, y₂nn, y₂p3, y₂dd, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → r ≠ frontier → r ≠ ra →
      x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ gPs := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gPh := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gNn := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ gBp := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ gDd := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ gHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ gFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₃
    wram_simp
  have x₃ra : x₃.regs ra = R₁ := by subst hx₃; wram_simp
  have hSF : PermListAt w x₃.mem (x₃.regs gPs) (H.map (comb i xv)) F₁ := by
    rw [em₃, show x₃.regs gPs = x.regs gens by subst hx₃; wram_simp [y₂gens]]
    exact (hS.mono_mem hmem₂').mono hF₁lo
  have hHF : GLPairListAt w x₃.mem (x₃.regs gPh) H F₁ := by
    rw [em₃, show x₃.regs gPh = x.regs ph by subst hx₃; wram_simp [y₂ph]]
    exact (hH.mono_mem hmem₂').mono hF₁lo
  obtain ⟨y₄, hy₄, ⟨hR₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩ :=
    ExecWithin.rename_post (f := gbank C) (bank_injective _)
      (StabGensW.exec_stabGens C hw (x₃.comap (gbank C)) (dim := dim) (L := L) (i := i)
        (xv := xv) (H := H) (f := F₁)
        (by show x₃.regs gFr = F₁; subst hx₃; wram_simp)
        (by show x₃.regs gNn = 3 ^ dim + 2 ^ dim; subst hx₃; wram_simp)
        (by show x₃.regs gBp = 3 ^ dim; subst hx₃; wram_simp)
        (by show x₃.regs gDd = dim; subst hx₃; wram_simp)
        (by show x₃.regs gBeta = radix w; subst hx₃; wram_simp)
        (by show x₃.regs gHalf = w / 2; subst hx₃; wram_simp)
        hSF hHF hL (hfit.of_le (by omega)))
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₄.regs gFr = F' := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₄.regs gRes = p := ⟨_, rfl⟩
  have hR₄' : GLPairListAt w y₄.mem R₂ (stabGens O i xv H) F₂ := by
    rw [← hR₂, ← hF₂]; exact hR₄
  have hlo₄' : F₁ ≤ R₂ := by rw [← hR₂]; exact hlo₄
  have hF₂lo : F₁ ≤ F₂ := by have := hR₄'.1; omega
  have hhi₄' : F₂ ≤ F₁ + StabGensW.alloc C (3 ^ dim + 2 ^ dim) dim L H.length := by
    rw [← hF₂]; exact hhi₄
  have hmem₄₀ : ∀ c < F₁, y₄.mem c = x₃.mem c := hmem₄
  have hmem₄' : ∀ c < F₁, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄₀ c hc, em₃]
  have k₄ : ∀ r : Fin (32 + (C.r + 178)), r.val < 32 → y₄.regs r = x₃.regs r :=
    fun r hr => hout₄ r fun j => bank_ne _ j hr
  have y₄ra : y₄.regs ra = R₁ := (k₄ ra (by simp)).trans x₃ra
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp), g₃ one (by simp) (by simp) (by simp), y₂one]
  refine WP.of_execWithin hy₄ ?_
  wram_exec [hF₂, hR₂, y₄one]
  refine ⟨by wram_simp, ?_, by wram_simp; exact hR₄', by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun r hr => ?_⟩
  · wram_simp
    rw [y₄ra]
    exact (hR₂'.mono_mem hmem₄').mono hF₂lo
  · wram_simp
    rw [hmem₄' c (by omega), hmem₂' c hc]
  · have n₁ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₄ r (by omega), g₃ r (by omega) n₁ n₄, k₂ r (by omega)]

set_option maxHeartbeats 1000000 in
/-- **One lifting step of Lemma 11 on the word RAM** (refines `TwoAdic.step`). For `w ≥ 2`, the
radix in `beta`, `w / 2` in `half`, the level `i` in `ii` (fitting a word), the representative `a`
with its inverse at `pa` (`GLPairAt`), the generators `H` at `ph` (`GLPairListAt`) and the vectors
`x`, `y` at `px`, `py` (`IntVecAt`), all below the frontier `f`, a subgroup `G` containing `a` and
`H` whose elements have entries of at most `L` digits, entries of `x` and `y` of at most `L`
digits, and `f + alloc C d L |H|` fitting a word, the program computes `3^d` and `2^d`, the list of
the matrices of `H`, runs the orbit search (`SearchW`), and, if the target lift is found, the new
representative `a · SLP.eval H e.2` (`NewRepW`) and the generators `stabGens O i x H` of the next
stabilizer (`StabGensW`, calling the membership code `C`). It sets `ok = 0` if
`TwoAdic.step O i x y a H = none`, and otherwise `ok = 1` with the pair in `ra` (`GLPairAt`) and
`rh` (`GLPairListAt`), within `time C d L |H|` instructions. All new cells lie in
`[f, f + alloc C d L |H|)`; memory below `f` and the registers `pa`, `ph`, `px`, `py`, `ii`,
`beta`, `half` (the registers below `7`) are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (C.r + 178)))
    {dim L i f : ℕ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hi : x.regs ii = i) (hfi : Fits w i)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C dim L H.length)) :
    ∃ y, ExecWithin w (program C) x y (time C dim L H.length) ∧
      (match TwoAdic.step O i xv yv a H with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C dim L H.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (C.r + 178)), r.val < 7 → y.regs r = x.regs r := by
  have hxd : x.mem (x.regs px) = dim := hx.2.1
  have hal : alloc C dim L H.length = (1 + H.length) + SearchW.alloc dim L H.length +
      NewRepW.alloc dim L (2 * (3 ^ dim + 2 ^ dim)) +
      StabGensW.alloc C (3 ^ dim + 2 ^ dim) dim L H.length := rfl
  have htm : time C dim L H.length = (5 * dim + 9) + (8 * H.length + 9) +
      (SearchW.time dim L H.length + 12) + (NewRepW.time dim L (2 * (3 ^ dim + 2 ^ dim)) +
        StabGensW.time C (3 ^ dim + 2 ^ dim) dim L H.length + 21) := rfl
  have hOT : 3 ^ dim + 2 ^ dim ≤ SearchW.alloc dim L H.length := by
    have h₁ : 3 ^ dim + 2 ^ dim ≤ OrbitTransversalW.alloc (3 ^ dim + 2 ^ dim) := by
      rw [OrbitTransversalW.alloc_eq]; omega
    unfold SearchW.alloc
    omega
  have hN : Fits w (3 ^ dim + 2 ^ dim) := hfit.of_le (by omega)
  have hcl : Subgroup.closure {u | u ∈ H} ≤ G := (Subgroup.closure_le G).2 fun h hh => hHG h hh
  have hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L :=
    fun g hg => hG g (hcl hg)
  have hLH : ∀ g ∈ H, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L := fun g hg => hG g (hHG g hg)
  have hLa : ∀ r c, digitLen w (a.1 r c).natAbs ≤ L ∧ digitLen w (a⁻¹.1 r c).natAbs ≤ L :=
    fun r c => ⟨hG a haG r c, hG a⁻¹ (G.inv_mem haG) r c⟩
  -- the powers
  obtain ⟨y₁, hy₁, e₁one, -, e₁dd, e₁p3, -, e₁nn, e₁mem, e₁reg⟩ := pow_exec hw x hxd hN
  -- the matrices of `H`
  obtain ⟨y₂, hy₂, e₂vw, e₂fr, e₂V, e₂mem, e₂reg⟩ := view_exec y₁ (H := H) (q := x.regs ph)
    (F := f) (e₁reg ph (by simp)) (by rw [e₁reg frontier (by simp), hf]) e₁one
    (by rw [e₁mem]; exact hH) (hfit.of_le (by omega))
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [e₂mem c hc, e₁mem]
  have r₂ : ∀ r : Fin (32 + (C.r + 178)), r.val < 11 → r ≠ frontier → y₂.regs r = x.regs r :=
    fun r hr hfr => (e₂reg r (by omega) hfr).trans (e₁reg r hr)
  have y₂one : y₂.regs one = 1 := (e₂reg one (by simp) (by simp)).trans e₁one
  have y₂dd : y₂.regs dd = dim := (e₂reg dd (by simp) (by simp)).trans e₁dd
  have y₂p3 : y₂.regs p3 = 3 ^ dim := (e₂reg p3 (by simp) (by simp)).trans e₁p3
  have y₂nn : y₂.regs nn = 3 ^ dim + 2 ^ dim := (e₂reg nn (by simp) (by simp)).trans e₁nn
  -- the orbit search
  obtain ⟨y₃, hy₃, e₃gens, e₃S, e₃match, e₃lo, e₃hi, e₃mem, e₃reg⟩ := search_exec hw y₂
    (dim := dim) (L := L) (i := i) (F := f + 1 + H.length) (H := H) (xv := xv) (yv := yv)
    (a := a) e₂fr (by rw [r₂ beta (by simp) (by simp)]; exact hbeta)
    (by rw [r₂ half (by simp) (by simp)]; exact hhalf) (by rw [r₂ ii (by simp) (by simp)]; exact hi)
    hfi (by rw [e₂vw]; exact e₂V)
    (by rw [r₂ px (by simp) (by simp)]; exact (hx.mono_mem m₂).mono (by omega))
    (by rw [r₂ py (by simp) (by simp)]; exact (hy.mono_mem m₂).mono (by omega))
    (by rw [r₂ pa (by simp) (by simp)]; exact (ha.mono_mem m₂).mono (by omega))
    hLH hLx hLy (fun r c => (hLa r c).2) (hfit.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₃] at e₃S e₃lo e₃hi
  have m₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [e₃mem c (by omega), m₂ c hc]
  have r₃ : ∀ r : Fin (32 + (C.r + 178)), r.val < 11 → r ≠ frontier → y₃.regs r = x.regs r :=
    fun r hr hfr => (e₃reg r (by omega) hfr).trans (r₂ r hr hfr)
  have y₃one : y₃.regs one = 1 := (e₃reg one (by simp) (by simp)).trans y₂one
  have h0 : Fits w 0 := hN.of_le (Nat.zero_le _)
  cases hs : search i xv yv a H with
  | none =>
    rw [hs] at e₃match
    have hstep := step_eq_none_of_search_eq_none O hs
    have hc : ¬(Cond.eq t one).Holds y₃ := by
      rw [Cond.holds_eq, e₃match, y₃one]
      omega
    refine ⟨y₃.set ok 0, ?_, ?_, ?_, ?_, fun c hc => ?_, fun r hr => ?_⟩
    · exact (hy₁.seq (hy₂.seq (hy₃.seq (ExecWithin.branch_neg hc (ExecWithin.const h0))))).mono
        (by rw [htm]; omega)
    · rw [hstep]
      show (y₃.set ok 0).regs ok = 0
      wram_simp
    · wram_simp [hF₃]
      omega
    · wram_simp [hF₃]
      omega
    · wram_simp
      exact m₃ c hc
    · have n₁ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact r₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega))
  | some e =>
    rw [hs] at e₃match
    obtain ⟨e₃t, e₃P⟩ := e₃match
    rw [hF₃] at e₃P
    have hstep := step_eq_of_search_eq_some O hs
    have hPlen := length_of_search_eq_some hs
    have hc : (Cond.eq t one).Holds y₃ := by rw [Cond.holds_eq, e₃t, y₃one]
    obtain ⟨y₄, hy₄, e₄ok, e₄R, e₄H, e₄lo, e₄hi, e₄mem, e₄reg⟩ := found_exec C hw y₃
      (dim := dim) (L := L) (i := i) (F := F₃) (H := H) (xv := xv) (a := a) (P := e.2) hF₃
      (by rw [r₃ beta (by simp) (by simp)]; exact hbeta)
      (by rw [r₃ half (by simp) (by simp)]; exact hhalf)
      ((e₃reg dd (by simp) (by simp)).trans y₂dd) ((e₃reg nn (by simp) (by simp)).trans y₂nn)
      ((e₃reg p3 (by simp) (by simp)).trans y₂p3) y₃one
      (by rw [r₃ pa (by simp) (by simp)]; exact (ha.mono_mem m₃).mono (by omega))
      (by rw [r₃ ph (by simp) (by simp)]; exact (hH.mono_mem m₃).mono (by omega))
      e₃P (by rw [e₃gens]; exact e₃S) hLa hL hPlen (hfit.of_le (by omega))
    refine ⟨y₄, ?_, ?_, by omega, by omega, fun c hc => ?_, fun r hr => ?_⟩
    · exact (hy₁.seq (hy₂.seq (hy₃.seq (ExecWithin.branch_pos hc hy₄)))).mono
        (by rw [htm]; omega)
    · rw [hstep]
      exact ⟨e₄ok, e₄R, e₄H⟩
    · rw [e₄mem c (by omega), m₃ c hc]
    · rw [e₄reg r hr, r₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega))]

/-- **One lifting step on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (32 + (C.r + 178)) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {dim L i f : ℕ}
    {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ} {H : List (GL (Fin dim) ℤ)}
    {xv yv : Fin dim → ℤ}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hi : x.regs (gr ii) = i) (hfi : Fits w i)
    (ha : GLPairAt w x.mem (x.regs (gr pa)) a f) (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f) (hy : IntVecAt w x.mem (x.regs (gr py)) yv f)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hfit : Fits w (f + alloc C dim L H.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C dim L H.length) ∧
      (match TwoAdic.step O i xv yv a H with
        | none => y.regs (gr ok) = 0
        | some p => y.regs (gr ok) = 1 ∧ GLPairAt w y.mem (y.regs (gr ra)) p.1 (y.regs (gr frontier)) ∧
            GLPairListAt w y.mem (y.regs (gr rh)) p.2 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C dim L H.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (C.r + 178)), r.val < 7 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hf hbeta hhalf hi hfi ha hH hx hy hG haG hHG hLx hLy hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- `SearchW.time` grows with the number of generators. -/
theorem searchTime_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SearchW.time d L a ≤ SearchW.time d L b := by
  unfold SearchW.time CombListW.time OrbitTransversalW.time
  have h₁ := Nat.mul_le_mul_right (CombW.time d L + 16) h
  have h₂ := Nat.mul_le_mul_right (49 * (3 ^ d + 2 ^ d) + 111)
    (Nat.mul_le_mul_left (3 ^ d + 2 ^ d) h)
  omega

/-- `SearchW.alloc` grows with the number of generators. -/
theorem searchAlloc_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SearchW.alloc d L a ≤ SearchW.alloc d L b := by
  unfold SearchW.alloc CombListW.alloc
  have h₁ := Nat.mul_le_mul_right (CombW.alloc d L) h
  omega

/-- `StabGensW.time` grows with the number of generators. -/
theorem stabTime_mono (C : MembershipCode O) (N d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    StabGensW.time C N d L a ≤ StabGensW.time C N d L b := by
  unfold StabGensW.time StabGensW.timeA StabGensW.timeB StabGensW.timeC PermProgToListW.time
  have hN : N * a ≤ N * b := Nat.mul_le_mul_left N h
  have h₁ := StabGensW.pruneTime_mono C N h
  have h₂ := StabGensW.pruneTime_mono C N hN
  have h₃ := StabGensW.schTime_mono N h
  have h₄ := StabGensW.p3Time_mono d L hN
  have h₅ := StabGensW.pruneTime_mono C (3 ^ d) hN
  have h₆ := Nat.mul_le_mul_right (SLPEvalGLW.time d L (4 * N + 4) + 23) hN
  omega

/-- `StabGensW.alloc` grows with the number of generators. -/
theorem stabAlloc_mono (C : MembershipCode O) (N d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    StabGensW.alloc C N d L a ≤ StabGensW.alloc C N d L b := by
  unfold StabGensW.alloc StabGensW.allocA StabGensW.allocB StabGensW.allocC
  have hN : N * a ≤ N * b := Nat.mul_le_mul_left N h
  have h₁ := StabGensW.pruneAlloc_mono C N h
  have h₂ := StabGensW.pruneAlloc_mono C N hN
  have h₃ := StabGensW.schAlloc_mono N h
  have h₄ := StabGensW.p3Alloc_mono d hN
  have h₅ := StabGensW.pruneAlloc_mono C (3 ^ d) hN
  have h₆ := Nat.mul_le_mul_right (SLPEvalGLW.alloc d L (4 * N + 4)) hN
  omega

/-- The instruction bound of a step grows with the number of generators. -/
theorem time_mono (C : MembershipCode O) (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    time C d L a ≤ time C d L b := by
  unfold time
  have h₁ := searchTime_mono d L h
  have h₂ := stabTime_mono C (3 ^ d + 2 ^ d) d L h
  omega

/-- The cells of a step grow with the number of generators. -/
theorem alloc_mono (C : MembershipCode O) (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    alloc C d L a ≤ alloc C d L b := by
  unfold alloc
  have h₁ := searchAlloc_mono d L h
  have h₂ := stabAlloc_mono C (3 ^ d + 2 ^ d) d L h
  omega

end TwoAdicStepW

/-! ### Iterating the step -/

namespace TwoAdicIterW

open Algorithm Algorithm.TwoAdic TupleTransporterW

/-- **`iter` from the right**: `n + 1` steps are `n` steps followed by the step at level
`i + n`. -/
theorem iter_succ_right (O : MembershipOracle) {d : ℕ} (x y : Fin d → ℤ) (n : ℕ) :
    ∀ (i : ℕ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)),
      TwoAdic.iter O x y (n + 1) i a H =
        (TwoAdic.iter O x y n i a H).bind fun p => TwoAdic.step O (i + n) x y p.1 p.2 := by
  induction n with
  | zero =>
    intro i a H
    rw [TwoAdic.iter, TwoAdic.iter, Option.bind_some, Nat.add_zero]
    cases TwoAdic.step O i x y a H <;> rfl
  | succ n ih =>
    intro i a H
    rw [TwoAdic.iter, TwoAdic.iter]
    cases TwoAdic.step O i x y a H with
    | none => rfl
    | some p =>
      rw [Option.bind_some, Option.bind_some, ih (i + 1) p.1 p.2,
        show i + 1 + n = i + (n + 1) by omega]

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the initial representative `a` (`GLPairAt`; preserved). -/
abbrev pa : Fin (32 + (32 + (C.r + 178))) := ⟨0, by omega⟩
/-- The address of the initial generators `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (C.r + 178))) := ⟨1, by omega⟩
/-- The address of `x` (`IntVecAt`; preserved). -/
abbrev px : Fin (32 + (32 + (C.r + 178))) := ⟨2, by omega⟩
/-- The address of `y` (`IntVecAt`; preserved). -/
abbrev py : Fin (32 + (32 + (C.r + 178))) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (C.r + 178))) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (C.r + 178))) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (C.r + 178))) := ⟨6, by omega⟩
/-- The number of steps (preserved). -/
abbrev nn : Fin (32 + (32 + (C.r + 178))) := ⟨7, by omega⟩
/-- Output: `1` if the iteration returns a pair, `0` if it returns `none`. -/
abbrev ok : Fin (32 + (32 + (C.r + 178))) := ⟨8, by omega⟩
/-- Output (and current state): the address of the representative (`GLPairAt`). -/
abbrev ra : Fin (32 + (32 + (C.r + 178))) := ⟨9, by omega⟩
/-- Output (and current state): the address of the generators (`GLPairListAt`). -/
abbrev rh : Fin (32 + (32 + (C.r + 178))) := ⟨10, by omega⟩
/-- The level (the loop index). -/
abbrev ii : Fin (32 + (32 + (C.r + 178))) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (32 + (C.r + 178))) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (32 + (C.r + 178))) := ⟨13, by omega⟩

/-- The bank of `TwoAdicStepW`. -/
abbrev sbank (C : MembershipCode O) : Fin (32 + (C.r + 178)) → Fin (32 + (32 + (C.r + 178))) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `TwoAdicStepW.pa`. -/
abbrev qPa : Fin (32 + (32 + (C.r + 178))) := ⟨32, by omega⟩
/-- Bank register `TwoAdicStepW.ph`. -/
abbrev qPh : Fin (32 + (32 + (C.r + 178))) := ⟨33, by omega⟩
/-- Bank register `TwoAdicStepW.px`. -/
abbrev qPx : Fin (32 + (32 + (C.r + 178))) := ⟨34, by omega⟩
/-- Bank register `TwoAdicStepW.py`. -/
abbrev qPy : Fin (32 + (32 + (C.r + 178))) := ⟨35, by omega⟩
/-- Bank register `TwoAdicStepW.ii`. -/
abbrev qIi : Fin (32 + (32 + (C.r + 178))) := ⟨36, by omega⟩
/-- Bank register `TwoAdicStepW.beta`. -/
abbrev qBeta : Fin (32 + (32 + (C.r + 178))) := ⟨37, by omega⟩
/-- Bank register `TwoAdicStepW.half`. -/
abbrev qHalf : Fin (32 + (32 + (C.r + 178))) := ⟨38, by omega⟩
/-- Bank register `TwoAdicStepW.frontier`. -/
abbrev qFr : Fin (32 + (32 + (C.r + 178))) := ⟨39, by omega⟩
/-- Bank register `TwoAdicStepW.ok`. -/
abbrev qOk : Fin (32 + (32 + (C.r + 178))) := ⟨40, by omega⟩
/-- Bank register `TwoAdicStepW.ra`. -/
abbrev qRa : Fin (32 + (32 + (C.r + 178))) := ⟨41, by omega⟩
/-- Bank register `TwoAdicStepW.rh`. -/
abbrev qRh : Fin (32 + (32 + (C.r + 178))) := ⟨42, by omega⟩

/-- One level: while the coset is nonempty, run the step (`TwoAdicStepW`) on the current pair. -/
def body (C : MembershipCode O) : Code .standard (32 + (32 + (C.r + 178))) := ram[
  if ok = one then [
    qPa ← ra; qPh ← rh; qPx ← px; qPy ← py; qIi ← ii; qBeta ← beta; qHalf ← half;
    qFr ← frontier;
    ⟪(TwoAdicStepW.program C).rename (sbank C)⟫;
    frontier ← qFr; ok ← qOk; ra ← qRa; rh ← qRh ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The levels `0, …, n - 1`. -/
def loop (C : MembershipCode O) : Code .standard (32 + (32 + (C.r + 178))) :=
  .loop (.lt ii nn) (body C)

/-- **`n` lifting steps** (`TwoAdic.iter O x y n 0 a H`). -/
def program (C : MembershipCode O) : Code .standard (32 + (32 + (C.r + 178))) := ram[
  one ← #1; ok ← #1; ra ← pa; rh ← ph; ii ← #0; ⟪loop C⟫ ]

/-- The instruction bound for `n` steps with at most `s` generators. -/
def time (C : MembershipCode O) (d L n s : ℕ) : ℕ := n * (TwoAdicStepW.time C d L s + 16) + 7

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (d L n s : ℕ) : ℕ := n * TwoAdicStepW.alloc C d L s

/-- The invariant after `j` levels. -/
def Inv (C : MembershipCode O) (w : ℕ) (x₀ : Data (32 + (32 + (C.r + 178)))) {dim : ℕ}
    (G : Subgroup (GL (Fin dim) ℤ)) (xv yv : Fin dim → ℤ) (a : GL (Fin dim) ℤ)
    (H : List (GL (Fin dim) ℤ)) (f A s j : ℕ) (z : Data (32 + (32 + (C.r + 178)))) : Prop :=
  (∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 8 → r ≠ frontier → z.regs r = x₀.regs r) ∧
    z.regs one = 1 ∧ f ≤ z.regs frontier ∧ z.regs frontier ≤ f + j * A ∧
    (∀ c < f, z.mem c = x₀.mem c) ∧
    match TwoAdic.iter O xv yv j 0 a H with
    | none => z.regs ok = 0
    | some p => z.regs ok = 1 ∧ GLPairAt w z.mem (z.regs ra) p.1 (z.regs frontier) ∧
        GLPairListAt w z.mem (z.regs rh) p.2 (z.regs frontier) ∧ p.1 ∈ G ∧
        (∀ h ∈ p.2, h ∈ G) ∧ p.2.length ≤ s

set_option maxHeartbeats 1000000 in
/-- One level. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x₀ : Data (32 + (32 + (C.r + 178)))) {dim L n s f : ℕ} {G : Subgroup (GL (Fin dim) ℤ)}
    {a : GL (Fin dim) ℤ} {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hx : IntVecAt w x₀.mem (x₀.regs px) xv f) (hy : IntVecAt w x₀.mem (x₀.regs py) yv f)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + n * TwoAdicStepW.alloc C dim L s))
    (z : Data (32 + (32 + (C.r + 178))))
    (hz : Inv C w x₀ G xv yv a H f (TwoAdicStepW.alloc C dim L s) s (z.regs ii) z)
    (hlt : z.regs ii < n) :
    ∃ z', ExecWithin w (body C) z z' (TwoAdicStepW.time C dim L s + 14) ∧
      Inv C w x₀ G xv yv a H f (TwoAdicStepW.alloc C dim L s) s (z.regs ii + 1) z' ∧
      z'.regs ii = z.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, z.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hz hlt ⊢
  obtain ⟨A, hA⟩ : ∃ A, TwoAdicStepW.alloc C dim L s = A := ⟨_, rfl⟩
  rw [hA] at hz hfit ⊢
  obtain ⟨hreg, hone, hlo, hhi, hmem, hmatch⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F, z.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hmatch
  have hA1 : 1 ≤ A := by rw [← hA]; unfold TwoAdicStepW.alloc; omega
  have hjA : (j + 1) * A ≤ n * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hnA : n ≤ n * A := Nat.le_mul_of_pos_right n hA1
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hiter := iter_succ_right O xv yv j 0 a H
  rw [Nat.zero_add] at hiter
  have zbeta : z.regs beta = radix w := (hreg beta (by simp) (by simp)).trans hbeta
  have zhalf : z.regs half = w / 2 := (hreg half (by simp) (by simp)).trans hhalf
  have zpx : z.regs px = x₀.regs px := hreg px (by simp) (by simp)
  have zpy : z.regs py = x₀.regs py := hreg py (by simp) (by simp)
  cases hit : TwoAdic.iter O xv yv j 0 a H with
  | none =>
    rw [hit] at hmatch
    rw [hit, Option.bind_none] at hiter
    unfold body
    wram_exec [hmatch, hone, hj]
    refine ⟨⟨fun r hr hfr => ?_, by wram_simp [hone], by wram_simp [hF]; exact hlo,
      by wram_simp [hF]; omega, fun c hc => by wram_simp; exact hmem c hc, ?_⟩, by wram_simp⟩
    · have n₁ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact hreg r hr hfr
    · rw [hiter]
      show (((z.set t (z.regs t)).set ii (j + 1))).regs ok = 0
      wram_simp [hmatch]
  | some p =>
    rw [hit] at hmatch
    rw [hit, Option.bind_some] at hiter
    obtain ⟨hok, hpa, hph, hpG, hpHG, hplen⟩ := hmatch
    have htm := TwoAdicStepW.time_mono C dim L hplen
    have hal := TwoAdicStepW.alloc_mono C dim L hplen
    rw [hA] at hal
    have hfj' : Fits w j := hfj.of_le (by omega)
    unfold body
    wram_exec [hok, hone, hj, hF, zbeta, zhalf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
    have g₁ : ∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 32 → x₁.regs r = z.regs r := by
      intro r hr
      have n₁ : r ≠ qPa := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ qPh := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ qPx := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ qPy := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ qIi := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ qFr := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁
      wram_simp
    have hmF : ∀ c < f, z.mem c = x₀.mem c := hmem
    obtain ⟨y₂, hy₂, hmatch₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩ :=
      TwoAdicStepW.exec_rename C (sbank C) (TwoAdicStepW.bank_injective _) hw x₁
        (dim := dim) (L := L) (i := j) (f := F) (G := G) (a := p.1) (H := p.2) (xv := xv)
        (yv := yv)
        (by show x₁.regs qFr = F; subst hx₁; wram_simp [hF])
        (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp [zbeta])
        (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp [zhalf])
        (by show x₁.regs qIi = j; subst hx₁; wram_simp [hj]) hfj'
        (by show GLPairAt w x₁.mem (x₁.regs qPa) p.1 F; rw [em₁]; subst hx₁; wram_simp
            exact hpa)
        (by show GLPairListAt w x₁.mem (x₁.regs qPh) p.2 F; rw [em₁]; subst hx₁; wram_simp
            exact hph)
        (by show IntVecAt w x₁.mem (x₁.regs qPx) xv F; rw [em₁]; subst hx₁; wram_simp
            rw [zpx]; exact (hx.mono_mem hmF).mono hlo)
        (by show IntVecAt w x₁.mem (x₁.regs qPy) yv F; rw [em₁]; subst hx₁; wram_simp
            rw [zpy]; exact (hy.mono_mem hmF).mono hlo)
        hG hpG hpHG hLx hLy (hfit.of_le (by omega))
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs qFr = F' := ⟨_, rfl⟩
    have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F + TwoAdicStepW.alloc C dim L p.2.length := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 32 → y₂.regs r = z.regs r :=
      fun r hr => (hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr).trans (g₁ r hr)
    have y₂ii : y₂.regs ii = j := (k₂ ii (by simp)).trans hj
    have y₂one : y₂.regs one = 1 := (k₂ one (by simp)).trans hone
    refine WP.of_execWithin hy₂ ?_
    wram_exec [hF₂, y₂ii, y₂one]
    refine ⟨⟨fun r hr hfr => ?_, by wram_simp [y₂one], by wram_simp; omega, by wram_simp; omega,
      fun c hc => ?_, ?_⟩, by wram_simp⟩
    · have n₁ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₂ r (by omega)]
      exact hreg r hr hfr
    · wram_simp
      rw [hmem₂ c (by omega), em₁]
      exact hmem c hc
    · rw [hiter]
      cases hs : TwoAdic.step O j xv yv p.1 p.2 with
      | none =>
        rw [hs] at hmatch₂
        have h₀ : y₂.regs qOk = 0 := hmatch₂
        show (((((y₂.set frontier F₂).set ok (y₂.regs qOk)).set ra (y₂.regs qRa)).set rh
          (y₂.regs qRh)).set ii (j + 1)).regs ok = 0
        wram_simp [h₀]
      | some p' =>
        rw [hs] at hmatch₂
        obtain ⟨h₁, h₂, h₃⟩ := hmatch₂
        have h₁' : y₂.regs qOk = 1 := h₁
        have h₂' : GLPairAt w y₂.mem (y₂.regs qRa) p'.1 F₂ := by rw [← hF₂]; exact h₂
        have h₃' : GLPairListAt w y₂.mem (y₂.regs qRh) p'.2 F₂ := by rw [← hF₂]; exact h₃
        obtain ⟨m₁, m₂, m₃⟩ := TwoAdicStepW.step_mem O hpG hpHG hs
        show (((((y₂.set frontier F₂).set ok (y₂.regs qOk)).set ra (y₂.regs qRa)).set rh
          (y₂.regs qRh)).set ii (j + 1)).regs ok = 1 ∧ _
        refine ⟨by wram_simp [h₁'], by wram_simp; exact h₂', by wram_simp; exact h₃', m₁, m₂,
          m₃.trans hs₂⟩

set_option maxHeartbeats 1000000 in
/-- **`n` lifting steps of Lemma 11 on the word RAM** (refines `TwoAdic.iter O x y n 0 a H`). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, `n` in `nn`, the representative `a` with its
inverse at `pa` (`GLPairAt`), the generators `H` at `ph` (`GLPairListAt`) and the vectors `x`, `y`
at `px`, `py` (`IntVecAt`), all below the frontier `f`, a subgroup `G` containing `a` and `H` whose
elements have entries of at most `L` digits, entries of `x` and `y` of at most `L` digits, a bound
`s ≥ |H|`, `s ≥ log₂ 3^(d²)` on the numbers of generators, and `f + alloc C d L n s` fitting a word,
the program runs the step at the levels `0, …, n - 1` (`TwoAdicStepW`, calling the membership code
`C`) and sets `ok = 0` if `TwoAdic.iter O x y n 0 a H = none`, and otherwise `ok = 1` with the
pair in `ra` (`GLPairAt`) and `rh` (`GLPairListAt`), within `time C d L n s` instructions. All new
cells lie in `[f, f + alloc C d L n s)`; memory below `f` and the registers `pa`, `ph`, `px`, `py`,
`beta`, `half`, `nn` (the registers below `8` other than `frontier`) are unchanged. The output
records may be the input ones (for `n = 0`) or lie in `[f, frontier)`. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + (32 + (C.r + 178))))
    {dim L n s f : ℕ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hn : x.regs nn = n)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim L n s)) :
    ∃ y, ExecWithin w (program C) x y (time C dim L n s) ∧
      (match TwoAdic.iter O xv yv n 0 a H with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C dim L n s ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 8 → r ≠ frontier → y.regs r = x.regs r := by
  have h1 : Fits w 1 := by
    unfold Fits
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hal : alloc C dim L n s = n * TwoAdicStepW.alloc C dim L s := rfl
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hii₁ : y₁.regs ii = 0 := by subst hy₁; wram_simp
  have r₁ : ∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 8 → y₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ ii := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hI₁ : Inv C w y₁ G xv yv a H f (TwoAdicStepW.alloc C dim L s) s (y₁.regs ii) y₁ := by
    rw [hii₁]
    refine ⟨fun r _ _ => rfl, by subst hy₁; wram_simp, by rw [r₁ frontier (by simp), hf],
      by rw [r₁ frontier (by simp), hf]; omega, fun c _ => rfl, ?_⟩
    show y₁.regs ok = 1 ∧ GLPairAt w y₁.mem (y₁.regs ra) a (y₁.regs frontier) ∧
      GLPairListAt w y₁.mem (y₁.regs rh) H (y₁.regs frontier) ∧ a ∈ G ∧ (∀ h ∈ H, h ∈ G) ∧
      H.length ≤ s
    have hra : y₁.regs ra = x.regs pa := by subst hy₁; wram_simp
    have hrh : y₁.regs rh = x.regs ph := by subst hy₁; wram_simp
    rw [hra, hrh, em₁, r₁ frontier (by simp), hf]
    exact ⟨by subst hy₁; wram_simp, ha, hH, haG, hHG, hs₁⟩
  have y₁nn : y₁.regs nn = n := (r₁ nn (by simp)).trans hn
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (body := body C) (T := TwoAdicStepW.time C dim L s + 14)
    (fun j z => Inv C w y₁ G xv yv a H f (TwoAdicStepW.alloc C dim L s) s j z)
    (fun z hz => (hz.1 nn (by simp) (by simp)).trans y₁nn)
    (fun z hz hlt => body_step C hw y₁ (n := n) (by rw [r₁ beta (by simp)]; exact hbeta)
      (by rw [r₁ half (by simp)]; exact hhalf)
      (by rw [em₁, r₁ px (by simp)]; exact hx) (by rw [em₁, r₁ py (by simp)]; exact hy)
      hG hLx hLy hs₂ hfit z hz hlt)
    (by rw [hii₁]; exact Nat.zero_le _) hI₁
  rw [hii₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, -, hlo₂, hhi₂, hmem₂, hmatch₂⟩ := hI₂
  have hT : n * (TwoAdicStepW.time C dim L s + 14 + 2) = n * (TwoAdicStepW.time C dim L s + 16) :=
    rfl
  refine ⟨by unfold time; omega, ?_, hlo₂, by rw [hal]; exact hhi₂,
    fun c hc => by rw [hmem₂ c hc, em₁], fun r hr hfr => by rw [hreg₂ r hr hfr, r₁ r hr]⟩
  cases hit : TwoAdic.iter O xv yv n 0 a H with
  | none =>
    rw [hit] at hmatch₂
    exact hmatch₂
  | some p =>
    rw [hit] at hmatch₂
    exact ⟨hmatch₂.1, hmatch₂.2.1, hmatch₂.2.2.1⟩

/-- **`n` lifting steps on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (C.r + 178))) → Fin r') (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r')
    {dim L n s f : ℕ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hn : x.regs (gr nn) = n)
    (ha : GLPairAt w x.mem (x.regs (gr pa)) a f) (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f) (hy : IntVecAt w x.mem (x.regs (gr py)) yv f)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G)
    (hLx : ∀ j, digitLen w (xv j).natAbs ≤ L) (hLy : ∀ j, digitLen w (yv j).natAbs ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim L n s)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C dim L n s) ∧
      (match TwoAdic.iter O xv yv n 0 a H with
        | none => y.regs (gr ok) = 0
        | some p => y.regs (gr ok) = 1 ∧ GLPairAt w y.mem (y.regs (gr ra)) p.1 (y.regs (gr frontier)) ∧
            GLPairListAt w y.mem (y.regs (gr rh)) p.2 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C dim L n s ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (C.r + 178))), r.val < 8 → r ≠ frontier →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hf hbeta hhalf hn ha hH hx hy hG haG hHG hLx hLy hs₁ hs₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end TwoAdicIterW

/-! ### One vector equation -/

namespace VecTransporterW

open Algorithm Algorithm.TwoAdic TupleTransporterW

/-- **`iter` stays in a subgroup**: from `a ∈ G` and `H ⊆ G`, a returned pair lies in `G`. -/
theorem iter_mem (O : MembershipOracle) {d : ℕ} (x y : Fin d → ℤ) {G : Subgroup (GL (Fin d) ℤ)}
    (n : ℕ) : ∀ (i : ℕ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)), a ∈ G →
      (∀ h ∈ H, h ∈ G) → ∀ p, TwoAdic.iter O x y n i a H = some p →
        p.1 ∈ G ∧ ∀ h ∈ p.2, h ∈ G := by
  induction n with
  | zero =>
    intro i a H ha hH p hp
    simp only [TwoAdic.iter, Option.some.injEq] at hp
    subst hp
    exact ⟨ha, hH⟩
  | succ n ih =>
    intro i a H ha hH p hp
    rw [TwoAdic.iter] at hp
    cases hs : TwoAdic.step O i x y a H with
    | none => rw [hs, Option.bind_none] at hp; exact absurd hp (by simp)
    | some q =>
      rw [hs, Option.bind_some] at hp
      obtain ⟨h₁, h₂, -⟩ := TwoAdicStepW.step_mem O ha hH hs
      exact ih (i + 1) q.1 q.2 h₁ h₂ p hp

/-- **`vecTransporter` stays in a subgroup.** -/
theorem vecTransporter_mem (O : MembershipOracle) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    {G : Subgroup (GL (Fin d) ℤ)} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : a ∈ G) (hH : ∀ h ∈ H, h ∈ G) (x y : Fin d → ℤ) {p : GL (Fin d) ℤ × List (GL (Fin d) ℤ)}
    (hp : vecTransporter O Q a H x y = some p) : p.1 ∈ G ∧ ∀ h ∈ p.2, h ∈ G :=
  iter_mem O x y _ 0 a H ha hH p hp

/-- The instruction bound of the iteration grows with the number of steps. -/
theorem iterTime_mono {O : MembershipOracle} (C : MembershipCode O) (d L s : ℕ) {m n : ℕ}
    (h : m ≤ n) : TwoAdicIterW.time C d L m s ≤ TwoAdicIterW.time C d L n s := by
  unfold TwoAdicIterW.time
  have := Nat.mul_le_mul_right (TwoAdicStepW.time C d L s + 16) h
  omega

/-- The cells of the iteration grow with the number of steps. -/
theorem iterAlloc_mono {O : MembershipOracle} (C : MembershipCode O) (d L s : ℕ) {m n : ℕ}
    (h : m ≤ n) : TwoAdicIterW.alloc C d L m s ≤ TwoAdicIterW.alloc C d L n s := by
  unfold TwoAdicIterW.alloc
  exact Nat.mul_le_mul_right _ h

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of `Q` (`VecListAt` of its rows; preserved). -/
abbrev pq : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨0, by omega⟩
/-- The address of the representative `a` (`GLPairAt`; preserved). -/
abbrev pa : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨1, by omega⟩
/-- The address of the generators `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨2, by omega⟩
/-- The address of `x` (`IntVecAt`; preserved). -/
abbrev px : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨3, by omega⟩
/-- The address of `y` (`IntVecAt`; preserved). -/
abbrev py : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨7, by omega⟩
/-- Output: `1` if the transporter is nonempty, `0` otherwise. -/
abbrev ok : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨8, by omega⟩
/-- Output: the address of the representative (`GLPairAt`). -/
abbrev ra : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨9, by omega⟩
/-- Output: the address of the generators (`GLPairListAt`). -/
abbrev rh : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨10, by omega⟩
/-- The number of steps `steps (intBound Q x y)`. -/
abbrev nst : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨11, by omega⟩

/-- The bank of `IntBoundW`. -/
abbrev ibank (C : MembershipCode O) : Fin 100 → Fin (32 + (32 + (32 + (C.r + 178)))) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `IntBoundW.pq`. -/
abbrev bPq : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨96, by omega⟩
/-- Bank register `IntBoundW.px`. -/
abbrev bPx : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨97, by omega⟩
/-- Bank register `IntBoundW.py`. -/
abbrev bPy : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨98, by omega⟩
/-- Bank register `IntBoundW.beta`. -/
abbrev bBeta : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨99, by omega⟩
/-- Bank register `IntBoundW.half`. -/
abbrev bHalf : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨100, by omega⟩
/-- Bank register `IntBoundW.frontier`. -/
abbrev bFr : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨101, by omega⟩
/-- Bank register `IntBoundW.nst`. -/
abbrev bNst : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨102, by omega⟩

/-- The bank of `TwoAdicIterW`. -/
abbrev tbank (C : MembershipCode O) :
    Fin (32 + (32 + (C.r + 178))) → Fin (32 + (32 + (32 + (C.r + 178)))) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `TwoAdicIterW.pa`. -/
abbrev tPa : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨32, by omega⟩
/-- Bank register `TwoAdicIterW.ph`. -/
abbrev tPh : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨33, by omega⟩
/-- Bank register `TwoAdicIterW.px`. -/
abbrev tPx : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨34, by omega⟩
/-- Bank register `TwoAdicIterW.py`. -/
abbrev tPy : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨35, by omega⟩
/-- Bank register `TwoAdicIterW.beta`. -/
abbrev tBeta : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨36, by omega⟩
/-- Bank register `TwoAdicIterW.half`. -/
abbrev tHalf : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨37, by omega⟩
/-- Bank register `TwoAdicIterW.frontier`. -/
abbrev tFr : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨38, by omega⟩
/-- Bank register `TwoAdicIterW.nn`. -/
abbrev tNn : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨39, by omega⟩
/-- Bank register `TwoAdicIterW.ok`. -/
abbrev tOk : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨40, by omega⟩
/-- Bank register `TwoAdicIterW.ra`. -/
abbrev tRa : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨41, by omega⟩
/-- Bank register `TwoAdicIterW.rh`. -/
abbrev tRh : Fin (32 + (32 + (32 + (C.r + 178)))) := ⟨42, by omega⟩

/-- **Lemma 11 for one equation** (`vecTransporter`): the number of steps
`steps (intBound Q x y)` (`IntBoundW`), then the iteration (`TwoAdicIterW`). -/
def program (C : MembershipCode O) : Code .standard (32 + (32 + (32 + (C.r + 178)))) := ram[
  bPq ← pq; bPx ← px; bPy ← py; bBeta ← beta; bHalf ← half; bFr ← frontier;
  ⟪IntBoundW.program.rename (ibank C)⟫;
  frontier ← bFr; nst ← bNst;
  tPa ← pa; tPh ← ph; tPx ← px; tPy ← py; tBeta ← beta; tHalf ← half; tFr ← frontier;
  tNn ← nst;
  ⟪(TwoAdicIterW.program C).rename (tbank C)⟫;
  frontier ← tFr; ok ← tOk; ra ← tRa; rh ← tRh ]

/-- The instruction bound for dimension `d`, input height `b`, digit bound `L` and at most `s`
generators: `IntBoundW` and `ibBits d b + 2 ≥ steps (intBound Q x y)` steps. -/
def time (C : MembershipCode O) (d b L s : ℕ) : ℕ :=
  IntBoundW.time d b + TwoAdicIterW.time C d L (IntBoundW.ibBits d b + 2) s + 20

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (d b L s : ℕ) : ℕ :=
  IntBoundW.alloc d b + TwoAdicIterW.alloc C d L (IntBoundW.ibBits d b + 2) s

set_option maxHeartbeats 1000000 in
/-- **Lemma 11 for one equation on the word RAM** (refines `vecTransporter O Q a H x y`). For
`w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the rows of `Q` at `pq` (`VecListAt`), `a` with
its inverse at `pa` (`GLPairAt`), `H` at `ph` (`GLPairListAt`), the integer vectors `x`, `y` at
`px`, `py` (`IntVecAt`), all below the frontier `f`, entries of `Q` (numerators and denominators),
`x` and `y` of at most `2^b`, a subgroup `G` containing `a` and `H` whose elements have entries of at
most `L ≥ b + 1` digits, a bound `s` on the numbers of generators (`s ≥ |H|`, `s ≥ log₂ 3^(d²)`),
and `f + alloc C d b L s` fitting a word, the program computes `steps (intBound Q x y)` and runs
that many lifting steps, setting `ok = 0` if the transporter is empty and otherwise `ok = 1` with
the compact coset in `ra`, `rh`, within `time C d b L s` instructions. All new cells lie in
`[f, f + alloc C d b L s)`; memory below `f` and the registers `pq`, `pa`, `ph`, `px`, `py`,
`beta`, `half` (the registers below `7`) are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (C.r + 178))))) {dim b L s f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G) (hL : b + 1 ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim b L s)) :
    ∃ y, ExecWithin w (program C) x y (time C dim b L s) ∧
      (match vecTransporter O Q a H xv yv with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C dim b L s ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 7 → y.regs r = x.regs r := by
  have hLx : ∀ j, digitLen w (xv j).natAbs ≤ L := fun j =>
    (digitLen_le_of_le_two_pow hw (hbx j)).trans hL
  have hLy : ∀ j, digitLen w (yv j).natAbs ≤ L := fun j =>
    (digitLen_le_of_le_two_pow hw (hby j)).trans hL
  have hS := IntBoundW.steps_intBound_le hbQ hbx hby
  have htI := iterTime_mono C dim L s hS
  have haI := iterAlloc_mono C dim L s hS
  have hal : alloc C dim b L s = IntBoundW.alloc dim b +
      TwoAdicIterW.alloc C dim L (IntBoundW.ibBits dim b + 2) s := rfl
  unfold program
  wram_exec [hf, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ bPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ bPx := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ bPy := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ bBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ bHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ bFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hn₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, hout₂⟩ :=
    IntBoundW.exec_rename (ibank C) (TwoAdicStepW.bank_injective _) hw x₁ (d := dim) (b := b)
      (f := f) (Q := Q) (xv := xv) (yv := yv)
      (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs bFr = f; subst hx₁; wram_simp [hf])
      (by show VecListAt w x₁.mem (x₁.regs bPq) Q f; rw [em₁]; subst hx₁; wram_simp; exact hQ)
      (by show IntVecAt w x₁.mem (x₁.regs bPx) xv f; rw [em₁]; subst hx₁; wram_simp; exact hx)
      (by show IntVecAt w x₁.mem (x₁.regs bPy) yv f; rw [em₁]; subst hx₁; wram_simp; exact hy)
      hbQ hbx hby (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hn₂' : y₂.regs bNst = steps (intBound Q xv yv) := hn₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + IntBoundW.alloc dim b := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 32 → y₂.regs r = x.regs r :=
    fun r hr => (hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr).trans (g₁ r hr)
  have hmem₂' : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂beta : y₂.regs beta = radix w := (k₂ beta (by simp)).trans hbeta
  have y₂half : y₂.regs half = w / 2 := (k₂ half (by simp)).trans hhalf
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hF₂, hn₂', y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 32 → r ≠ frontier → r ≠ nst →
      x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ tPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tPh := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ tPx := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ tPy := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ tBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ tHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ tNn := Fin.ne_of_val_ne (by simp; omega)
    subst hx₃
    wram_simp
  have hmF : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by rw [em₃, hmem₂' c hc]
  obtain ⟨y₄, hy₄, hmatch₄, hlo₄, hhi₄, hmem₄, -, hout₄⟩ :=
    TwoAdicIterW.exec_rename C (tbank C) (TwoAdicStepW.bank_injective _) hw x₃ (dim := dim)
      (L := L) (n := steps (intBound Q xv yv)) (s := s) (f := F₂) (G := G) (a := a) (H := H)
      (xv := xv) (yv := yv)
      (by show x₃.regs tFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs tBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs tHalf = w / 2; subst hx₃; wram_simp)
      (by show x₃.regs tNn = steps (intBound Q xv yv); subst hx₃; wram_simp)
      (by show GLPairAt w x₃.mem (x₃.regs tPa) a F₂
          rw [show x₃.regs tPa = x.regs pa by subst hx₃; wram_simp; exact k₂ pa (by simp)]
          exact (ha.mono_mem hmF).mono hlo₂')
      (by show GLPairListAt w x₃.mem (x₃.regs tPh) H F₂
          rw [show x₃.regs tPh = x.regs ph by subst hx₃; wram_simp; exact k₂ ph (by simp)]
          exact (hH.mono_mem hmF).mono hlo₂')
      (by show IntVecAt w x₃.mem (x₃.regs tPx) xv F₂
          rw [show x₃.regs tPx = x.regs px by subst hx₃; wram_simp; exact k₂ px (by simp)]
          exact (hx.mono_mem hmF).mono hlo₂')
      (by show IntVecAt w x₃.mem (x₃.regs tPy) yv F₂
          rw [show x₃.regs tPy = x.regs py by subst hx₃; wram_simp; exact k₂ py (by simp)]
          exact (hy.mono_mem hmF).mono hlo₂')
      hG haG hHG hLx hLy hs₁ hs₂ (hfit.of_le (by omega))
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs tFr = F' := ⟨_, rfl⟩
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + TwoAdicIterW.alloc C dim L (steps (intBound Q xv yv)) s := by
    rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 32 → y₄.regs r = x₃.regs r :=
    fun r hr => hout₄ r fun k => TwoAdicStepW.bank_ne _ k hr
  have hmem₄' : ∀ c < F₂, y₄.mem c = x₃.mem c := hmem₄
  refine WP.of_execWithin hy₄ ?_
  wram_exec [hF₄]
  have hvi : vecTransporter O Q a H xv yv = TwoAdic.iter O xv yv (steps (intBound Q xv yv)) 0 a H :=
    rfl
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem₄' c (by omega), hmF c hc], fun r hr => ?_⟩
  · cases hit : vecTransporter O Q a H xv yv with
    | none =>
      rw [← hvi, hit] at hmatch₄
      have h₀ : y₄.regs tOk = 0 := hmatch₄
      wram_simp [h₀]
    | some p =>
      rw [← hvi, hit] at hmatch₄
      obtain ⟨h₁, h₂, h₃⟩ := hmatch₄
      have h₁' : y₄.regs tOk = 1 := h₁
      have h₂' : GLPairAt w y₄.mem (y₄.regs tRa) p.1 F₄ := by rw [← hF₄]; exact h₂
      have h₃' : GLPairListAt w y₄.mem (y₄.regs tRh) p.2 F₄ := by rw [← hF₄]; exact h₃
      exact ⟨by wram_simp [h₁'], by wram_simp; exact h₂', by wram_simp; exact h₃'⟩
  · have n₁ : r ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ nst := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₄ r (by omega), g₃ r (by omega) n₁ n₅, k₂ r (by omega)]

/-- **Lemma 11 for one equation on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (32 + (C.r + 178)))) → Fin r') (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r') {dim b L s f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (ha : GLPairAt w x.mem (x.regs (gr pa)) a f) (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f)
    (hx : IntVecAt w x.mem (x.regs (gr px)) xv f) (hy : IntVecAt w x.mem (x.regs (gr py)) yv f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G) (hL : b + 1 ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim b L s)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C dim b L s) ∧
      (match vecTransporter O Q a H xv yv with
        | none => y.regs (gr ok) = 0
        | some p => y.regs (gr ok) = 1 ∧
            GLPairAt w y.mem (y.regs (gr ra)) p.1 (y.regs (gr frontier)) ∧
            GLPairListAt w y.mem (y.regs (gr rh)) p.2 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C dim b L s ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 7 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hf hbeta hhalf hQ ha hH hx hy hbQ hbx hby hG haG hHG hL hs₁ hs₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- The digit bound used for one equation at input height `b`: the entries of `Q`-isometries have
at most `isoBits d b + 1` digits, the entries of the vectors at most `b + 1`. -/
def isoL (d b : ℕ) : ℕ := IntBoundW.isoBits d b + b + 1

/-- The isometries of `Q` have entries of at most `isoL d b` digits. -/
theorem digitLen_le_isoL {w : ℕ} (hw : 2 ≤ w) {dim b : ℕ} {Q : Matrix (Fin dim) (Fin dim) ℚ}
    (hQpd : Q.PosDef) (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b) :
    ∀ g ∈ aut Q, ∀ r c, digitLen w (g.1 r c).natAbs ≤ isoL dim b := fun g hg r c =>
  (digitLen_le_of_le_two_pow hw
    (IntBoundW.natAbs_entry_le_of_isQIsometry hQpd hbQ hg r c)).trans (by unfold isoL; omega)

/-- `log₂ 3^(d²) ≤ s + 2 d²`. -/
theorem log_le_add (d s : ℕ) : Nat.log 2 (3 ^ (d * d)) ≤ s + 2 * (d * d) :=
  (log_three_pow_le d).trans (Nat.le_add_left _ _)

set_option maxHeartbeats 1000000 in
/-- **Lemma 11 for one equation, for `Q`-isometries**, with the explicit digit bound
`isoL d b` (from Eq. (20) and the heights of `Q`) and the generator bound `|H| + 2 d²`: `exec` for
`G = aut Q`, a positive definite `Q`, and `a`, `H` isometries of `Q`. -/
theorem exec_isometry (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (C.r + 178))))) {dim b f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xv yv : Fin dim → ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hx : IntVecAt w x.mem (x.regs px) xv f) (hy : IntVecAt w x.mem (x.regs py) yv f)
    (hQpd : Q.PosDef) (haQ : IsQIsometry Q a) (hHQ : ∀ h ∈ H, IsQIsometry Q h)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbx : ∀ j, (xv j).natAbs ≤ 2 ^ b) (hby : ∀ j, (yv j).natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C dim b (isoL dim b) (H.length + 2 * (dim * dim)))) :
    ∃ y, ExecWithin w (program C) x y
        (time C dim b (isoL dim b) (H.length + 2 * (dim * dim))) ∧
      (match vecTransporter O Q a H xv yv with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C dim b (isoL dim b) (H.length + 2 * (dim * dim)) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (C.r + 178)))), r.val < 7 → y.regs r = x.regs r :=
  exec C hw x (G := aut Q) hf hbeta hhalf hQ ha hH hx hy hbQ hbx hby
    (digitLen_le_isoL hw hQpd hbQ) haQ hHQ (by unfold isoL; omega) (Nat.le_add_right _ _)
    (log_le_add dim H.length) hfit

end VecTransporterW

/-! ### Rational tuples -/

namespace TupleTransW

open Algorithm Algorithm.TwoAdic TupleTransporterW

/-- **Appending one equation**: for tuples of equal lengths, the transporter of the extended
tuples intersects the transporter of the tuples with the next equation. -/
theorem tupleTransporter_append (O : MembershipOracle) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (x y : Fin d → ℚ) : ∀ (xs ys : List (Fin d → ℚ)) (a : GL (Fin d) ℤ)
      (H : List (GL (Fin d) ℤ)), xs.length = ys.length →
      tupleTransporter O Q a H (xs ++ [x]) (ys ++ [y]) =
        (tupleTransporter O Q a H xs ys).bind fun p =>
          vecTransporter O Q p.1 p.2 (clearDen (eqDen x y) x) (clearDen (eqDen x y) y)
  | [], [], a, H, _ => by
    simp only [List.nil_append, tupleTransporter, Option.bind_some]
    cases vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) <;> rfl
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | x' :: xs, y' :: ys, a, H, h => by
    rw [List.cons_append, List.cons_append, tupleTransporter, tupleTransporter]
    cases vecTransporter O Q a H (clearDen (eqDen x' y') x') (clearDen (eqDen x' y') y') with
    | none => rfl
    | some p =>
      rw [Option.bind_some, Option.bind_some]
      exact tupleTransporter_append O Q x y xs ys p.1 p.2 (by simpa using h)

/-- **Tuples of different lengths** have an empty transporter. -/
theorem tupleTransporter_eq_none_of_length_ne (O : MembershipOracle) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) : ∀ (xs ys : List (Fin d → ℚ)) (a : GL (Fin d) ℤ)
      (H : List (GL (Fin d) ℤ)), xs.length ≠ ys.length → tupleTransporter O Q a H xs ys = none
  | [], [], _, _, h => absurd rfl h
  | [], _ :: _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | x :: xs, y :: ys, a, H, h => by
    rw [tupleTransporter]
    cases vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) with
    | none => rfl
    | some p => exact tupleTransporter_eq_none_of_length_ne O Q xs ys p.1 p.2 (by simpa using h)

/-- **The first `j + 1` equations** of tuples of equal lengths. -/
theorem tupleTransporter_take_succ (O : MembershipOracle) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) {xs ys : List (Fin d → ℚ)}
    (hl : xs.length = ys.length) {j : ℕ} (hj : j < xs.length) :
    tupleTransporter O Q a H (xs.take (j + 1)) (ys.take (j + 1)) =
      (tupleTransporter O Q a H (xs.take j) (ys.take j)).bind fun p =>
        vecTransporter O Q p.1 p.2 (clearDen (eqDen xs[j] (ys[j]'(by omega))) xs[j])
          (clearDen (eqDen xs[j] (ys[j]'(by omega))) (ys[j]'(by omega))) := by
  rw [List.take_succ_eq_append_getElem hj, List.take_succ_eq_append_getElem (by omega)]
  exact tupleTransporter_append O Q _ _ _ _ a H
    (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of `Q` (`VecListAt` of its rows; preserved). -/
abbrev pq : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨0, by omega⟩
/-- The address of the representative `a` (`GLPairAt`; preserved). -/
abbrev pa : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨1, by omega⟩
/-- The address of the generators `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨2, by omega⟩
/-- The address of the tuple `xs` (`VecListAt`; preserved). -/
abbrev pxs : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨3, by omega⟩
/-- The address of the tuple `ys` (`VecListAt`; preserved). -/
abbrev pys : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨7, by omega⟩
/-- Output: `1` if the transporter is nonempty, `0` otherwise. -/
abbrev ok : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨8, by omega⟩
/-- Output (and current state): the address of the representative (`GLPairAt`). -/
abbrev ra : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨9, by omega⟩
/-- Output (and current state): the address of the generators (`GLPairListAt`). -/
abbrev rh : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨10, by omega⟩
/-- The length of `xs`. -/
abbrev lx : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨11, by omega⟩
/-- The length of `ys`. -/
abbrev ly : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨12, by omega⟩
/-- The equation index. -/
abbrev jj : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨14, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨15, by omega⟩
/-- Scratch: the address of `x_j`. -/
abbrev t : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨16, by omega⟩
/-- Scratch: the address of `y_j`. -/
abbrev u : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨17, by omega⟩
/-- The address of the cleared vector `c x_j`. -/
abbrev cx : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨18, by omega⟩
/-- The address of the cleared vector `c y_j`. -/
abbrev cy : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨19, by omega⟩

/-- The bank of `ClearDenW`. -/
abbrev cbank (C : MembershipCode O) : Fin 88 → Fin (32 + (32 + (32 + (32 + (C.r + 178))))) :=
  TwoAdicStepW.bank (by omega)
/-- Bank register `ClearDenW.px`. -/
abbrev cPx : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨96, by omega⟩
/-- Bank register `ClearDenW.py`. -/
abbrev cPy : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨97, by omega⟩
/-- Bank register `ClearDenW.beta`. -/
abbrev cBeta : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨98, by omega⟩
/-- Bank register `ClearDenW.half`. -/
abbrev cHalf : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨99, by omega⟩
/-- Bank register `ClearDenW.frontier`. -/
abbrev cFr : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨100, by omega⟩
/-- Bank register `ClearDenW.rx`. -/
abbrev cRx : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨101, by omega⟩
/-- Bank register `ClearDenW.ry`. -/
abbrev cRy : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨102, by omega⟩

/-- The bank of `VecTransporterW`. -/
abbrev vbank (C : MembershipCode O) :
    Fin (32 + (32 + (32 + (C.r + 178)))) → Fin (32 + (32 + (32 + (32 + (C.r + 178))))) :=
  TwoAdicStepW.bank le_rfl
/-- Bank register `VecTransporterW.pq`. -/
abbrev vPq : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨32, by omega⟩
/-- Bank register `VecTransporterW.pa`. -/
abbrev vPa : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨33, by omega⟩
/-- Bank register `VecTransporterW.ph`. -/
abbrev vPh : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨34, by omega⟩
/-- Bank register `VecTransporterW.px`. -/
abbrev vPx : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨35, by omega⟩
/-- Bank register `VecTransporterW.py`. -/
abbrev vPy : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨36, by omega⟩
/-- Bank register `VecTransporterW.beta`. -/
abbrev vBeta : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨37, by omega⟩
/-- Bank register `VecTransporterW.half`. -/
abbrev vHalf : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨38, by omega⟩
/-- Bank register `VecTransporterW.frontier`. -/
abbrev vFr : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨39, by omega⟩
/-- Bank register `VecTransporterW.ok`. -/
abbrev vOk : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨40, by omega⟩
/-- Bank register `VecTransporterW.ra`. -/
abbrev vRa : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨41, by omega⟩
/-- Bank register `VecTransporterW.rh`. -/
abbrev vRh : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) := ⟨42, by omega⟩

/-- One equation `u x_j = y_j`: clear its common denominator (`ClearDenW`) and intersect with the
transporter of the cleared integer vectors (`VecTransporterW`), while the coset is nonempty. -/
def body (C : MembershipCode O) : Code .standard (32 + (32 + (32 + (32 + (C.r + 178))))) := ram[
  if ok = one then [
    t ← pxs + two; t ← t + jj; t ← *t; u ← pys + two; u ← u + jj; u ← *u;
    cPx ← t; cPy ← u; cBeta ← beta; cHalf ← half; cFr ← frontier;
    ⟪ClearDenW.program.rename (cbank C)⟫;
    frontier ← cFr; cx ← cRx; cy ← cRy;
    vPq ← pq; vPa ← ra; vPh ← rh; vPx ← cx; vPy ← cy; vBeta ← beta; vHalf ← half;
    vFr ← frontier;
    ⟪(VecTransporterW.program C).rename (vbank C)⟫;
    frontier ← vFr; ok ← vOk; ra ← vRa; rh ← vRh ]
  else [ t ← t ];
  jj ← jj + one ]

/-- The equations `0, …, k - 1`. -/
def loop (C : MembershipCode O) : Code .standard (32 + (32 + (32 + (32 + (C.r + 178))))) :=
  .loop (.lt jj lx) (body C)

/-- **Lemma 11 (tuples)** (`tupleTransporter`): compare the lengths, then intersect with one
equation at a time. -/
def program (C : MembershipCode O) : Code .standard (32 + (32 + (32 + (32 + (C.r + 178))))) :=
  ram[
  one ← #1; two ← #2; lx ← *pxs; ly ← *pys; ra ← pa; rh ← ph;
  if lx = ly then [ ok ← #1; jj ← #0; ⟪loop C⟫ ] else [ ok ← #0 ] ]

/-- The instruction bound of one equation, for dimension `d`, height `b`, digit bound `L` and at
most `s` generators: the cleared vectors have height `(2 d + 1) b`. -/
def eqTime (C : MembershipCode O) (d b L s : ℕ) : ℕ :=
  ClearDenW.time d b + VecTransporterW.time C d ((2 * d + 1) * b) L s + 28

/-- The cells of one equation. -/
def eqAlloc (C : MembershipCode O) (d b L s : ℕ) : ℕ :=
  ClearDenW.alloc d b + VecTransporterW.alloc C d ((2 * d + 1) * b) L s

/-- The instruction bound for tuples of length `k`. -/
def time (C : MembershipCode O) (d b L s k : ℕ) : ℕ := k * (eqTime C d b L s + 2) + 11

/-- The cells used above the frontier. -/
def alloc (C : MembershipCode O) (d b L s k : ℕ) : ℕ := k * eqAlloc C d b L s

/-- The invariant after `j` equations. -/
def Inv (C : MembershipCode O) (w : ℕ) (x₀ : Data (32 + (32 + (32 + (32 + (C.r + 178))))))
    {dim : ℕ} (Q : Matrix (Fin dim) (Fin dim) ℚ) (G : Subgroup (GL (Fin dim) ℤ))
    (a : GL (Fin dim) ℤ) (H : List (GL (Fin dim) ℤ)) (xs ys : List (Fin dim → ℚ))
    (f A s j : ℕ) (z : Data (32 + (32 + (32 + (32 + (C.r + 178)))))) : Prop :=
  (∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 8 → r ≠ frontier →
      z.regs r = x₀.regs r) ∧
    z.regs one = 1 ∧ z.regs two = 2 ∧ z.regs lx = xs.length ∧ f ≤ z.regs frontier ∧
    z.regs frontier ≤ f + j * A ∧ (∀ c < f, z.mem c = x₀.mem c) ∧
    match tupleTransporter O Q a H (xs.take j) (ys.take j) with
    | none => z.regs ok = 0
    | some p => z.regs ok = 1 ∧ GLPairAt w z.mem (z.regs ra) p.1 (z.regs frontier) ∧
        GLPairListAt w z.mem (z.regs rh) p.2 (z.regs frontier) ∧ p.1 ∈ G ∧
        (∀ h ∈ p.2, h ∈ G) ∧ p.2.length ≤ s

set_option maxHeartbeats 2000000 in
/-- One equation. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x₀ : Data (32 + (32 + (32 + (32 + (C.r + 178)))))) {dim b L s f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xs ys : List (Fin dim → ℚ)}
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hQ : VecListAt w x₀.mem (x₀.regs pq) Q f)
    (hxs : VecListAt w x₀.mem (x₀.regs pxs) xs.get f)
    (hys : VecListAt w x₀.mem (x₀.regs pys) ys.get f) (hl : xs.length = ys.length)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbxs : ∀ v ∈ xs, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbys : ∀ v ∈ ys, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (hL : (2 * dim + 1) * b + 1 ≤ L)
    (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + xs.length * eqAlloc C dim b L s))
    (z : Data (32 + (32 + (32 + (32 + (C.r + 178))))))
    (hz : Inv C w x₀ Q G a H xs ys f (eqAlloc C dim b L s) s (z.regs jj) z)
    (hlt : z.regs jj < xs.length) :
    ∃ z', ExecWithin w (body C) z z' (eqTime C dim b L s) ∧
      Inv C w x₀ Q G a H xs ys f (eqAlloc C dim b L s) s (z.regs jj + 1) z' ∧
      z'.regs jj = z.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, z.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hz hlt ⊢
  obtain ⟨A, hA⟩ : ∃ A, eqAlloc C dim b L s = A := ⟨_, rfl⟩
  rw [hA] at hz hfit ⊢
  obtain ⟨hreg, hone, htwo, hlx, hlo, hhi, hmem, hmatch⟩ := hz
  obtain ⟨F, hF⟩ : ∃ F, z.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hmatch
  have hjA : (j + 1) * A ≤ xs.length * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hjy : j < ys.length := by omega
  have hxsF0 := hxs.1
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hCA : ClearDenW.alloc dim b ≤ A := by rw [← hA]; unfold eqAlloc; omega
  have hVA : ClearDenW.alloc dim b + VecTransporterW.alloc C dim ((2 * dim + 1) * b) L s = A := by
    rw [← hA]; rfl
  have htake := tupleTransporter_take_succ O Q a H hl hlt
  have zbeta : z.regs beta = radix w := (hreg beta (by simp) (by simp)).trans hbeta
  have zhalf : z.regs half = w / 2 := (hreg half (by simp) (by simp)).trans hhalf
  have zpq : z.regs pq = x₀.regs pq := hreg pq (by simp) (by simp)
  have zpxs : z.regs pxs = x₀.regs pxs := hreg pxs (by simp) (by simp)
  have zpys : z.regs pys = x₀.regs pys := hreg pys (by simp) (by simp)
  cases hit : tupleTransporter O Q a H (xs.take j) (ys.take j) with
  | none =>
    rw [hit] at hmatch
    rw [hit, Option.bind_none] at htake
    unfold body
    wram_exec [hmatch, hone, hj]
    refine ⟨by unfold eqTime; omega, ⟨fun r hr hfr => ?_, by wram_simp [hone], by wram_simp [htwo],
      by wram_simp [hlx], by wram_simp [hF]; exact hlo, by wram_simp [hF]; omega,
      fun c hc => by wram_simp; exact hmem c hc, ?_⟩, by wram_simp⟩
    · have n₁ : r ≠ jj := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact hreg r hr hfr
    · rw [htake]
      show (((z.set t (z.regs t)).set jj (j + 1))).regs ok = 0
      wram_simp [hmatch]
  | some p =>
    rw [hit] at hmatch
    rw [hit, Option.bind_some] at htake
    obtain ⟨hok, hpa, hph, hpG, hpHG, hplen⟩ := hmatch
    obtain ⟨hxsF, -, -, hxsV⟩ := hxs
    obtain ⟨hysF, -, -, hysV⟩ := hys
    have hmF : ∀ c < f, z.mem c = x₀.mem c := hmem
    have rX : z.mem (x₀.regs pxs + 2 + j) = x₀.mem (x₀.regs pxs + 2 + j) := hmF _ (by omega)
    have rY : z.mem (x₀.regs pys + 2 + j) = x₀.mem (x₀.regs pys + 2 + j) := hmF _ (by omega)
    have hVX : VecAt w x₀.mem (x₀.mem (x₀.regs pxs + 2 + j)) xs[j] f := by
      have h := hxsV ⟨j, hlt⟩
      rwa [List.get_eq_getElem] at h
    have hVY : VecAt w x₀.mem (x₀.mem (x₀.regs pys + 2 + j)) (ys[j]'hjy) f := by
      have h := hysV ⟨j, hjy⟩
      rwa [List.get_eq_getElem] at h
    have hbx : ∀ c, (xs[j] c).num.natAbs ≤ 2 ^ b ∧ (xs[j] c).den ≤ 2 ^ b :=
      hbxs _ (List.getElem_mem hlt)
    have hby : ∀ c, ((ys[j]'hjy) c).num.natAbs ≤ 2 ^ b ∧ ((ys[j]'hjy) c).den ≤ 2 ^ b :=
      hbys _ (List.getElem_mem hjy)
    have f1 : Fits w (x₀.regs pxs + 2) := hfit.of_le (by omega)
    have f2 : Fits w (x₀.regs pxs + 2 + j) := hfit.of_le (by omega)
    have f3 : Fits w (x₀.regs pys + 2) := hfit.of_le (by omega)
    have f4 : Fits w (x₀.regs pys + 2 + j) := hfit.of_le (by omega)
    unfold body
    wram_exec [hok, hone, hj, htwo, zpxs, zpys, rX, rY, hF, zbeta, zhalf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
    have g₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 32 → r ≠ t → r ≠ u →
        x₁.regs r = z.regs r := by
      intro r hr h₁ h₂
      have n₁ : r ≠ cPx := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ cPy := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ cBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ cHalf := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ cFr := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁
      wram_simp
    obtain ⟨y₂, hy₂, hX₂, hY₂, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩ :=
      ClearDenW.exec_rename (cbank C) (TwoAdicStepW.bank_injective _) hw x₁ (d := dim) (b := b)
        (f := F) (xr := xs[j]) (yr := ys[j]'hjy)
        (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp [zbeta])
        (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp [zhalf])
        (by show x₁.regs cFr = F; subst hx₁; wram_simp [hF])
        (by show VecAt w x₁.mem (x₁.regs cPx) xs[j] F; rw [em₁]; subst hx₁; wram_simp
            exact (hVX.mono_mem hmF).mono hlo)
        (by show VecAt w x₁.mem (x₁.regs cPy) (ys[j]'hjy) F; rw [em₁]; subst hx₁; wram_simp
            exact (hVY.mono_mem hmF).mono hlo)
        hbx hby (hfit.of_le (by omega))
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs cFr = F' := ⟨_, rfl⟩
    obtain ⟨X₂, hX₂r⟩ : ∃ p', y₂.regs cRx = p' := ⟨_, rfl⟩
    obtain ⟨Y₂, hY₂r⟩ : ∃ p', y₂.regs cRy = p' := ⟨_, rfl⟩
    have hX₂' : IntVecAt w y₂.mem X₂ (clearDen (eqDen xs[j] (ys[j]'hjy)) xs[j]) F₂ := by
      rw [← hX₂r, ← hF₂]; exact hX₂
    have hY₂' : IntVecAt w y₂.mem Y₂ (clearDen (eqDen xs[j] (ys[j]'hjy)) (ys[j]'hjy)) F₂ := by
      rw [← hY₂r, ← hF₂]; exact hY₂
    have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F + ClearDenW.alloc dim b := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 32 → r ≠ t → r ≠ u →
        y₂.regs r = z.regs r :=
      fun r hr h₁ h₂ => (hout₂ r fun k => TwoAdicStepW.bank_ne _ k hr).trans (g₁ r hr h₁ h₂)
    have hmem₂' : ∀ c < F, y₂.mem c = z.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
    have y₂ra : y₂.regs ra = z.regs ra := k₂ ra (by simp) (by simp) (by simp)
    have y₂rh : y₂.regs rh = z.regs rh := k₂ rh (by simp) (by simp) (by simp)
    have y₂pq : y₂.regs pq = x₀.regs pq := (k₂ pq (by simp) (by simp) (by simp)).trans zpq
    have y₂beta : y₂.regs beta = radix w := (k₂ beta (by simp) (by simp) (by simp)).trans zbeta
    have y₂half : y₂.regs half = w / 2 := (k₂ half (by simp) (by simp) (by simp)).trans zhalf
    refine WP.of_execWithin hy₂ ?_
    wram_exec [hF₂, hX₂r, hY₂r, y₂ra, y₂rh, y₂pq, y₂beta, y₂half]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 32 →
        r ≠ frontier → r ≠ cx → r ≠ cy → x₃.regs r = y₂.regs r := by
      intro r hr h₁ h₂ h₃
      have n₁ : r ≠ vPq := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ vPa := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ vPh := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ vPx := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ vPy := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ vBeta := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ vHalf := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ vFr := Fin.ne_of_val_ne (by simp; omega)
      subst hx₃
      wram_simp
    have hmF₂ : ∀ c < F, x₃.mem c = z.mem c := fun c hc => by rw [em₃, hmem₂' c hc]
    have hb' : b ≤ (2 * dim + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    have hpb : 2 ^ b ≤ 2 ^ ((2 * dim + 1) * b) := Nat.pow_le_pow_right (by norm_num) hb'
    obtain ⟨y₄, hy₄, hmatch₄, hlo₄, hhi₄, hmem₄, -, hout₄⟩ :=
      VecTransporterW.exec_rename C (vbank C) (TwoAdicStepW.bank_injective _) hw x₃ (dim := dim)
        (b := (2 * dim + 1) * b) (L := L) (s := s) (f := F₂) (Q := Q) (G := G) (a := p.1)
        (H := p.2) (xv := clearDen (eqDen xs[j] (ys[j]'hjy)) xs[j])
        (yv := clearDen (eqDen xs[j] (ys[j]'hjy)) (ys[j]'hjy))
        (by show x₃.regs vFr = F₂; subst hx₃; wram_simp)
        (by show x₃.regs vBeta = radix w; subst hx₃; wram_simp)
        (by show x₃.regs vHalf = w / 2; subst hx₃; wram_simp)
        (by show VecListAt w x₃.mem (x₃.regs vPq) Q F₂
            rw [show x₃.regs vPq = x₀.regs pq by subst hx₃; wram_simp]
            exact (hQ.mono_mem fun c hc => by
              rw [hmF₂ c (by omega), hmF c hc]).mono_cosets (by omega))
        (by show GLPairAt w x₃.mem (x₃.regs vPa) p.1 F₂
            rw [show x₃.regs vPa = z.regs ra by subst hx₃; wram_simp]
            exact (hpa.mono_mem hmF₂).mono hlo₂')
        (by show GLPairListAt w x₃.mem (x₃.regs vPh) p.2 F₂
            rw [show x₃.regs vPh = z.regs rh by subst hx₃; wram_simp]
            exact (hph.mono_mem hmF₂).mono hlo₂')
        (by show IntVecAt w x₃.mem (x₃.regs vPx) _ F₂
            rw [show x₃.regs vPx = X₂ by subst hx₃; wram_simp, em₃]; exact hX₂')
        (by show IntVecAt w x₃.mem (x₃.regs vPy) _ F₂
            rw [show x₃.regs vPy = Y₂ by subst hx₃; wram_simp, em₃]; exact hY₂')
        (fun i' j' => ⟨(hbQ i' j').1.trans hpb, (hbQ i' j').2.trans hpb⟩)
        (fun c => (ClearDenW.natAbs_clearDen_le hbx hby c).1)
        (fun c => (ClearDenW.natAbs_clearDen_le hbx hby c).2)
        hG hpG hpHG hL hplen hs₂
        (hfit.of_le (by omega))
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs vFr = F' := ⟨_, rfl⟩
    have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ F₂ + VecTransporterW.alloc C dim ((2 * dim + 1) * b) L s := by
      rw [← hF₄]; exact hhi₄
    have k₄ : ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 32 →
        y₄.regs r = x₃.regs r :=
      fun r hr => hout₄ r fun k => TwoAdicStepW.bank_ne _ k hr
    have hmem₄' : ∀ c < F₂, y₄.mem c = x₃.mem c := hmem₄
    have y₄jj : y₄.regs jj = j := by
      rw [k₄ jj (by simp), g₃ jj (by simp) (by simp) (by simp) (by simp),
        k₂ jj (by simp) (by simp) (by simp), hj]
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp),
        k₂ one (by simp) (by simp) (by simp), hone]
    refine WP.of_execWithin hy₄ ?_
    wram_exec [hF₄, y₄jj, y₄one]
    refine ⟨by unfold eqTime; omega, ⟨fun r hr hfr => ?_, ?_, ?_, ?_, by wram_simp; omega,
      by wram_simp; omega, fun c hc => ?_, ?_⟩, by wram_simp⟩
    · have n₁ : r ≠ jj := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [k₄ r (by omega), g₃ r (by omega) hfr (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
        k₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
      exact hreg r hr hfr
    · wram_simp [y₄one]
    · wram_simp
      rw [k₄ two (by simp), g₃ two (by simp) (by simp) (by simp) (by simp),
        k₂ two (by simp) (by simp) (by simp), htwo]
    · wram_simp
      rw [k₄ lx (by simp), g₃ lx (by simp) (by simp) (by simp) (by simp),
        k₂ lx (by simp) (by simp) (by simp), hlx]
    · wram_simp
      rw [hmem₄' c (by omega), hmF₂ c (by omega)]
      exact hmem c hc
    · rw [htake]
      cases hv : vecTransporter O Q p.1 p.2 (clearDen (eqDen xs[j] (ys[j]'hjy)) xs[j])
          (clearDen (eqDen xs[j] (ys[j]'hjy)) (ys[j]'hjy)) with
      | none =>
        rw [hv] at hmatch₄
        have h₀ : y₄.regs vOk = 0 := hmatch₄
        show (((((y₄.set frontier F₄).set ok (y₄.regs vOk)).set ra (y₄.regs vRa)).set rh
          (y₄.regs vRh)).set jj (j + 1)).regs ok = 0
        wram_simp [h₀]
      | some p' =>
        rw [hv] at hmatch₄
        obtain ⟨h₁, h₂, h₃⟩ := hmatch₄
        have h₁' : y₄.regs vOk = 1 := h₁
        have h₂' : GLPairAt w y₄.mem (y₄.regs vRa) p'.1 F₄ := by rw [← hF₄]; exact h₂
        have h₃' : GLPairListAt w y₄.mem (y₄.regs vRh) p'.2 F₄ := by rw [← hF₄]; exact h₃
        obtain ⟨m₁, m₂⟩ := VecTransporterW.vecTransporter_mem O Q hpG hpHG _ _ hv
        have m₃ := length_of_vecTransporter_eq_some O hv
        show (((((y₄.set frontier F₄).set ok (y₄.regs vOk)).set ra (y₄.regs vRa)).set rh
          (y₄.regs vRh)).set jj (j + 1)).regs ok = 1 ∧ _
        refine ⟨by wram_simp [h₁'], by wram_simp; exact h₂', by wram_simp; exact h₃', m₁, m₂,
          m₃.trans hs₂⟩

set_option maxHeartbeats 1000000 in
/-- **Lemma 11 (tuples) on the word RAM** (refines `tupleTransporter O Q a H xs ys`). For `w ≥ 2`,
the radix in `beta`, `w / 2` in `half`, the rows of `Q` at `pq` (`VecListAt`), `a` with its inverse
at `pa` (`GLPairAt`), `H` at `ph` (`GLPairListAt`), the tuples of rational vectors `xs`, `ys` at
`pxs`, `pys` (`VecListAt` of `xs.get`, `ys.get`), all below the frontier `f`, numerators and
denominators of the entries of `Q`, `xs` and `ys` of at most `2^b`, a subgroup `G` containing `a` and
`H` whose elements have entries of at most `L ≥ (2 d + 1) b + 1` digits, a bound `s` on the numbers
of generators (`s ≥ |H|`, `s ≥ log₂ 3^(d²)`), and `f + alloc C d b L s |xs|` fitting a word, the
program compares the lengths and intersects with one equation at a time (`ClearDenW`, then
`VecTransporterW` on the cleared integer vectors), setting `ok = 0` if the transporter is empty and
otherwise `ok = 1` with the compact coset in `ra`, `rh`, within `time C d b L s |xs|` instructions.
All new cells lie in `[f, f + alloc C d b L s |xs|)`; memory below `f` and the registers `pq`,
`pa`, `ph`, `pxs`, `pys`, `beta`, `half` (the registers below `7`) are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (32 + (C.r + 178)))))) {dim b L s f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xs ys : List (Fin dim → ℚ)}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hxs : VecListAt w x.mem (x.regs pxs) xs.get f)
    (hys : VecListAt w x.mem (x.regs pys) ys.get f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbxs : ∀ v ∈ xs, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbys : ∀ v ∈ ys, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G) (hL : (2 * dim + 1) * b + 1 ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim b L s xs.length)) :
    ∃ y, ExecWithin w (program C) x y (time C dim b L s xs.length) ∧
      (match tupleTransporter O Q a H xs ys with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C dim b L s xs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 7 → y.regs r = x.regs r := by
  have h2 : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : Fits w 1 := h2.of_le (by norm_num)
  have hxl : x.mem (x.regs pxs) = xs.length := hxs.2.1
  have hyl : x.mem (x.regs pys) = ys.length := hys.2.1
  have hal : alloc C dim b L s xs.length = xs.length * eqAlloc C dim b L s := rfl
  by_cases hl : xs.length = ys.length
  · have hfxl : Fits w xs.length := hfit.of_le (by have := hxs.1; omega)
    have hfyl : Fits w ys.length := hfit.of_le (by have := hys.1; omega)
    unfold program
    wram_exec [hxl, hyl, eq_true hl]
    refine WP.name fun y₁ hy₁ => ?_
    have hjj₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    have r₁ : ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 8 → y₁.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ jj := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ ly := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ lx := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
      have n₈ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
      subst hy₁
      wram_simp
    have hI₁ : Inv C w y₁ Q G a H xs ys f (eqAlloc C dim b L s) s (y₁.regs jj) y₁ := by
      rw [hjj₁]
      refine ⟨fun r _ _ => rfl, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
        by subst hy₁; wram_simp [hxl], by rw [r₁ frontier (by simp), hf],
        by rw [r₁ frontier (by simp), hf]; omega, fun c _ => rfl, ?_⟩
      show y₁.regs ok = 1 ∧ GLPairAt w y₁.mem (y₁.regs ra) a (y₁.regs frontier) ∧
        GLPairListAt w y₁.mem (y₁.regs rh) H (y₁.regs frontier) ∧ a ∈ G ∧ (∀ h ∈ H, h ∈ G) ∧
        H.length ≤ s
      have hra : y₁.regs ra = x.regs pa := by subst hy₁; wram_simp
      have hrh : y₁.regs rh = x.regs ph := by subst hy₁; wram_simp
      rw [hra, hrh, em₁, r₁ frontier (by simp), hf]
      exact ⟨by subst hy₁; wram_simp, ha, hH, haG, hHG, hs₁⟩
    have y₁lx : y₁.regs lx = xs.length := by subst hy₁; wram_simp [hxl]
    obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := lx) (N := xs.length)
      (body := body C) (T := eqTime C dim b L s)
      (fun j z => Inv C w y₁ Q G a H xs ys f (eqAlloc C dim b L s) s j z)
      (fun z hz => hz.2.2.2.1)
      (fun z hz hlt => body_step C hw y₁ (by rw [r₁ beta (by simp)]; exact hbeta)
        (by rw [r₁ half (by simp)]; exact hhalf) (by rw [em₁, r₁ pq (by simp)]; exact hQ)
        (by rw [em₁, r₁ pxs (by simp)]; exact hxs) (by rw [em₁, r₁ pys (by simp)]; exact hys)
        hl hbQ hbxs hbys hG hL hs₂ hfit z hz hlt)
      (by rw [hjj₁]; exact Nat.zero_le _) hI₁
    rw [hjj₁, Nat.sub_zero] at hy₂
    refine WP.of_execWithin hy₂ ?_
    obtain ⟨hreg₂, -, -, -, hlo₂, hhi₂, hmem₂, hmatch₂⟩ := hI₂
    have hT : xs.length * (eqTime C dim b L s + 2) = xs.length * (eqTime C dim b L s + 2) := rfl
    refine ⟨by unfold time; omega, ?_, hlo₂, by rw [hal]; exact hhi₂,
      fun c hc => by rw [hmem₂ c hc, em₁], fun r hr => by
        rw [hreg₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)), r₁ r (by omega)]⟩
    rw [List.take_length, show ys.take xs.length = ys by rw [hl, List.take_length]] at hmatch₂
    cases hit : tupleTransporter O Q a H xs ys with
    | none =>
      rw [hit] at hmatch₂
      exact hmatch₂
    | some p =>
      rw [hit] at hmatch₂
      exact ⟨hmatch₂.1, hmatch₂.2.1, hmatch₂.2.2.1⟩
  · have hnone := tupleTransporter_eq_none_of_length_ne O Q xs ys a H hl
    have hfxl : Fits w xs.length := hfit.of_le (by have := hxs.1; omega)
    have hfyl : Fits w ys.length := hfit.of_le (by have := hys.1; omega)
    unfold program
    wram_exec [hxl, hyl, eq_false hl]
    refine ⟨by unfold time; omega, ?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c hc => by wram_simp, fun r hr => ?_⟩
    · rw [hnone]
      wram_simp
    · have n₁ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ rh := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ ra := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : r ≠ ly := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : r ≠ lx := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : r ≠ two := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : r ≠ one := Fin.ne_of_val_ne (by simp; omega)
      wram_simp

/-- **Lemma 11 (tuples) on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ}
    (gr : Fin (32 + (32 + (32 + (32 + (C.r + 178))))) → Fin r') (hgr : gr.Injective)
    (hw : 2 ≤ w) (x : Data r') {dim b L s f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {G : Subgroup (GL (Fin dim) ℤ)} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xs ys : List (Fin dim → ℚ)}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (ha : GLPairAt w x.mem (x.regs (gr pa)) a f) (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f)
    (hxs : VecListAt w x.mem (x.regs (gr pxs)) xs.get f)
    (hys : VecListAt w x.mem (x.regs (gr pys)) ys.get f)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbxs : ∀ v ∈ xs, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbys : ∀ v ∈ ys, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hG : ∀ g ∈ G, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L) (haG : a ∈ G)
    (hHG : ∀ h ∈ H, h ∈ G) (hL : (2 * dim + 1) * b + 1 ≤ L)
    (hs₁ : H.length ≤ s) (hs₂ : Nat.log 2 (3 ^ (dim * dim)) ≤ s)
    (hfit : Fits w (f + alloc C dim b L s xs.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C dim b L s xs.length) ∧
      (match tupleTransporter O Q a H xs ys with
        | none => y.regs (gr ok) = 0
        | some p => y.regs (gr ok) = 1 ∧
            GLPairAt w y.mem (y.regs (gr ra)) p.1 (y.regs (gr frontier)) ∧
            GLPairListAt w y.mem (y.regs (gr rh)) p.2 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C dim b L s xs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 7 →
        y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C hw (x.comap gr) hf hbeta hhalf hQ ha hH hxs hys hbQ hbxs hbys hG haG hHG hL hs₁ hs₂
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

/-- The digit bound used for tuples at input height `b`: the entries of `Q`-isometries have at most
`isoBits d b + 1` digits, the cleared vectors at most `(2 d + 1) b + 1`. -/
def tupL (d b : ℕ) : ℕ := IntBoundW.isoBits d b + (2 * d + 1) * b + 1

set_option maxHeartbeats 1000000 in
/-- **Lemma 11 (tuples), for `Q`-isometries**, with the explicit digit bound `tupL d b` and the
generator bound `|H| + 2 d²`: `exec` for `G = aut Q`, a positive definite `Q`, and `a`, `H`
isometries of `Q`. The instruction bound is
`time C d b (tupL d b) (|H| + 2 d²) |xs|`, explicit in `d`, `3^d`, `2^d`, `|xs|`, `|H|`, `b` and the
membership contract's bound `citedPolyBound C.c`. -/
theorem exec_isometry (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + (32 + (32 + (C.r + 178)))))) {dim b f : ℕ}
    {Q : Matrix (Fin dim) (Fin dim) ℚ} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {xs ys : List (Fin dim → ℚ)}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hxs : VecListAt w x.mem (x.regs pxs) xs.get f)
    (hys : VecListAt w x.mem (x.regs pys) ys.get f)
    (hQpd : Q.PosDef) (haQ : IsQIsometry Q a) (hHQ : ∀ h ∈ H, IsQIsometry Q h)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbxs : ∀ v ∈ xs, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hbys : ∀ v ∈ ys, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc C dim b (tupL dim b) (H.length + 2 * (dim * dim)) xs.length)) :
    ∃ y, ExecWithin w (program C) x y
        (time C dim b (tupL dim b) (H.length + 2 * (dim * dim)) xs.length) ∧
      (match tupleTransporter O Q a H xs ys with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C dim b (tupL dim b) (H.length + 2 * (dim * dim)) xs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + (32 + (32 + (32 + (C.r + 178))))), r.val < 7 → y.regs r = x.regs r :=
  exec C hw x (G := aut Q) hf hbeta hhalf hQ ha hH hxs hys hbQ hbxs hbys
    (fun g hg r c => ((VecTransporterW.digitLen_le_isoL hw hQpd hbQ) g hg r c).trans
      (by unfold VecTransporterW.isoL tupL; nlinarith))
    haQ hHQ (by unfold tupL; omega) (Nat.le_add_right _ _)
    (VecTransporterW.log_le_add dim H.length) hfit

end TupleTransW

end SingleExponentialLIP.WordRAM
