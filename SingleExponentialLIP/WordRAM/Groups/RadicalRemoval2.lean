import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval

/-!
# Removing the solvable radical on the word RAM, part 2: the combined action

Continuation of `WordRAM/Groups/RadicalRemoval.lean` (Lemma 9). This part computes the combined
action `combPerm Rg` of `Algorithm/RadicalRemoval.lean` on `Fin (3^d + (3^d + 2^d))` for group
elements given by their permutations `permOf3 g` and `permOf2 g`, from the socle data of the
radical (the stored chain and `basisInv` of `Socle.mod3List Rg`, `SocleFiltrationW`):

* `CombElemW` (60 registers): `combPerm Rg g` at the frontier (`PermAt`), in three phases:
  `front` (`mod3Mat g` and `mod3Mat g⁻¹` from `permOf3 g` and its inverse by `Mat3OfPermW` and
  `PermInv`, then the graded matrices `gradedOf Rg g`, `gradedOf Rg g⁻¹` by `SocleGradedW`),
  `flags` (the two products by `Mat3MulOneW`), and `fill` (the graded action by `ResPermW` in base
  `3`, or the identity by `IdFillW`, then the blocks of `permOf3 g` and `permOf2 g` by
  `OffsetCopyW`, `combPerm_val`, `gradedPerm_val`);
* `CombListW`: `L.map (combPerm Rg)` from `L.map permOf3` and `L.map permOf2` (`PermListAt`);
* `Mat3ListW`: `Socle.mod3List L` (`Mat3ListAt`) from `L.map permOf3`;
* `PermOf2ListW`: `S.map permOf2` from the integer matrices `S` (`GLListAt`).

All routines (namespace `RadicalRemovalW`) follow the allocation discipline of
`docs/BIGNUM_BRIEF.md`; none calls a cited code,
so the hazard of reserved cells does not arise here. No numbered lemma of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RadicalRemovalW

namespace CombElemW

open Algorithm Algorithm.RadicalRemoval Matrix

/-! #### Registers -/

/-- Bank register `Mat3OfPermW.pp`. -/
abbrev oPp : Fin 60 := 0
/-- Bank register `Mat3OfPermW.dd`. -/
abbrev oDd : Fin 60 := 1
/-- Bank register `Mat3OfPermW.dst`. -/
abbrev oDst : Fin 60 := 2
/-- Bank register `PermInv.pa`. -/
abbrev vPa : Fin 60 := 0
/-- Bank register `PermInv.frontier`. -/
abbrev vFr : Fin 60 := 2
/-- Bank register `PermInv.res`. -/
abbrev vRes : Fin 60 := 3
/-- Bank register `SocleGradedW.pD`. -/
abbrev gPD : Fin 60 := 14
/-- Bank register `SocleGradedW.pI`. -/
abbrev gPI : Fin 60 := 15
/-- Bank register `SocleGradedW.pg`. -/
abbrev gPg : Fin 60 := 16
/-- Bank register `SocleGradedW.dim`. -/
abbrev gDim : Fin 60 := 17
/-- Bank register `SocleGradedW.fr`. -/
abbrev gFr : Fin 60 := 18
/-- Bank register `SocleGradedW.res`. -/
abbrev gRes : Fin 60 := 19
/-- Bank register `Mat3MulOneW.pa`. -/
abbrev mPa : Fin 60 := 0
/-- Bank register `Mat3MulOneW.pb`. -/
abbrev mPb : Fin 60 := 1
/-- Bank register `Mat3MulOneW.dd`. -/
abbrev mDd : Fin 60 := 2
/-- Bank register `Mat3MulOneW.flag`. -/
abbrev mFlag : Fin 60 := 3
/-- Bank register `ResPermW.pr`. -/
abbrev rPr : Fin 60 := 14
/-- Bank register `ResPermW.nd`. -/
abbrev rNd : Fin 60 := 15
/-- Bank register `ResPermW.base`. -/
abbrev rBase : Fin 60 := 16
/-- Bank register `ResPermW.off`. -/
abbrev rOff : Fin 60 := 17
/-- Bank register `ResPermW.dst`. -/
abbrev rDst : Fin 60 := 18
/-- Bank register `IdFillW.dst`. -/
abbrev iDst : Fin 60 := 0
/-- Bank register `IdFillW.nn`. -/
abbrev iNn : Fin 60 := 1
/-- Bank register `IdFillW.off`. -/
abbrev iOff : Fin 60 := 2
/-- Bank register `OffsetCopyW.src`. -/
abbrev cSrc : Fin 60 := 0
/-- Bank register `OffsetCopyW.dst`. -/
abbrev cDst : Fin 60 := 1
/-- Bank register `OffsetCopyW.nn`. -/
abbrev cNn : Fin 60 := 2
/-- Bank register `OffsetCopyW.off`. -/
abbrev cOff : Fin 60 := 3
/-- Input: the address of `permOf3 g` (`PermAt`; preserved). -/
abbrev p3 : Fin 60 := 37
/-- Input: the address of `permOf2 g` (`PermAt`; preserved). -/
abbrev p2 : Fin 60 := 38
/-- Input: the address of the stored chain (`ChainAt`; preserved). -/
abbrev pD : Fin 60 := 39
/-- Input: the address of `basisInv` (preserved). -/
abbrev pI : Fin 60 := 40
/-- Input: the dimension `d` (preserved). -/
abbrev dim : Fin 60 := 41
/-- The frontier. -/
abbrev frontier : Fin 60 := 42
/-- The result: the address of `combPerm Rg g`, the initial frontier. -/
abbrev res : Fin 60 := 43
/-- `3^d`. -/
abbrev n3 : Fin 60 := 44
/-- `2^d`. -/
abbrev n2 : Fin 60 := 45
/-- The degree `3^d + 3^d + 2^d`. -/
abbrev ntot : Fin 60 := 46
/-- The address of `mod3Mat g`. -/
abbrev a0 : Fin 60 := 47
/-- The address of `(permOf3 g)⁻¹`. -/
abbrev pinv : Fin 60 := 48
/-- The address of `mod3Mat g⁻¹`. -/
abbrev b0 : Fin 60 := 49
/-- The address of `gradedOf Rg g`. -/
abbrev ga : Fin 60 := 50
/-- The address of `gradedOf Rg g⁻¹`. -/
abbrev gb : Fin 60 := 51
/-- The first product flag, then both. -/
abbrev fl1 : Fin 60 := 52
/-- The second product flag. -/
abbrev fl2 : Fin 60 := 53
/-- Scratch. -/
abbrev t : Fin 60 := 54
/-- Constant one. -/
abbrev one : Fin 60 := 55
/-- Constant two. -/
abbrev two : Fin 60 := 56
/-- Constant three. -/
abbrev three : Fin 60 := 57
/-- Constant zero. -/
abbrev zero : Fin 60 := 58
/-- `d²`. -/
abbrev dd : Fin 60 := 59

/-- A register of the own part (`37 ≤ q`) is outside a bank of `k ≤ 37` registers. -/
theorem bank_ne {k : ℕ} (hk : k ≤ 60) {q : Fin 60} (hq : 37 ≤ q.val) (h : k ≤ 37) (i : Fin k) :
    natBank hk i ≠ q :=
  natBank_ne hk (by omega) i

/-! #### Program -/

/-- `Mat3OfPermW` in the bank. -/
def mat3Code : Code .standard 60 := Mat3OfPermW.program.rename (natBank (by norm_num))
/-- `PermInv` in the bank. -/
def invCode : Code .standard 60 := PermInv.program.rename (natBank (by norm_num))
/-- `SocleGradedW` in the bank. -/
def gradCode : Code .standard 60 := SocleGradedW.program.rename (natBank (by norm_num))
/-- `Mat3MulOneW` in the bank. -/
def mulCode : Code .standard 60 := Mat3MulOneW.program.rename (natBank (by norm_num))
/-- `ResPermW` in the bank. -/
def resPermCode : Code .standard 60 := ResPermW.program.rename (natBank (by norm_num))
/-- `IdFillW` in the bank. -/
def idCode : Code .standard 60 := IdFillW.program.rename (natBank (by norm_num))
/-- `OffsetCopyW` in the bank. -/
def copyCode : Code .standard 60 := OffsetCopyW.program.rename (natBank (by norm_num))

/-- The first phase, part 1: the reductions modulo 3 of `g` and `g⁻¹`. -/
def front1 : Code .standard 60 := ram[
  one ← #1; two ← #2; zero ← #0; three ← #3; res ← frontier;
  n3 ← *p3; n2 ← *p2; ntot ← n3 + n3; ntot ← ntot + n2; dd ← dim * dim;
  a0 ← res + one; a0 ← a0 + ntot;
  oPp ← p3; oDd ← dim; oDst ← a0; ⟪mat3Code⟫;
  t ← a0 + dd; vPa ← p3; vFr ← t; ⟪invCode⟫; pinv ← vRes;
  b0 ← pinv + one; b0 ← b0 + n3;
  oPp ← pinv; oDd ← dim; oDst ← b0; ⟪mat3Code⟫ ]

/-- The first phase, part 2: the graded matrices. -/
def front2 : Code .standard 60 := ram[
  t ← b0 + dd; gPD ← pD; gPI ← pI; gPg ← a0; gDim ← dim; gFr ← t; ⟪gradCode⟫; ga ← gRes;
  t ← ga + dd; gPD ← pD; gPI ← pI; gPg ← b0; gDim ← dim; gFr ← t; ⟪gradCode⟫; gb ← gRes ]

/-- The first phase. -/
def front : Code .standard 60 := ram[ ⟪front1⟫; ⟪front2⟫ ]

/-- The second phase: `fl1 ← [A B = 1] · [B A = 1]` for the graded matrices `A`, `B`. -/
def flags : Code .standard 60 := ram[
  mPa ← ga; mPb ← gb; mDd ← dim; ⟪mulCode⟫; fl1 ← mFlag;
  mPa ← gb; mPb ← ga; mDd ← dim; ⟪mulCode⟫; fl2 ← mFlag; fl1 ← fl1 * fl2 ]

/-- The third phase, the graded block: `3^d + gradedPerm` from the graded matrix (`ResPermW`, base
`3`) when both products are `1`, and `3^d + k` otherwise. -/
def second : Code .standard 60 := ram[
  t ← res + one; t ← t + n3;
  if fl1 = one then [ rPr ← ga; rNd ← dim; rBase ← three; rOff ← n3; rDst ← t; ⟪resPermCode⟫ ]
  else [ iDst ← t; iNn ← n3; iOff ← n3; ⟪idCode⟫ ] ]

/-- The last phase: the blocks of `permOf3 g` and of `permOf2 g` (shifted by `2 · 3^d`), the
degree, and the frontier. -/
def blocks : Code .standard 60 := ram[
  t ← p3 + one; cSrc ← t; t ← res + one; cDst ← t; cNn ← n3; cOff ← zero; ⟪copyCode⟫;
  t ← p2 + one; cSrc ← t; t ← res + one; t ← t + n3; t ← t + n3; cDst ← t; cNn ← n2;
  t ← n3 + n3; cOff ← t; ⟪copyCode⟫; *res ← ntot; frontier ← gb + dd ]

/-- **The combined action of one element** (refines `combPerm Rg g`). -/
def program : Code .standard 60 := ram[ ⟪front⟫; ⟪flags⟫; ⟪second⟫; ⟪blocks⟫ ]

/-- The instruction bound of the first phase, part 1. -/
def front1Time (D : ℕ) : ℕ := 2 * Mat3OfPermW.time D + PermInv.time (3 ^ D) + 30

/-- The instruction bound of the first phase, part 2. -/
def front2Time (D : ℕ) : ℕ := 2 * SocleGradedW.time D + 20

/-- The instruction bound of the first phase. -/
def frontTime (D : ℕ) : ℕ := front1Time D + front2Time D

/-- The instruction bound. -/
def time (D : ℕ) : ℕ :=
  frontTime D + 2 * Mat3MulOneW.time D + ResPermW.time D 3 + IdFillW.time (3 ^ D) +
    OffsetCopyW.time (3 ^ D) + OffsetCopyW.time (2 ^ D) + 60

/-- The degree of the combined action. -/
def deg (D : ℕ) : ℕ := 3 ^ D + (3 ^ D + 2 ^ D)

/-- The cells used: the result (`deg + 1`), the two reductions and graded matrices (`4 d²`),
`(permOf3 g)⁻¹` (`3^d + 1`), and the scratch of `SocleGradedW`, `ResPermW`, `Mat3MulOneW`. -/
def alloc (D : ℕ) : ℕ := deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40

/-! #### The first phase -/

/-- The addresses of the first phase, from the frontier `f`. -/
def addrA0 (D f : ℕ) : ℕ := f + 1 + deg D
/-- The address of `(permOf3 g)⁻¹`. -/
def addrInv (D f : ℕ) : ℕ := addrA0 D f + D * D
/-- The address of `mod3Mat g⁻¹`. -/
def addrB0 (D f : ℕ) : ℕ := addrInv D f + 1 + 3 ^ D
/-- The address of `gradedOf Rg g`. -/
def addrGA (D f : ℕ) : ℕ := addrB0 D f + D * D
/-- The address of `gradedOf Rg g⁻¹`. -/
def addrGB (D f : ℕ) : ℕ := addrGA D f + D * D

/-- The own registers fixed by the setup of the first phase. -/
structure Fixed (x : Data 60) (D f : ℕ) (y : Data 60) : Prop where
  p3_eq : y.regs p3 = x.regs p3
  p2_eq : y.regs p2 = x.regs p2
  pD_eq : y.regs pD = x.regs pD
  pI_eq : y.regs pI = x.regs pI
  dim_eq : y.regs dim = D
  fr_eq : y.regs frontier = f
  res_eq : y.regs res = f
  n3_eq : y.regs n3 = 3 ^ D
  n2_eq : y.regs n2 = 2 ^ D
  ntot_eq : y.regs ntot = deg D
  dd_eq : y.regs dd = D * D
  one_eq : y.regs one = 1
  three_eq : y.regs three = 3
  zero_eq : y.regs zero = 0
  a0_eq : y.regs a0 = addrA0 D f

/-- `Fixed` survives a call in the bank. -/
theorem Fixed.bank {x y y' : Data 60} {D f : ℕ} (h : Fixed x D f y)
    (h' : ∀ q : Fin 60, 37 ≤ q.val → y'.regs q = y.regs q) : Fixed x D f y' :=
  ⟨(h' p3 (by decide)).trans h.p3_eq, (h' p2 (by decide)).trans h.p2_eq,
    (h' pD (by decide)).trans h.pD_eq, (h' pI (by decide)).trans h.pI_eq,
    (h' dim (by decide)).trans h.dim_eq, (h' frontier (by decide)).trans h.fr_eq,
    (h' res (by decide)).trans h.res_eq, (h' n3 (by decide)).trans h.n3_eq,
    (h' n2 (by decide)).trans h.n2_eq, (h' ntot (by decide)).trans h.ntot_eq,
    (h' dd (by decide)).trans h.dd_eq, (h' one (by decide)).trans h.one_eq,
    (h' three (by decide)).trans h.three_eq, (h' zero (by decide)).trans h.zero_eq,
    (h' a0 (by decide)).trans h.a0_eq⟩

/-- The registers that the first phase writes after its setup. -/
def Scratch (r : Fin 60) : Prop :=
  r.val < 37 ∨ r = t ∨ r = pinv ∨ r = b0 ∨ r = ga ∨ r = gb ∨ r = fl1 ∨ r = fl2

instance (r : Fin 60) : Decidable (Scratch r) := by unfold Scratch; infer_instance

/-- `Fixed` survives writing a scratch register. -/
theorem Fixed.set {x y : Data 60} {D f : ℕ} (h : Fixed x D f y) {r : Fin 60} {v : ℕ}
    (hr : Scratch r := by decide) : Fixed x D f (y.set r v) := by
  have hne : ∀ q : Fin 60, 37 ≤ q.val → q ≠ t → q ≠ pinv → q ≠ b0 → q ≠ ga → q ≠ gb →
      q ≠ fl1 → q ≠ fl2 → q ≠ r := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ hqr
    subst hqr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
    · omega
    · exact h₁ hr
    · exact h₂ hr
    · exact h₃ hr
    · exact h₄ hr
    · exact h₅ hr
    · exact h₆ hr
    · exact h₇ hr
  have e : ∀ q : Fin 60, 37 ≤ q.val → q ≠ t → q ≠ pinv → q ≠ b0 → q ≠ ga → q ≠ gb →
      q ≠ fl1 → q ≠ fl2 → (y.set r v).regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    Data.set_regs_of_ne (hne q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇) v
  exact ⟨(e p3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h.p3_eq,
    (e p2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.p2_eq,
    (e pD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.pD_eq,
    (e pI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.pI_eq,
    (e dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.dim_eq,
    (e frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h.fr_eq,
    (e res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.res_eq,
    (e n3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.n3_eq,
    (e n2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.n2_eq,
    (e ntot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.ntot_eq,
    (e dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.dd_eq,
    (e one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.one_eq,
    (e three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.three_eq,
    (e zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.zero_eq,
    (e a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.a0_eq⟩

/-- Address equations. -/
theorem addr_eqs (D f : ℕ) : deg D = 3 ^ D + (3 ^ D + 2 ^ D) ∧ addrA0 D f = f + 1 + deg D ∧
    addrInv D f = addrA0 D f + D * D ∧ addrB0 D f = addrInv D f + 1 + 3 ^ D ∧
    addrGA D f = addrB0 D f + D * D ∧ addrGB D f = addrGA D f + D * D :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The state after the first part**: the fixed registers, `b0`, the reductions of `g` and `g⁻¹`
at `addrA0` and `addrB0`, memory below `addrA0` unchanged. -/
structure Front1Post (x : Data 60) {D : ℕ} (g : GL (Fin D) ℤ) (f : ℕ) (y : Data 60) : Prop where
  fixed : Fixed x D f y
  b0_eq : y.regs b0 = addrB0 D f
  mem_lt : ∀ c < addrA0 D f, y.mem c = x.mem c
  matA0 : Mat3At y.mem (addrA0 D f) (mod3Mat g.1)
  matB0 : Mat3At y.mem (addrB0 D f) (mod3Mat g⁻¹.1)

set_option maxHeartbeats 1000000 in
/-- **The first phase, part 1**: `mod3Mat g` (`Mat3OfPermW` on `permOf3 g`), `(permOf3 g)⁻¹ =
permOf3 g⁻¹` (`PermInv`), and `mod3Mat g⁻¹` (`Mat3OfPermW`). -/
theorem front1_exec {w : ℕ} (x : Data 60) {D f : ℕ} {g : GL (Fin D) ℤ}
    (hf : x.regs frontier = f) (hdim : x.regs dim = D)
    (hp3 : PermAt w x.mem (x.regs p3) (permOf3 g) f)
    (hp2 : PermAt w x.mem (x.regs p2) (permOf2 g) f) (hfit : Fits w (f + alloc D)) :
    ∃ y, ExecWithin w front1 x y (front1Time D) ∧ Front1Post x g f y := by
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs p3 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs p2 = p := ⟨_, rfl⟩
  rw [hP3] at hp3
  rw [hP2] at hp2
  obtain ⟨hdeg, ha0, hai, hb0, -, -⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hDD : D ≤ D * D := Nat.le_mul_self D
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have hn3 : x.mem P3 = 3 ^ D := hp3.2.1
  have hn2 : x.mem P2 = 2 ^ D := hp2.2.1
  have hP3f := hp3.1
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  have f₁ : Fits w 3 := hfit.of_le (by omega)
  have f₂ : Fits w (3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have f₃ : Fits w (3 ^ D + 3 ^ D + 2 ^ D) := hfit.of_le (by omega)
  have f₄ : Fits w (D * D) := hfit.of_le (by omega)
  have f₅ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (f + 1 + (3 ^ D + 3 ^ D + 2 ^ D)) := hfit.of_le (by omega)
  have f₇ : Fits w (addrA0 D f + D * D) := hfit.of_le (by omega)
  have f₈ : Fits w (addrInv D f + 1) := hfit.of_le (by omega)
  have f₉ : Fits w (addrInv D f + 1 + 3 ^ D) := hfit.of_le (by omega)
  unfold front1 front1Time
  wram_exec [hf, hP3, hP2, hn3, hn2, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hF₁ : Fixed x D f y₁ := by
    subst hy₁
    refine ⟨by wram_simp [hP3], by wram_simp [hP2], by wram_simp, by wram_simp,
      by wram_simp [hdim], by wram_simp [hf], by wram_simp [hf], by wram_simp [hn3],
      by wram_simp [hn2], by wram_simp; omega, by wram_simp [hdim], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp; omega⟩
  -- `mod3Mat g`
  wram_call (Mat3OfPermW.exec (y₁.comap (natBank (k := 12) (n := 60) (by norm_num)))
      (D := D) (PP := P3) (DST := addrA0 D f) (F := addrA0 D f + D * D) (g := g)
      (by show y₁.regs oPp = P3; subst hy₁; wram_simp [hP3])
      (by show y₁.regs oDd = D; subst hy₁; wram_simp [hdim])
      (by show y₁.regs oDst = addrA0 D f; subst hy₁; wram_simp; omega)
      (by show PermAt w y₁.mem P3 (permOf3 g) _; rw [em₁]; exact hp3.mono (by omega))
      le_rfl (Or.inl (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hA₂, hm₂, -, -, -⟩, hout₂⟩
  have hF₂ : Fixed x D f y₂ := hF₁.bank fun q hq => hout₂ q (bank_ne _ hq (by norm_num))
  have hA₂' : Mat3At y₂.mem (addrA0 D f) (mod3Mat g.1) := hA₂
  have hm₂' : ∀ e, (e < addrA0 D f ∨ addrA0 D f + D * D ≤ e) → y₂.mem e = x.mem e :=
    fun e he => by rw [← em₁]; exact hm₂ e he
  wram_exec [hF₂.a0_eq, hF₂.dd_eq, hF₂.p3_eq, hP3]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hF₃ : Fixed x D f y₃ := by
    subst hy₃
    repeat' refine Fixed.set ?_
    exact hF₂
  -- `(permOf3 g)⁻¹`
  wram_call (PermInv.exec (y₃.comap (natBank (k := 12) (n := 60) (by norm_num)))
      (N := 3 ^ D) (σ := permOf3 g) (f := addrInv D f)
      (by show y₃.regs vFr = addrInv D f; subst hy₃; wram_simp; omega)
      (by
        show PermAt w y₃.mem (y₃.regs vPa) (permOf3 g) (addrInv D f)
        rw [em₃, show y₃.regs vPa = P3 by subst hy₃; wram_simp]
        exact (hp3.mono_mem fun c hc => hm₂' c (Or.inl (by omega))).mono (by omega))
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hI₄, hfr₄, hm₄, -⟩, hout₄⟩
  have hF₄ : Fixed x D f y₄ := hF₃.bank fun q hq => hout₄ q (bank_ne _ hq (by norm_num))
  have hres₄' : y₄.regs vRes = addrInv D f := hres₄
  have hI₄' : PermAt w y₄.mem (addrInv D f) (permOf3 g⁻¹) (addrB0 D f) := by
    have h := hI₄
    rw [← map_inv] at h
    refine ⟨by omega, h.2.1, h.2.2⟩
  have hm₄' : ∀ c < addrInv D f, y₄.mem c = y₂.mem c := fun c hc => by rw [hm₄ c hc, em₃]
  wram_exec [hres₄', hF₄.one_eq, hF₄.n3_eq, hF₄.dim_eq]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hF₅ : Fixed x D f y₅ := by
    subst hy₅
    repeat' refine Fixed.set ?_
    exact hF₄
  have y₅b0 : y₅.regs b0 = addrB0 D f := by subst hy₅; wram_simp; omega
  -- `mod3Mat g⁻¹`
  wram_call (Mat3OfPermW.exec (y₅.comap (natBank (k := 12) (n := 60) (by norm_num)))
      (D := D) (PP := addrInv D f) (DST := addrB0 D f) (F := addrB0 D f + D * D) (g := g⁻¹)
      (by show y₅.regs oPp = addrInv D f; subst hy₅; wram_simp)
      (by show y₅.regs oDd = D; subst hy₅; wram_simp [hF₄.dim_eq])
      (by show y₅.regs oDst = addrB0 D f; subst hy₅; wram_simp; omega)
      (by show PermAt w y₅.mem (addrInv D f) (permOf3 g⁻¹) _; rw [em₅]; exact hI₄'.mono (by omega))
      le_rfl (Or.inl (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hB₆, hm₆, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin 60, 37 ≤ q.val → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q (bank_ne _ hq (by norm_num))
  have hm₆' : ∀ c < addrB0 D f, y₆.mem c = y₄.mem c := fun c hc => by
    rw [hm₆ c (Or.inl hc), em₅]
  refine ⟨by omega, hF₅.bank k₆, by rw [k₆ b0 (by decide), y₅b0], fun c hc => ?_, ?_, hB₆⟩
  · rw [hm₆' c (by omega), hm₄' c (by omega), hm₂' c (Or.inl hc)]
  · exact hA₂'.frame fun e he => by rw [hm₆' _ (by omega), hm₄' _ (by omega)]

/-- **The state after the first phase**: the fixed registers, `ga`, `gb`, the graded matrices of
`g` and `g⁻¹` at `addrGA`, `addrGB`, memory below `addrA0` unchanged. -/
structure FrontPost (x : Data 60) {D : ℕ} (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (g : GL (Fin D) ℤ) (f : ℕ) (y : Data 60) : Prop where
  fixed : Fixed x D f y
  ga_eq : y.regs ga = addrGA D f
  gb_eq : y.regs gb = addrGB D f
  mem_lt : ∀ c < addrA0 D f, y.mem c = x.mem c
  matA : Mat3At y.mem (addrGA D f) (Socle.gradedMat gens (mod3Mat g.1))
  matB : Mat3At y.mem (addrGB D f) (Socle.gradedMat gens (mod3Mat g⁻¹.1))

set_option maxHeartbeats 1000000 in
/-- **The first phase, part 2**: the graded matrices of `g` and `g⁻¹` (`SocleGradedW`). -/
theorem front2_exec {w : ℕ} {x : Data 60} (y : Data 60) {D f PD PI : ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {g : GL (Fin D) ℤ}
    (hpD : x.regs pD = PD) (hpI : x.regs pI = PI) (hC : ChainAt x.mem PD gens)
    (hCF : PD + D + 1 + D ≤ f) (hI : Mat3At x.mem PI (Socle.basisInv gens)) (hIF : PI + D * D ≤ f)
    (hy : Front1Post x g f y) (hfit : Fits w (f + alloc D)) :
    ∃ z, ExecWithin w front2 y z (front2Time D) ∧ FrontPost x gens g f z := by
  obtain ⟨hdeg, ha0, hai, hb0, hga, hgb⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hDD : D ≤ D * D := Nat.le_mul_self D
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  have hF := hy.fixed
  have hC₀ : ChainAt y.mem PD gens := hC.frame fun e he => hy.mem_lt _ (by omega)
  have hI₀ : Mat3At y.mem PI (Socle.basisInv gens) := hI.frame fun e he => hy.mem_lt _ (by omega)
  have f₁ : Fits w (addrGA D f) := hfit.of_le (by omega)
  have f₂ : Fits w (addrGB D f) := hfit.of_le (by omega)
  unfold front2 front2Time
  wram_exec [hy.b0_eq, hF.dd_eq, hF.pD_eq, hF.pI_eq, hF.a0_eq, hF.dim_eq, hpD, hpI]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- `gradedOf Rg g`
  wram_call (SocleGradedW.exec (y₁.comap (natBank (k := 37) (n := 60) (by norm_num)))
      (D := D) (gens := gens) (g := mod3Mat g.1) (PD := PD) (PI := PI) (PGg := addrA0 D f)
      (F := addrGA D f)
      (by show y₁.regs gPD = PD; subst hy₁; wram_simp)
      (by show y₁.regs gPI = PI; subst hy₁; wram_simp)
      (by show y₁.regs gPg = addrA0 D f; subst hy₁; wram_simp)
      (by show y₁.regs gDim = D; subst hy₁; wram_simp)
      (by show y₁.regs gFr = addrGA D f; subst hy₁; wram_simp; omega)
      (by show ChainAt y₁.mem PD gens; rw [em₁]; exact hC₀) (by omega)
      (by show Mat3At y₁.mem PI _; rw [em₁]; exact hI₀) (by omega)
      (by show Mat3At y₁.mem (addrA0 D f) _; rw [em₁]; exact hy.matA0) (by omega)
      (hfit.of_le (by unfold SocleGradedW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hGA₂, -, hm₂, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 60, 37 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (bank_ne _ hq (by norm_num))
  have hF₁ : Fixed x D f y₁ := by
    subst hy₁
    repeat' refine Fixed.set ?_
    exact hF
  have hF₂ : Fixed x D f y₂ := hF₁.bank k₂
  have hres₂' : y₂.regs gRes = addrGA D f := hres₂
  have hGA₂' : Mat3At y₂.mem (addrGA D f) (Socle.gradedMat gens (mod3Mat g.1)) := hGA₂
  have hm₂' : ∀ c < addrGA D f, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have y₂b0 : y₂.regs b0 = addrB0 D f := by rw [k₂ b0 (by decide)]; subst hy₁; wram_simp [hy.b0_eq]
  have hB₂ : Mat3At y₂.mem (addrB0 D f) (mod3Mat g⁻¹.1) := hy.matB0.frame fun e he => by
    rw [hm₂' _ (by omega)]
  have hC₂ : ChainAt y₂.mem PD gens := hC₀.frame fun e he => hm₂' _ (by omega)
  have hI₂ : Mat3At y₂.mem PI (Socle.basisInv gens) := hI₀.frame fun e he => hm₂' _ (by omega)
  wram_exec [hres₂', hF₂.dd_eq, hF₂.pD_eq, hF₂.pI_eq, y₂b0, hF₂.dim_eq, hpD, hpI]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `gradedOf Rg g⁻¹`
  wram_call (SocleGradedW.exec (y₃.comap (natBank (k := 37) (n := 60) (by norm_num)))
      (D := D) (gens := gens) (g := mod3Mat g⁻¹.1) (PD := PD) (PI := PI) (PGg := addrB0 D f)
      (F := addrGB D f)
      (by show y₃.regs gPD = PD; subst hy₃; wram_simp)
      (by show y₃.regs gPI = PI; subst hy₃; wram_simp)
      (by show y₃.regs gPg = addrB0 D f; subst hy₃; wram_simp)
      (by show y₃.regs gDim = D; subst hy₃; wram_simp)
      (by show y₃.regs gFr = addrGB D f; subst hy₃; wram_simp; omega)
      (by show ChainAt y₃.mem PD gens; rw [em₃]; exact hC₂) (by omega)
      (by show Mat3At y₃.mem PI _; rw [em₃]; exact hI₂) (by omega)
      (by show Mat3At y₃.mem (addrB0 D f) _; rw [em₃]; exact hB₂) (by omega)
      (hfit.of_le (by unfold SocleGradedW.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hGB₄, -, hm₄, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin 60, 37 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (bank_ne _ hq (by norm_num))
  have hres₄' : y₄.regs gRes = addrGB D f := hres₄
  have hm₄' : ∀ c < addrGB D f, y₄.mem c = y₂.mem c := fun c hc => by rw [hm₄ c hc, em₃]
  have hF₃ : Fixed x D f y₃ := by
    subst hy₃
    repeat' refine Fixed.set ?_
    exact hF₂
  have hF₄ : Fixed x D f y₄ := hF₃.bank k₄
  have y₄ga : y₄.regs ga = addrGA D f := by rw [k₄ ga (by decide)]; subst hy₃; wram_simp
  wram_exec [hres₄']
  refine ⟨hF₄.set, by wram_simp [y₄ga], by wram_simp, fun c hc => ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₄' c (by omega), hm₂' c (by omega)]
    exact hy.mem_lt c hc
  · wram_simp
    exact hGA₂'.frame fun e he => hm₄' _ (by omega)
  · wram_simp
    exact hGB₄

/-! #### The second phase: the products -/

/-- The product of two indicators is the indicator of the conjunction. -/
theorem ind_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 1 else 0 : ℕ) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

set_option maxHeartbeats 1000000 in
/-- **The second phase**: `fl1` is `1` exactly when the graded matrices of `g` and `g⁻¹` are inverse
to each other (two calls of `Mat3MulOneW`). Memory is unchanged. -/
theorem flags_exec {w : ℕ} {x : Data 60} (y : Data 60) {D f : ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {g : GL (Fin D) ℤ}
    (hy : FrontPost x gens g f y) (hfit : Fits w (f + alloc D)) :
    ∃ z, ExecWithin w flags y z (2 * Mat3MulOneW.time D + 11) ∧ Fixed x D f z ∧
      z.regs ga = addrGA D f ∧ z.regs gb = addrGB D f ∧ z.mem = y.mem ∧
      z.regs fl1 = if Socle.gradedMat gens (mod3Mat g.1) * Socle.gradedMat gens (mod3Mat g⁻¹.1) = 1 ∧
        Socle.gradedMat gens (mod3Mat g⁻¹.1) * Socle.gradedMat gens (mod3Mat g.1) = 1 then 1 else 0 := by
  obtain ⟨hdeg, ha0, hai, hb0, hga, hgb⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  have hF := hy.fixed
  unfold flags
  wram_exec [hy.ga_eq, hy.gb_eq, hF.dim_eq]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (Mat3MulOneW.exec (y₁.comap (natBank (k := 16) (n := 60) (by norm_num)))
      (D := D) (PA := addrGA D f) (PB := addrGB D f) (F := addrGB D f + D * D)
      (A := Socle.gradedMat gens (mod3Mat g.1)) (B := Socle.gradedMat gens (mod3Mat g⁻¹.1))
      (by show y₁.regs mPa = addrGA D f; subst hy₁; wram_simp)
      (by show y₁.regs mPb = addrGB D f; subst hy₁; wram_simp)
      (by show y₁.regs mDd = D; subst hy₁; wram_simp)
      (by show Mat3At y₁.mem _ _; rw [em₁]; exact hy.matA)
      (by show Mat3At y₁.mem _ _; rw [em₁]; exact hy.matB) (by omega) le_rfl
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hm₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 60, 37 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (bank_ne _ hq (by norm_num))
  have hfl₂' : y₂.regs mFlag = _ := hfl₂
  have hm₂' : y₂.mem = y.mem := by rw [← em₁]; exact hm₂
  have hF₁ : Fixed x D f y₁ := by
    subst hy₁
    repeat' refine Fixed.set ?_
    exact hF
  have hF₂ := hF₁.bank k₂
  have y₂ga : y₂.regs ga = addrGA D f := by rw [k₂ ga (by decide)]; subst hy₁; wram_simp [hy.ga_eq]
  have y₂gb : y₂.regs gb = addrGB D f := by rw [k₂ gb (by decide)]; subst hy₁; wram_simp [hy.gb_eq]
  wram_exec [hfl₂', y₂ga, y₂gb, hF₂.dim_eq]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (Mat3MulOneW.exec (y₃.comap (natBank (k := 16) (n := 60) (by norm_num)))
      (D := D) (PA := addrGB D f) (PB := addrGA D f) (F := addrGB D f + D * D)
      (A := Socle.gradedMat gens (mod3Mat g⁻¹.1)) (B := Socle.gradedMat gens (mod3Mat g.1))
      (by show y₃.regs mPa = addrGB D f; subst hy₃; wram_simp)
      (by show y₃.regs mPb = addrGA D f; subst hy₃; wram_simp)
      (by show y₃.regs mDd = D; subst hy₃; wram_simp)
      (by show Mat3At y₃.mem _ _; rw [em₃, hm₂']; exact hy.matB)
      (by show Mat3At y₃.mem _ _; rw [em₃, hm₂']; exact hy.matA) le_rfl (by omega)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hfl₄, hm₄, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin 60, 37 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (bank_ne _ hq (by norm_num))
  have hfl₄' : y₄.regs mFlag = _ := hfl₄
  have hF₃ : Fixed x D f y₃ := by
    subst hy₃
    repeat' refine Fixed.set ?_
    exact hF₂
  have hF₄ := hF₃.bank k₄
  have y₄fl1 : y₄.regs fl1 = if Socle.gradedMat gens (mod3Mat g.1) *
      Socle.gradedMat gens (mod3Mat g⁻¹.1) = 1 then 1 else 0 := by
    rw [k₄ fl1 (by decide)]; subst hy₃; wram_simp
  have y₄ga : y₄.regs ga = addrGA D f := by rw [k₄ ga (by decide)]; subst hy₃; wram_simp [y₂ga]
  have y₄gb : y₄.regs gb = addrGB D f := by rw [k₄ gb (by decide)]; subst hy₃; wram_simp [y₂gb]
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  have f₂ : Fits w ((if Socle.gradedMat gens (mod3Mat g.1) *
      Socle.gradedMat gens (mod3Mat g⁻¹.1) = 1 then 1 else 0) *
      (if Socle.gradedMat gens (mod3Mat g⁻¹.1) * Socle.gradedMat gens (mod3Mat g.1) = 1 then 1
        else 0)) := by
    rw [ind_mul]; split_ifs <;> simp_all
  wram_exec [hfl₄', y₄fl1]
  refine ⟨((hF₄.set).set), by wram_simp [y₄ga], by wram_simp [y₄gb],
    by wram_simp [hm₄, em₃, hm₂'], ?_⟩
  wram_simp
  exact ind_mul _ _

/-! #### The third phase: the graded block -/

/-- The value written for the graded block, from the graded matrix. -/
theorem value_eq_vecNum {D : ℕ} {m : ℕ → ℕ} {p : ℕ} {A : Matrix (Fin D) (Fin D) (ZMod 3)}
    (hA : Mat3At m p A) (k : ℕ) (hk : k < 3 ^ D) :
    MatVecBW.value m p D 3 k = SocleF.vecNum (A *ᵥ SocleF.vecOf k hk) := by
  rw [SocleF.vecNum_mulVec_of_mem hA, SocleF.vecNum_vecOf]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The graded block**: `3^d + gradedPerm Rg g k` at `f + 1 + 3^d + k` (`ResPermW` in base `3` on
the graded matrix when the products are `1`, `IdFillW` otherwise; `gradedPerm_val`). -/
theorem second_exec {w : ℕ} {x : Data 60} (y : Data 60) {D f : ℕ} {Rg : List (GL (Fin D) ℤ)}
    {g : GL (Fin D) ℤ} (hF : Fixed x D f y) (hga : y.regs ga = addrGA D f)
    (hgb : y.regs gb = addrGB D f)
    (hA : Mat3At y.mem (addrGA D f) (gradedOf Rg g))
    (hfl : y.regs fl1 = if gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧
      gradedOf Rg g⁻¹ * gradedOf Rg g = 1 then 1 else 0)
    (hfit : Fits w (f + alloc D)) :
    ∃ z, ExecWithin w second y z (ResPermW.time D 3 + IdFillW.time (3 ^ D) + 15) ∧
      Fixed x D f z ∧ z.regs gb = addrGB D f ∧
      (∀ (k : ℕ) (hk : k < 3 ^ D),
        z.mem (f + 1 + 3 ^ D + k) = 3 ^ D + (gradedPerm Rg g ⟨k, hk⟩ : ℕ)) ∧
      ∀ e, (e < f + 1 + 3 ^ D ∨ f + 1 + 3 ^ D + 3 ^ D ≤ e) → z.mem e = y.mem e := by
  obtain ⟨hdeg, ha0, hai, hb0, hga', hgb'⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  have f₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 1 + 3 ^ D) := hfit.of_le (by omega)
  have y₀gb : y.regs gb = addrGB D f := hgb
  unfold second
  by_cases hc : gradedOf Rg g * gradedOf Rg g⁻¹ = 1 ∧ gradedOf Rg g⁻¹ * gradedOf Rg g = 1
  · have hfl1 : y.regs fl1 = 1 := by rw [hfl, ite_eq_left hc]
    wram_exec [hF.res_eq, hF.one_eq, hF.n3_eq, hfl1, hga, hF.dim_eq, hF.three_eq]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
    have hA3 : ∀ e < D * D, y₂.mem (addrGA D f + e) < 3 := fun e he => by
      have hD : 0 < D := by rcases Nat.eq_zero_or_pos D with h | h <;> simp_all
      have := hA.lt ⟨e / D, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)⟩
        ⟨e % D, Nat.mod_lt _ hD⟩
      simp only at this
      rw [em₂, ← Nat.div_add_mod' e D, ← Nat.add_assoc]
      exact this
    wram_call (ResPermW.exec (y₂.comap (natBank (k := 24) (n := 60) (by norm_num)))
        (D := D) (B := 3) (PR := addrGA D f) (DST := f + 1 + 3 ^ D) (OFF := 3 ^ D)
        (F := addrGB D f + D * D) (by norm_num)
        (by show y₂.regs rPr = addrGA D f; subst hy₂; wram_simp)
        (by show y₂.regs rNd = D; subst hy₂; wram_simp)
        (by show y₂.regs rBase = 3; subst hy₂; wram_simp)
        (by show y₂.regs rOff = 3 ^ D; subst hy₂; wram_simp)
        (by show y₂.regs rDst = f + 1 + 3 ^ D; subst hy₂; wram_simp)
        hA3 (by omega) (Or.inl (by omega)) (by omega) (by omega) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₃ ⟨⟨hout₃, hm₃, -, -, -, -, -⟩, hframe₃⟩
    have k₃ : ∀ q : Fin 60, 37 ≤ q.val → y₃.regs q = y₂.regs q :=
      fun q hq => hframe₃ q (bank_ne _ hq (by norm_num))
    have hF₂ : Fixed x D f y₂ := by
      subst hy₂
      repeat' refine Fixed.set ?_
      exact hF
    refine ⟨by omega, hF₂.bank k₃, by rw [k₃ gb (by decide)]; subst hy₂; wram_simp [y₀gb],
      fun k hk => ?_, fun e he => ?_⟩
    · have h := hout₃ k hk
      rw [h, RadicalF.gradedPerm_val, ite_eq_left hc, value_eq_vecNum (by rw [em₂]; exact hA)]
    · rw [hm₃ e he, em₂]
  · have hfl1 : y.regs fl1 = 0 := by rw [hfl, ite_eq_right hc]
    wram_exec [hF.res_eq, hF.one_eq, hF.n3_eq, hfl1]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
    wram_call (IdFillW.exec (y₂.comap (natBank (k := 7) (n := 60) (by norm_num)))
        (DST := f + 1 + 3 ^ D) (n := 3 ^ D) (OFF := 3 ^ D) (F := addrGB D f)
        (by show y₂.regs iDst = f + 1 + 3 ^ D; subst hy₂; wram_simp)
        (by show y₂.regs iNn = 3 ^ D; subst hy₂; wram_simp)
        (by show y₂.regs iOff = 3 ^ D; subst hy₂; wram_simp)
        (by omega) (by omega) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₃ ⟨⟨hout₃, hm₃, -, -, -⟩, hframe₃⟩
    have k₃ : ∀ q : Fin 60, 37 ≤ q.val → y₃.regs q = y₂.regs q :=
      fun q hq => hframe₃ q (bank_ne _ hq (by norm_num))
    have hF₂ : Fixed x D f y₂ := by
      subst hy₂
      repeat' refine Fixed.set ?_
      exact hF
    refine ⟨by omega, hF₂.bank k₃, by rw [k₃ gb (by decide)]; subst hy₂; wram_simp [y₀gb],
      fun k hk => ?_, fun e he => ?_⟩
    · have h := hout₃ k hk
      rw [h, RadicalF.gradedPerm_val, ite_eq_right hc]
    · rw [hm₃ e he, em₂]

/-! #### The last phase and the program -/

set_option maxHeartbeats 1000000 in
/-- **The blocks of `permOf3 g` and `permOf2 g`**, the degree cell, and the frontier. -/
theorem blocks_exec {w : ℕ} {x : Data 60} (y : Data 60) {D f : ℕ} {Rg : List (GL (Fin D) ℤ)}
    {g : GL (Fin D) ℤ} (hF : Fixed x D f y) (hgb : y.regs gb = addrGB D f)
    (hp3 : PermAt w y.mem (x.regs p3) (permOf3 g) f)
    (hp2 : PermAt w y.mem (x.regs p2) (permOf2 g) f)
    (hsec : ∀ (k : ℕ) (hk : k < 3 ^ D),
      y.mem (f + 1 + 3 ^ D + k) = 3 ^ D + (gradedPerm Rg g ⟨k, hk⟩ : ℕ))
    (hfit : Fits w (f + alloc D)) :
    ∃ z, ExecWithin w blocks y z (OffsetCopyW.time (3 ^ D) + OffsetCopyW.time (2 ^ D) + 25) ∧
      z.regs res = f ∧ PermAt w z.mem f (combPerm Rg g) (z.regs frontier) ∧
      z.regs frontier = addrGB D f + D * D ∧
      (∀ c < f, z.mem c = y.mem c) ∧ z.regs p3 = x.regs p3 ∧ z.regs p2 = x.regs p2 ∧
      z.regs pD = x.regs pD ∧ z.regs pI = x.regs pI ∧ z.regs dim = D := by
  obtain ⟨hdeg, ha0, hai, hb0, hga', hgb'⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs p3 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs p2 = p := ⟨_, rfl⟩
  rw [hP3] at hp3
  rw [hP2] at hp2
  have hP3f := hp3.1
  have hP2f := hp2.1
  have f₁ : Fits w (P3 + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (P2 + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (f + 1 + 3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have f₄ : Fits w (3 ^ D + 3 ^ D) := hfit.of_le (by omega)
  have f₅ : Fits w (addrGB D f + D * D) := hfit.of_le (by omega)
  unfold blocks
  wram_exec [hF.p3_eq, hP3, hF.one_eq, hF.res_eq, hF.n3_eq, hF.zero_eq]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (OffsetCopyW.exec (y₁.comap (natBank (k := 8) (n := 60) (by norm_num)))
      (SRC := P3 + 1) (DST := f + 1) (n := 3 ^ D) (OFF := 0) (F := addrGB D f + D * D)
      (by show y₁.regs cSrc = P3 + 1; subst hy₁; wram_simp)
      (by show y₁.regs cDst = f + 1; subst hy₁; wram_simp)
      (by show y₁.regs cNn = 3 ^ D; subst hy₁; wram_simp)
      (by show y₁.regs cOff = 0; subst hy₁; wram_simp)
      (Or.inl (by omega)) (by omega) (by omega)
      (fun c hc => by
        show 0 + y₁.mem (P3 + 1 + c) ≤ _
        rw [em₁]
        have := hp3.apply_lt hc
        omega)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hout₂, hm₂, -, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ q : Fin 60, 37 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q (bank_ne _ hq (by norm_num))
  have hF₁ : Fixed x D f y₁ := by
    subst hy₁
    repeat' refine Fixed.set ?_
    exact hF
  have hF₂ := hF₁.bank k₂
  have hm₂' : ∀ e, (e < f + 1 ∨ f + 1 + 3 ^ D ≤ e) → y₂.mem e = y.mem e := fun e he => by
    rw [← em₁]; exact hm₂ e he
  wram_exec [hF₂.p2_eq, hP2, hF₂.one_eq, hF₂.res_eq, hF₂.n3_eq, hF₂.n2_eq]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (OffsetCopyW.exec (y₃.comap (natBank (k := 8) (n := 60) (by norm_num)))
      (SRC := P2 + 1) (DST := f + 1 + 3 ^ D + 3 ^ D) (n := 2 ^ D) (OFF := 3 ^ D + 3 ^ D)
      (F := addrGB D f + D * D)
      (by show y₃.regs cSrc = P2 + 1; subst hy₃; wram_simp)
      (by show y₃.regs cDst = f + 1 + 3 ^ D + 3 ^ D; subst hy₃; wram_simp)
      (by show y₃.regs cNn = 2 ^ D; subst hy₃; wram_simp)
      (by show y₃.regs cOff = 3 ^ D + 3 ^ D; subst hy₃; wram_simp)
      (Or.inl (by omega)) (by omega) (by omega)
      (fun c hc => by
        show 3 ^ D + 3 ^ D + y₃.mem (P2 + 1 + c) ≤ _
        rw [em₃, hm₂' _ (Or.inl (by omega))]
        have := hp2.apply_lt hc
        omega)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hout₄, hm₄, -, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ q : Fin 60, 37 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q (bank_ne _ hq (by norm_num))
  have hF₃ : Fixed x D f y₃ := by
    subst hy₃
    repeat' refine Fixed.set ?_
    exact hF₂
  have hF₄ := hF₃.bank k₄
  have y₄gb : y₄.regs gb = addrGB D f := by
    rw [k₄ gb (by decide)]; subst hy₃; wram_simp; rw [k₂ gb (by decide)]; subst hy₁; wram_simp [hgb]
  have hm₄' : ∀ e, (e < f + 1 + 3 ^ D + 3 ^ D ∨ f + 1 + 3 ^ D + 3 ^ D + 2 ^ D ≤ e) →
      y₄.mem e = y₂.mem e := fun e he => by rw [hm₄ e he, em₃]
  wram_exec [hF₄.res_eq, hF₄.ntot_eq, y₄gb, hF₄.dd_eq]
  refine ⟨by wram_simp [hF₄.res_eq], ?_, by wram_simp, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [Data.set_regs_self]; omega,
      by rw [Data.set_mem_apply, Data.write_mem_self, hdeg], fun e => ?_⟩
    have he := e.2
    have hfe : f + 1 + (e : ℕ) ≠ f := by omega
    rw [Data.set_mem_apply, Data.write_mem_of_ne hfe, RadicalF.combPerm_val]
    by_cases h₁ : (e : ℕ) < 3 ^ D
    · rw [dite_eq_left h₁, hm₄' _ (Or.inl (by omega))]
      have h := hout₂ e h₁
      rw [em₁] at h
      rw [h, Nat.zero_add]
      exact hp3.2.2 ⟨e, h₁⟩
    · rw [dite_eq_right h₁]
      by_cases h₂ : (e : ℕ) - 3 ^ D < 3 ^ D
      · rw [dite_eq_left h₂, hm₄' _ (Or.inl (by omega)), hm₂' _ (Or.inr (by omega))]
        rw [show f + 1 + (e : ℕ) = f + 1 + 3 ^ D + ((e : ℕ) - 3 ^ D) by omega]
        exact hsec _ h₂
      · rw [dite_eq_right h₂]
        have h := hout₄ ((e : ℕ) - 3 ^ D - 3 ^ D) (by omega)
        rw [em₃, hm₂' _ (Or.inl (by omega))] at h
        rw [show f + 1 + (e : ℕ) = f + 1 + 3 ^ D + 3 ^ D + ((e : ℕ) - 3 ^ D - 3 ^ D) by omega, h,
          hp2.2.2 ⟨(e : ℕ) - 3 ^ D - 3 ^ D, by omega⟩]
  · have hcf : c ≠ f := by omega
    rw [Data.set_mem_apply, Data.write_mem_of_ne hcf, hm₄' c (Or.inl (by omega)),
      hm₂' c (Or.inl (by omega))]
  · wram_simp [hF₄.p3_eq]
  · wram_simp [hF₄.p2_eq]
  · wram_simp [hF₄.pD_eq]
  · wram_simp [hF₄.pI_eq]
  · wram_simp [hF₄.dim_eq]

/-- The final frontier offset. -/
theorem addrGB_add_le (D f : ℕ) : addrGB D f + D * D ≤ f + alloc D := by
  obtain ⟨hdeg, ha0, hai, hb0, hga', hgb'⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hal : alloc D = deg D + 3 ^ D + 6 * (D * D) + D + 3 ^ D + 3 ^ D + 40 := rfl
  omega

/-- **The combined action of one element** (refines `combPerm Rg g` exactly). With `permOf3 g` at
`p3` and `permOf2 g` at `p2` (`PermAt`), the stored chain of `Socle.mod3List Rg` at `PD`
(`ChainAt`) and its `basisInv` at `PI` (`Mat3At`), all below the frontier `f`, `d` in `dim`, and
`f + alloc d` fitting a word, `program` writes `combPerm Rg g` (a permutation of
`Fin (3^d + (3^d + 2^d))`) at `f` (`PermAt`), leaves `f` in `res`, and sets the frontier to
`addrGB d f + d² ≤ f + alloc d`, within `time d` instructions. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 60) {D f PD PI : ℕ} {Rg : List (GL (Fin D) ℤ)} {g : GL (Fin D) ℤ}
    (hf : x.regs frontier = f) (hdim : x.regs dim = D) (hpD : x.regs pD = PD)
    (hpI : x.regs pI = PI) (hp3 : PermAt w x.mem (x.regs p3) (permOf3 g) f)
    (hp2 : PermAt w x.mem (x.regs p2) (permOf2 g) f) (hC : ChainAt x.mem PD (Socle.mod3List Rg))
    (hCF : PD + D + 1 + D ≤ f) (hI : Mat3At x.mem PI (Socle.basisInv (Socle.mod3List Rg)))
    (hIF : PI + D * D ≤ f) (hfit : Fits w (f + alloc D)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = f ∧
      PermAt w y.mem f (combPerm Rg g) (y.regs frontier) ∧
      y.regs frontier = addrGB D f + D * D ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs p3 = x.regs p3 ∧ y.regs p2 = x.regs p2 ∧ y.regs pD = PD ∧ y.regs pI = PI ∧
      y.regs dim = D := by
  obtain ⟨hdeg, ha0, hai, hb0, hga', hgb'⟩ := addr_eqs D f
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  obtain ⟨y₁, hy₁, hp₁⟩ := front1_exec (g := g) x hf hdim hp3 hp2 hfit
  obtain ⟨y₂, hy₂, hp₂⟩ := front2_exec y₁ hpD hpI hC hCF hI hIF hp₁ hfit
  obtain ⟨y₃, hy₃, hF₃, hga₃, hgb₃, hm₃, hfl₃⟩ := flags_exec y₂ hp₂ hfit
  obtain ⟨y₄, hy₄, hF₄, hgb₄, hsec₄, hm₄⟩ := second_exec (Rg := Rg) y₃ hF₃ hga₃ hgb₃
    (by rw [hm₃]; exact hp₂.matA) hfl₃ hfit
  have hm₄x : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [hm₄ c (Or.inl (by omega)), hm₃, hp₂.mem_lt c (by omega)]
  obtain ⟨y₅, hy₅, hres₅, hP₅, hfr₅, hm₅, hp3₅, hp2₅, hpD₅, hpI₅, hdim₅⟩ :=
    blocks_exec (Rg := Rg) y₄ hF₄ hgb₄ (hp3.mono_mem fun c hc => hm₄x c hc)
      (hp2.mono_mem fun c hc => hm₄x c hc) hsec₄ hfit
  have hfront : ExecWithin w front x y₂ (front1Time D + front2Time D) := by
    unfold front
    exact hy₁.seq hy₂
  unfold program
  wram_exec
  refine WP.of_execWithin hfront ?_
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  refine WP.seq (WP.of_execWithin hy₄ ?_)
  refine WP.of_execWithin hy₅ ?_
  refine ⟨?_, hres₅, hP₅, hfr₅, fun c hc => by rw [hm₅ c hc, hm₄x c hc], hp3₅, hp2₅,
    by rw [hpD₅, hpD], by rw [hpI₅, hpI], hdim₅⟩
  unfold time frontTime
  omega

end CombElemW

/-! ### `CombListW`: the combined action of a list of elements -/

namespace CombListW

open Algorithm Algorithm.RadicalRemoval

/-- The bank of `CombElemW`. -/
abbrev ebank : Fin 60 → Fin 74 := natBank (by norm_num)
/-- Bank register `CombElemW.p3`. -/
abbrev eP3 : Fin 74 := 37
/-- Bank register `CombElemW.p2`. -/
abbrev eP2 : Fin 74 := 38
/-- Bank register `CombElemW.pD`. -/
abbrev ePD : Fin 74 := 39
/-- Bank register `CombElemW.pI`. -/
abbrev ePI : Fin 74 := 40
/-- Bank register `CombElemW.dim`. -/
abbrev eDim : Fin 74 := 41
/-- Bank register `CombElemW.frontier`. -/
abbrev eFr : Fin 74 := 42
/-- Bank register `CombElemW.res`. -/
abbrev eRes : Fin 74 := 43
/-- Input: the address of `L.map permOf3` (`PermListAt`; preserved). -/
abbrev q3 : Fin 74 := 60
/-- Input: the address of `L.map permOf2` (`PermListAt`; preserved). -/
abbrev q2 : Fin 74 := 61
/-- Input: the address of the stored chain (preserved). -/
abbrev pD : Fin 74 := 62
/-- Input: the address of `basisInv` (preserved). -/
abbrev pI : Fin 74 := 63
/-- Input: the dimension (preserved). -/
abbrev dim : Fin 74 := 64
/-- The frontier. -/
abbrev frontier : Fin 74 := 65
/-- The result: the address of the list, the initial frontier. -/
abbrev res : Fin 74 := 66
/-- The length of the list. -/
abbrev n : Fin 74 := 67
/-- Loop index. -/
abbrev kk : Fin 74 := 68
/-- Scratch. -/
abbrev t : Fin 74 := 69
/-- Constant one. -/
abbrev one : Fin 74 := 70
/-- The address of the first pointer of `L.map permOf3`. -/
abbrev q31 : Fin 74 := 71
/-- The address of the first pointer of `L.map permOf2`. -/
abbrev q21 : Fin 74 := 72
/-- The address of the first pointer of the output list. -/
abbrev res1 : Fin 74 := 73

/-- One element: `CombElemW` at the frontier, and its pointer in the output. -/
def body : Code .standard 74 := ram[
  t ← q31 + kk; t ← *t; eP3 ← t; t ← q21 + kk; t ← *t; eP2 ← t; ePD ← pD; ePI ← pI;
  eDim ← dim; eFr ← frontier; ⟪CombElemW.program.rename ebank⟫; frontier ← eFr;
  t ← res1 + kk; *t ← eRes; kk ← kk + one ]

/-- All elements. -/
def loop : Code .standard 74 := .loop (.lt kk n) body

/-- Reserve the output list at the frontier, then write the combined permutations above it. -/
def program : Code .standard 74 := ram[
  one ← #1; res ← frontier; n ← *q3; *res ← n; q31 ← q3 + one; q21 ← q2 + one;
  res1 ← res + one; frontier ← res1 + n; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `m` elements of dimension `D`. -/
def time (m D : ℕ) : ℕ := m * (CombElemW.time D + 17) + 11

/-- The cells allocated. -/
def alloc (m D : ℕ) : ℕ := 1 + m + m * CombElemW.alloc D

/-- The invariant after `k` elements. -/
def Inv (w : ℕ) (x : Data 74) {D : ℕ} (Rg L : List (GL (Fin D) ℤ)) (f A : ℕ) (k : ℕ)
    (y : Data 74) : Prop :=
  y.regs q3 = x.regs q3 ∧ y.regs q2 = x.regs q2 ∧ y.regs pD = x.regs pD ∧
    y.regs pI = x.regs pI ∧ y.regs dim = D ∧ y.regs res = f ∧ y.regs n = L.length ∧
    y.regs one = 1 ∧ y.regs q31 = x.regs q3 + 1 ∧ y.regs q21 = x.regs q2 + 1 ∧
    y.regs res1 = f + 1 ∧ f + 1 + L.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 1 + L.length + k * A ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = L.length ∧
    ∀ j (hj : j < L.length), j < k →
      PermAt w y.mem (y.mem (f + 1 + j)) (combPerm Rg L[j]) (y.regs frontier) ∧
        f + 1 + L.length ≤ y.mem (f + 1 + j)

set_option maxHeartbeats 1000000 in
/-- **One element.** -/
theorem body_step {w : ℕ} {x : Data 74} {D f PD PI : ℕ} {Rg L : List (GL (Fin D) ℤ)}
    (hpD : x.regs pD = PD) (hpI : x.regs pI = PI)
    (hq3 : PermListAt w x.mem (x.regs q3) (L.map permOf3) f)
    (hq2 : PermListAt w x.mem (x.regs q2) (L.map permOf2) f)
    (hC : ChainAt x.mem PD (Socle.mod3List Rg)) (hCF : PD + D + 1 + D ≤ f)
    (hI : Mat3At x.mem PI (Socle.basisInv (Socle.mod3List Rg))) (hIF : PI + D * D ≤ f)
    (hfit : Fits w (f + alloc L.length D)) (y : Data 74)
    (hy : Inv w x Rg L f (CombElemW.alloc D) (y.regs kk) y) (hlt : y.regs kk < L.length) :
    ∃ z, ExecWithin w body y z (CombElemW.time D + 15) ∧
      Inv w x Rg L f (CombElemW.alloc D) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hlo, hhi, hmem, hlen, hperm⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hperm
  have hal : alloc L.length D = 1 + L.length + L.length * CombElemW.alloc D := rfl
  have h3 : 0 < 3 ^ D := by positivity
  have h2 : 0 < 2 ^ D := by positivity
  have hkA : (k + 1) * CombElemW.alloc D ≤ L.length * CombElemW.alloc D :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * CombElemW.alloc D + CombElemW.alloc D = (k + 1) * CombElemW.alloc D := by ring
  have hlen3 : (L.map permOf3).length = L.length := List.length_map _
  have hlen2 : (L.map permOf2).length = L.length := List.length_map _
  have hq3f := hq3.1
  have hq2f := hq2.1
  rw [hlen3] at hq3f
  rw [hlen2] at hq2f
  have hfF : Fits w (F + CombElemW.alloc D) := hfit.of_le (by omega)
  have f₁ : Fits w (x.regs q3 + 1 + k) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs q2 + 1 + k) := hfit.of_le (by omega)
  have f₃ : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f₄ : Fits w (k + 1) := hfit.of_le (by omega)
  have hy3 : y.mem (x.regs q3 + 1 + k) = x.mem (x.regs q3 + 1 + k) := hmem _ (by omega)
  have hy2 : y.mem (x.regs q2 + 1 + k) = x.mem (x.regs q2 + 1 + k) := hmem _ (by omega)
  have hP3 : PermAt w y.mem (x.mem (x.regs q3 + 1 + k)) (permOf3 L[k]) F := by
    have h := hq3.2.2 k (by rw [hlen3]; exact hlt)
    rw [List.getElem_map] at h
    exact (h.mono_mem hmem).mono (by omega)
  have hP2 : PermAt w y.mem (x.mem (x.regs q2 + 1 + k)) (permOf2 L[k]) F := by
    have h := hq2.2.2 k (by rw [hlen2]; exact hlt)
    rw [List.getElem_map] at h
    exact (h.mono_mem hmem).mono (by omega)
  have hCy : ChainAt y.mem PD (Socle.mod3List Rg) := hC.frame fun e he => hmem _ (by omega)
  have hIy : Mat3At y.mem PI (Socle.basisInv (Socle.mod3List Rg)) :=
    hI.frame fun e he => hmem _ (by omega)
  unfold body
  wram_exec [h₉, hk, hy3, h₁₀, hy2, h₃, h₄, h₅, hF, hpD, hpI]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (CombElemW.exec (y₁.comap ebank) (D := D) (f := F) (PD := PD) (PI := PI)
      (Rg := Rg) (g := L[k])
      (by show y₁.regs eFr = F; subst hy₁; wram_simp)
      (by show y₁.regs eDim = D; subst hy₁; wram_simp)
      (by show y₁.regs ePD = PD; subst hy₁; wram_simp)
      (by show y₁.regs ePI = PI; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs eP3) _ F; rw [em₁]; subst hy₁; wram_simp; exact hP3)
      (by show PermAt w y₁.mem (y₁.regs eP2) _ F; rw [em₁]; subst hy₁; wram_simp; exact hP2)
      (by show ChainAt y₁.mem PD _; rw [em₁]; exact hCy) (by omega)
      (by show Mat3At y₁.mem PI _; rw [em₁]; exact hIy) (by omega) hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hm₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs eRes = F := hres₂
  have hfr₂' : y₂.regs eFr = CombElemW.addrGB D F + D * D := hfr₂
  have hP₂' : PermAt w y₂.mem F (combPerm Rg L[k]) (CombElemW.addrGB D F + D * D) := by
    rw [← hfr₂']; exact hP₂
  have hlo₂ : F + 1 + (3 ^ D + (3 ^ D + 2 ^ D)) ≤ CombElemW.addrGB D F + D * D := hP₂'.1
  have hhi₂ := CombElemW.addrGB_add_le D F
  have k₂ : ∀ r : Fin 74, 60 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res1 : y₂.regs res1 = f + 1 := by rw [k₂ res1 (by decide)]; subst hy₁; wram_simp [h₁₁]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [h₈]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have hfG : Fits w (CombElemW.addrGB D F + D * D) := hfit.of_le (by omega)
  wram_exec [hres₂', hfr₂', y₂res1, y₂kk, y₂one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j hj hjk => ?_⟩, by wram_simp [y₂kk]⟩
  · wram_simp; rw [k₂ q3 (by decide)]; subst hy₁; wram_simp [h₁]
  · wram_simp; rw [k₂ q2 (by decide)]; subst hy₁; wram_simp [h₂]
  · wram_simp; rw [k₂ pD (by decide)]; subst hy₁; wram_simp [h₃]
  · wram_simp; rw [k₂ pI (by decide)]; subst hy₁; wram_simp [h₄]
  · wram_simp; rw [k₂ dim (by decide)]; subst hy₁; wram_simp [h₅]
  · wram_simp; rw [k₂ res (by decide)]; subst hy₁; wram_simp [h₆]
  · wram_simp; rw [k₂ n (by decide)]; subst hy₁; wram_simp [h₇]
  · wram_simp [y₂one]
  · wram_simp; rw [k₂ q31 (by decide)]; subst hy₁; wram_simp [h₉]
  · wram_simp; rw [k₂ q21 (by decide)]; subst hy₁; wram_simp [h₁₀]
  · wram_simp [y₂res1]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    rw [m₂ f (by omega)]
    exact hlen
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · obtain ⟨hPj, hpj⟩ := hperm j hj hjk'
      have hpj' : y₂.mem (f + 1 + j) = y.mem (f + 1 + j) := m₂ _ (by omega)
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [hpj']
        refine ((hPj.mono_mem m₂).frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega)]
      · wram_simp
        rw [hpj']
        exact hpj
    · subst hjk'
      refine ⟨?_, ?_⟩
      · wram_simp
        exact hP₂'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]
      · wram_simp
        omega

/-- **The combined action of a list** (refines `L.map (combPerm Rg)`). With `L.map permOf3` at `q3`
and `L.map permOf2` at `q2` (`PermListAt`), the stored chain of `Socle.mod3List Rg` at `PD` and
its `basisInv` at `PI`, all below the frontier `f`, and `f + alloc |L| d` fitting a word, `program`
writes the list `L.map (combPerm Rg)` at `f` (`PermListAt`: the length, then one pointer per
element, the permutations above), within `time |L| d` instructions. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 74) {D f PD PI : ℕ} {Rg L : List (GL (Fin D) ℤ)}
    (hf : x.regs frontier = f) (hdim : x.regs dim = D) (hpD : x.regs pD = PD)
    (hpI : x.regs pI = PI) (hq3 : PermListAt w x.mem (x.regs q3) (L.map permOf3) f)
    (hq2 : PermListAt w x.mem (x.regs q2) (L.map permOf2) f)
    (hC : ChainAt x.mem PD (Socle.mod3List Rg)) (hCF : PD + D + 1 + D ≤ f)
    (hI : Mat3At x.mem PI (Socle.basisInv (Socle.mod3List Rg))) (hIF : PI + D * D ≤ f)
    (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w program x y (time L.length D) ∧ y.regs res = f ∧
      PermListAt w y.mem f (L.map (combPerm Rg)) (y.regs frontier) ∧
      f + 1 + L.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc L.length D ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs q3 = x.regs q3 ∧ y.regs q2 = x.regs q2 ∧
      y.regs pD = PD ∧ y.regs pI = PI ∧ y.regs dim = D := by
  have hal : alloc L.length D = 1 + L.length + L.length * CombElemW.alloc D := rfl
  have hlen3 : (L.map permOf3).length = L.length := List.length_map _
  have hq3f := hq3.1
  have hq3len := hq3.2.1
  rw [hlen3] at hq3f hq3len
  have hq2f := hq2.1
  rw [List.length_map] at hq2f
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + L.length) := hfit.of_le (by omega)
  have hfq3 : Fits w (x.regs q3 + 1) := hfit.of_le (by omega)
  have hfq2 : Fits w (x.regs q2 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hq3len]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x Rg L f (CombElemW.alloc D) (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hdim],
      by wram_simp [hf], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c hc => by wram_simp [hf], by wram_simp [hf], fun j hj hj0 => absurd hj0 (by omega)⟩
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, g₅, g₆, -, -, -, -, -, glo, ghi, gmem, glen, gperm⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body)
      (Inv w x Rg L f (CombElemW.alloc D)) (fun y hy => hy.2.2.2.2.2.2.1)
      (body_step hpD hpI hq3 hq2 hC hCF hI hIF hfit) (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; nlinarith, g₆, ⟨?_, ?_, fun j hj => ?_⟩,
    glo, by rw [hal]; omega, gmem, g₁, g₂, by rw [g₃, hpD], by rw [g₄, hpI], g₅⟩
  · rw [List.length_map]; exact glo
  · rw [List.length_map]; exact glen
  · rw [List.length_map] at hj
    rw [List.getElem_map]
    exact (gperm j hj hj).1

/-- `CombListW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (gr : Fin 74 → Fin r') (hgr : gr.Injective) (x : Data r')
    {D f PD PI : ℕ} {Rg L : List (GL (Fin D) ℤ)}
    (hf : x.regs (gr frontier) = f) (hdim : x.regs (gr dim) = D) (hpD : x.regs (gr pD) = PD)
    (hpI : x.regs (gr pI) = PI) (hq3 : PermListAt w x.mem (x.regs (gr q3)) (L.map permOf3) f)
    (hq2 : PermListAt w x.mem (x.regs (gr q2)) (L.map permOf2) f)
    (hC : ChainAt x.mem PD (Socle.mod3List Rg)) (hCF : PD + D + 1 + D ≤ f)
    (hI : Mat3At x.mem PI (Socle.basisInv (Socle.mod3List Rg))) (hIF : PI + D * D ≤ f)
    (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time L.length D) ∧ y.regs (gr res) = f ∧
      PermListAt w y.mem f (L.map (combPerm Rg)) (y.regs (gr frontier)) ∧
      f + 1 + L.length ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc L.length D ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr q3) = x.regs (gr q3) ∧
      y.regs (gr q2) = x.regs (gr q2) ∧ y.regs (gr pD) = PD ∧ y.regs (gr pI) = PI ∧
      y.regs (gr dim) = D ∧ ∀ u, (∀ u', gr u' ≠ u) → y.regs u = x.regs u := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hdim hpD hpI hq3 hq2 hC hCF hI hIF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CombListW

/-! ### `Mat3ListW`: the reductions modulo 3 of a list -/

namespace Mat3ListW

open Algorithm

/-- The bank of `Mat3OfPermW`. -/
abbrev mbank : Fin 12 → Fin 23 := natBank (by norm_num)
/-- Bank register `Mat3OfPermW.pp`. -/
abbrev oPp : Fin 23 := 0
/-- Bank register `Mat3OfPermW.dd`. -/
abbrev oDd : Fin 23 := 1
/-- Bank register `Mat3OfPermW.dst`. -/
abbrev oDst : Fin 23 := 2
/-- Input: the address of `L.map permOf3` (`PermListAt`; preserved). -/
abbrev q3 : Fin 23 := 12
/-- Input: the dimension (preserved). -/
abbrev dim : Fin 23 := 13
/-- The frontier. -/
abbrev frontier : Fin 23 := 14
/-- The result: the address of the matrices, the initial frontier. -/
abbrev res : Fin 23 := 15
/-- The length of the list. -/
abbrev n : Fin 23 := 16
/-- Loop index. -/
abbrev kk : Fin 23 := 17
/-- Scratch. -/
abbrev t : Fin 23 := 18
/-- Constant one. -/
abbrev one : Fin 23 := 19
/-- The address of the first pointer of the input. -/
abbrev q31 : Fin 23 := 20
/-- The address of the next matrix. -/
abbrev dst : Fin 23 := 21
/-- `d²`. -/
abbrev dd : Fin 23 := 22

/-- One matrix. -/
def body : Code .standard 23 := ram[
  t ← q31 + kk; t ← *t; oPp ← t; oDd ← dim; oDst ← dst; ⟪Mat3OfPermW.program.rename mbank⟫;
  dst ← dst + dd; kk ← kk + one ]

/-- All matrices. -/
def loop : Code .standard 23 := .loop (.lt kk n) body

/-- The matrices `mod3Mat g` one after the other at the frontier. -/
def program : Code .standard 23 := ram[
  one ← #1; res ← frontier; n ← *q3; q31 ← q3 + one; dd ← dim * dim; dst ← res; kk ← #0;
  ⟪loop⟫; frontier ← dst ]

/-- The instruction bound. -/
def time (m D : ℕ) : ℕ := m * (Mat3OfPermW.time D + 10) + 10

/-- The cells used (with the slack of `Mat3OfPermW`). -/
def alloc (m D : ℕ) : ℕ := m * (D * D) + 3 ^ D + 8

/-- The invariant after `k` matrices. -/
def Inv (x : Data 23) {D : ℕ} (L : List (GL (Fin D) ℤ)) (f : ℕ) (k : ℕ) (y : Data 23) : Prop :=
  y.regs q3 = x.regs q3 ∧ y.regs dim = D ∧ y.regs res = f ∧ y.regs n = L.length ∧
    y.regs one = 1 ∧ y.regs q31 = x.regs q3 + 1 ∧ y.regs dd = D * D ∧
    y.regs dst = f + k * (D * D) ∧ (∀ c < f, y.mem c = x.mem c) ∧
    ∀ a (ha : a < L.length), a < k → Mat3At y.mem (f + a * (D * D)) (mod3Mat L[a].1)

/-- **The reductions modulo 3 of a list** (refines `Socle.mod3List`). With `L.map permOf3` at `q3`
(`PermListAt`) below the frontier `f`, `d` in `dim`, and `f + alloc |L| d` fitting a word,
`program` writes the matrices `Socle.mod3List L` one after the other at `f` (`Mat3ListAt`, by
`Mat3OfPermW`) and sets the frontier to `f + |L| d²`, within `time |L| d` instructions. Memory below
`f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 23) {D f : ℕ} {L : List (GL (Fin D) ℤ)}
    (hf : x.regs frontier = f) (hdim : x.regs dim = D)
    (hq3 : PermListAt w x.mem (x.regs q3) (L.map permOf3) f)
    (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w program x y (time L.length D) ∧ y.regs res = f ∧
      Mat3ListAt y.mem f (Socle.mod3List L) ∧ y.regs frontier = f + L.length * (D * D) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs q3 = x.regs q3 ∧ y.regs dim = D := by
  have hal : alloc L.length D = L.length * (D * D) + 3 ^ D + 8 := rfl
  have h3 : 0 < 3 ^ D := by positivity
  have hlen3 : (L.map permOf3).length = L.length := List.length_map _
  have hq3f := hq3.1
  have hq3len := hq3.2.1
  rw [hlen3] at hq3f hq3len
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfq3 : Fits w (x.regs q3 + 1) := hfit.of_le (by omega)
  have hDD : Fits w (D * D) := hfit.of_le (by
    rcases Nat.eq_zero_or_pos L.length with h | h
    · have : D * D ≤ 3 ^ D := socle_sq_le_three_pow D
      omega
    · have : D * D ≤ L.length * (D * D) := Nat.le_mul_of_pos_left _ h
      omega)
  unfold program
  wram_exec [hf, hq3len, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, -, -, -, -, gdst, gmem, gmat⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := kk) (limit := n) (body := body) (N := L.length)
      (T := Mat3OfPermW.time D + 8) (Inv x L f) (fun y hy => hy.2.2.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hmem, hmat⟩ := hy
        obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
        rw [hk] at h₈ hmat hlt ⊢
        have hkD : (k + 1) * (D * D) ≤ L.length * (D * D) := Nat.mul_le_mul_right _ hlt
        have hkD' : (k + 1) * (D * D) = k * (D * D) + D * D := Nat.succ_mul _ _
        have hy3 : y.mem (x.regs q3 + 1 + k) = x.mem (x.regs q3 + 1 + k) := hmem _ (by omega)
        have hP0 : PermAt w x.mem (x.mem (x.regs q3 + 1 + k)) (permOf3 L[k]) f := by
          have h := hq3.2.2 k (by rw [hlen3]; exact hlt)
          rw [List.getElem_map] at h
          exact h
        have hPf := hP0.1
        have hP : PermAt w y.mem (x.mem (x.regs q3 + 1 + k)) (permOf3 L[k])
            (f + (k + 1) * (D * D)) := (hP0.mono_mem hmem).mono (by omega)
        have f₁ : Fits w (x.regs q3 + 1 + k) := hfit.of_le (by omega)
        have f₂ : Fits w (f + k * (D * D) + D * D) := hfit.of_le (by omega)
        have f₃ : Fits w (k + 1) := hfit.of_le (by omega)
        unfold body
        wram_exec [h₆, hk, hy3, h₂, h₈]
        refine WP.name fun y₁ hy₁ => ?_
        have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
        wram_call (Mat3OfPermW.exec (y₁.comap mbank) (D := D) (PP := x.mem (x.regs q3 + 1 + k))
            (DST := f + k * (D * D)) (F := f + (k + 1) * (D * D)) (g := L[k])
            (by show y₁.regs oPp = _; subst hy₁; wram_simp)
            (by show y₁.regs oDd = D; subst hy₁; wram_simp)
            (by show y₁.regs oDst = _; subst hy₁; wram_simp)
            (by show PermAt w y₁.mem _ _ _; rw [em₁]; exact hP) (by omega)
            (Or.inl (by omega)) (hfit.of_le (by omega)))
          renamed (natBank_injective _) with y₂ ⟨⟨hA₂, hm₂, -, -, -⟩, hout₂⟩
        have k₂ : ∀ r : Fin 23, 12 ≤ r.val → y₂.regs r = y₁.regs r :=
          fun r hr => hout₂ r (natBank_ne _ hr)
        have y₂dst : y₂.regs dst = f + k * (D * D) := by
          rw [k₂ dst (by decide)]; subst hy₁; wram_simp [h₈]
        have y₂dd : y₂.regs dd = D * D := by rw [k₂ dd (by decide)]; subst hy₁; wram_simp [h₇]
        have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]
        have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [h₅]
        have m₂ : ∀ e, (e < f + k * (D * D) ∨ f + k * (D * D) + D * D ≤ e) →
            y₂.mem e = y.mem e := fun e he => by rw [hm₂ e he, em₁]
        wram_exec [y₂dst, y₂dd, y₂kk, y₂one]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun a ha hak => ?_⟩,
          by wram_simp [y₂kk]⟩
        · wram_simp; rw [k₂ q3 (by decide)]; subst hy₁; wram_simp [h₁]
        · wram_simp; rw [k₂ dim (by decide)]; subst hy₁; wram_simp [h₂]
        · wram_simp; rw [k₂ res (by decide)]; subst hy₁; wram_simp [h₃]
        · wram_simp; rw [k₂ n (by decide)]; subst hy₁; wram_simp [h₄]
        · wram_simp [y₂one]
        · wram_simp; rw [k₂ q31 (by decide)]; subst hy₁; wram_simp [h₆]
        · wram_simp [y₂dd]
        · wram_simp; rw [hkD']; omega
        · wram_simp
          rw [m₂ c (Or.inl (by omega))]
          exact hmem c hc
        · wram_simp
          rcases Nat.lt_succ_iff_lt_or_eq.1 hak with hak | rfl
          · refine (hmat a ha hak).frame fun e he => m₂ _ (Or.inl ?_)
            have : (a + 1) * (D * D) ≤ k * (D * D) := Nat.mul_le_mul_right _ hak
            rw [Nat.succ_mul] at this
            omega
          · exact hA₂)
      (by rw [hkk₁]; exact Nat.zero_le _)
      (by
        rw [hkk₁]
        subst hy₁
        exact ⟨by wram_simp, by wram_simp [hdim], by wram_simp [hf], by wram_simp, by wram_simp,
          by wram_simp, by wram_simp [hdim], by wram_simp [hf]; simp, fun c _ => by wram_simp,
          fun a ha h => absurd h (Nat.not_lt_zero _)⟩)
  rw [hkk₁, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [gdst]
  refine ⟨by unfold time; nlinarith, by wram_simp [g₃], fun a ha => ?_, by wram_simp,
    fun c hc => by wram_simp; exact gmem c hc, by wram_simp [g₁], by wram_simp [g₂]⟩
  wram_simp
  have ha' : a < L.length := by simpa [Socle.mod3List] using ha
  have h := gmat a ha' ha'
  simp only [Socle.mod3List, List.getElem_map]
  exact h

/-- `Mat3ListW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (gr : Fin 23 → Fin r') (hgr : gr.Injective) (x : Data r')
    {D f : ℕ} {L : List (GL (Fin D) ℤ)} (hf : x.regs (gr frontier) = f)
    (hdim : x.regs (gr dim) = D) (hq3 : PermListAt w x.mem (x.regs (gr q3)) (L.map permOf3) f)
    (hfit : Fits w (f + alloc L.length D)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time L.length D) ∧ y.regs (gr res) = f ∧
      Mat3ListAt y.mem f (Socle.mod3List L) ∧
      y.regs (gr frontier) = f + L.length * (D * D) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr q3) = x.regs (gr q3) ∧ y.regs (gr dim) = D ∧
      ∀ u, (∀ u', gr u' ≠ u) → y.regs u = x.regs u := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hdim hq3 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end Mat3ListW

/-! ### `PermOf2ListW`: the actions on `M/2M` of a list of matrices -/

namespace PermOf2ListW

open Algorithm.RadicalRemoval

/-- The bank of `PermOf2W`. -/
abbrev pbank : Fin 41 → Fin 50 := natBank (by norm_num)
/-- Bank register `PermOf2W.pt`. -/
abbrev bPt : Fin 50 := 24
/-- Bank register `PermOf2W.frontier`. -/
abbrev bFrontier : Fin 50 := 25
/-- Bank register `PermOf2W.res`. -/
abbrev bRes : Fin 50 := 26
/-- Input: the address of the matrices (`GLListAt`; preserved). -/
abbrev pl : Fin 50 := 41
/-- The frontier. -/
abbrev frontier : Fin 50 := 42
/-- The result: the address of the list of permutations, the initial frontier. -/
abbrev res : Fin 50 := 43
/-- The length of the list. -/
abbrev n : Fin 50 := 44
/-- Loop index. -/
abbrev kk : Fin 50 := 45
/-- Scratch. -/
abbrev t : Fin 50 := 46
/-- Constant one. -/
abbrev one : Fin 50 := 47
/-- The address of the first pointer of the input list. -/
abbrev pl1 : Fin 50 := 48
/-- The address of the first pointer of the output list. -/
abbrev res1 : Fin 50 := 49

/-- One matrix: its permutation by `PermOf2W` at the frontier, and its pointer in the output. -/
def body : Code .standard 50 := ram[
  t ← pl1 + kk; t ← *t; bPt ← t; bFrontier ← frontier; ⟪PermOf2W.program.rename pbank⟫;
  frontier ← bFrontier; t ← res1 + kk; *t ← bRes; kk ← kk + one ]

/-- All matrices. -/
def loop : Code .standard 50 := .loop (.lt kk n) body

/-- Reserve the output list at the frontier, then write the permutations above it. -/
def program : Code .standard 50 := ram[
  one ← #1; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  frontier ← res1 + n; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `m` matrices of dimension `d`. -/
def time (m d : ℕ) : ℕ := m * (PermOf2W.time d + 10) + 10

/-- The cells allocated. -/
def alloc (m d : ℕ) : ℕ := 1 + m + m * PermOf2W.alloc d

/-- The invariant after `k` matrices. -/
def Inv (w : ℕ) (x : Data 50) {d : ℕ} (S : List (GL (Fin d) ℤ)) (f A : ℕ) (k : ℕ)
    (y : Data 50) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs res = f ∧ y.regs n = S.length ∧
    y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧ y.regs res1 = f + 1 ∧
    f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + S.length + k * A ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = S.length ∧
    ∀ j (hj : j < S.length), j < k →
      PermAt w y.mem (y.mem (f + 1 + j)) (permOf2 S[j]) (y.regs frontier) ∧
        f + 1 + S.length ≤ y.mem (f + 1 + j)

/-- **One matrix.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 50} {d : ℕ} {S : List (GL (Fin d) ℤ)} {f : ℕ}
    (hS : GLListAt w x.mem (x.regs pl) S f) (hfit : Fits w (f + alloc S.length d))
    (y : Data 50) (hy : Inv w x S f (PermOf2W.alloc d) (y.regs kk) y)
    (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w body y z (PermOf2W.time d + 8) ∧
      Inv w x S f (PermOf2W.alloc d) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpl, hres, hn, hone, hpl1, hres1, hlo, hhi, hmem, hlen, hperm⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hperm
  have hal : alloc S.length d = 1 + S.length + S.length * PermOf2W.alloc d := rfl
  have h2 : 0 < 2 ^ d := by positivity
  have hSf := hS.1
  have hkA : (k + 1) * PermOf2W.alloc d ≤ S.length * PermOf2W.alloc d :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * PermOf2W.alloc d + PermOf2W.alloc d = (k + 1) * PermOf2W.alloc d := by ring
  have hfF : Fits w (F + PermOf2W.alloc d) := hfit.of_le (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  obtain ⟨T, hT, hrows, hcols, hent⟩ := hS.2.2 k hlt
  have hT' : IntTableAt w y.mem (x.mem (x.regs pl + 1 + k)) T F :=
    (hT.mono_mem hmem).mono (by omega)
  unfold body
  wram_exec [hpl1, hk, hyk, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bPt = x.mem (x.regs pl + 1 + k) := by subst hy₁; wram_simp
  have e₃ : y₁.regs bFrontier = F := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermOf2W.exec hw (y₁.comap pbank) (T := T) (g := S[k]) (f := F) e₃
      (by show IntTableAt w y₁.mem (y₁.regs bPt) T F; rw [e₁, em₁]; exact hT')
      hrows hcols hent hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs bRes = F := hres₂
  have hfr₂' : y₂.regs bFrontier = F + 1 + 2 ^ d + d * d := hfr₂
  have hP₂' : PermAt w y₂.mem F (permOf2 S[k]) (F + 1 + 2 ^ d + d * d) := by
    rw [← hfr₂']; exact hP₂
  have hal2 : PermOf2W.alloc d = 2 ^ d + d * d + 2 ^ d + 8 := rfl
  have k₂ : ∀ r : Fin 50, 41 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂res1 : y₂.regs res1 = f + 1 := by rw [k₂ res1 (by decide)]; subst hy₁; wram_simp [hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hfG : Fits w (F + 1 + 2 ^ d + d * d) := hfit.of_le (by omega)
  wram_exec [hres₂', hfr₂', y₂res1, y₂kk, y₂one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, fun j hj hjk => ?_⟩,
    by wram_simp [y₂kk]⟩
  · wram_simp; rw [k₂ pl (by decide)]; subst hy₁; wram_simp [hpl]
  · wram_simp; rw [k₂ res (by decide)]; subst hy₁; wram_simp [hres]
  · wram_simp; rw [k₂ n (by decide)]; subst hy₁; wram_simp [hn]
  · wram_simp [y₂one]
  · wram_simp; rw [k₂ pl1 (by decide)]; subst hy₁; wram_simp [hpl1]
  · wram_simp [y₂res1]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    rw [m₂ f (by omega)]
    exact hlen
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · obtain ⟨hPj, hpj⟩ := hperm j hj hjk'
      have hpj' : y₂.mem (f + 1 + j) = y.mem (f + 1 + j) := m₂ _ (by omega)
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [hpj']
        refine ((hPj.mono_mem m₂).frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega)]
      · wram_simp
        rw [hpj']
        exact hpj
    · subst hjk'
      refine ⟨?_, ?_⟩
      · wram_simp
        exact hP₂'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]
      · wram_simp
        omega

/-- **The actions on `M/2M` of a list of matrices** (refines `List.map permOf2`). With a list `S`
of `d × d` integer matrices at `pl` (`GLListAt`) below the frontier `f`, `w ≥ 2`, and
`f + alloc |S| d` fitting a word, `program` writes `S.map permOf2` at `f` (`PermListAt`), within
`time |S| d` instructions. Memory below `f` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 50) {d : ℕ} {S : List (GL (Fin d) ℤ)} {f : ℕ}
    (hf : x.regs frontier = f) (hS : GLListAt w x.mem (x.regs pl) S f)
    (hfit : Fits w (f + alloc S.length d)) :
    ∃ y, ExecWithin w program x y (time S.length d) ∧ y.regs res = f ∧
      PermListAt w y.mem f (S.map permOf2) (y.regs frontier) ∧
      f + 1 + S.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl := by
  have hal : alloc S.length d = 1 + S.length + S.length * PermOf2W.alloc d := rfl
  have hSf := hS.1
  have hSlen := hS.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + S.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hSlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x S f (PermOf2W.alloc d) (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c hc => by wram_simp [hf], by wram_simp [hf], fun j hj hj0 => absurd hj0 (by omega)⟩
  obtain ⟨y₂, hy₂, ⟨hpl₂, hres₂, -, -, -, -, hlo₂, hhi₂, hmem₂, hlen₂, hperm₂⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body)
      (Inv w x S f (PermOf2W.alloc d)) (fun y hy => hy.2.2.1)
      (body_step hw hS hfit) (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; nlinarith, hres₂, ⟨?_, ?_, fun j hj => ?_⟩,
    hlo₂, by rw [hal]; omega, hmem₂, hpl₂⟩
  · rw [List.length_map]; exact hlo₂
  · rw [List.length_map]; exact hlen₂
  · rw [List.length_map] at hj
    rw [List.getElem_map]
    exact (hperm₂ j hj hj).1

/-- `PermOf2ListW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (hw : 2 ≤ w) (g : Fin 50 → Fin r') (hg : g.Injective)
    (x : Data r') {d : ℕ} {S : List (GL (Fin d) ℤ)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hS : GLListAt w x.mem (x.regs (g pl)) S f) (hfit : Fits w (f + alloc S.length d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time S.length d) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (S.map permOf2) (y.regs (g frontier)) ∧
      f + 1 + S.length ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc S.length d ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PermOf2ListW

end RadicalRemovalW

end SingleExponentialLIP.WordRAM
