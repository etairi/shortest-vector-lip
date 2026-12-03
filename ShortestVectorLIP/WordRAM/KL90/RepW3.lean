import ShortestVectorLIP.WordRAM.KL90.RepW2
import ShortestVectorLIP.WordRAM.Groups.Order

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the order test

Word-RAM (Level W) refinement of the order test `altDeg? (order O T) (p + 3)` of
`Algorithm/KL90/RepSearch.lean` (the degree `t ≥ 5` with `t!/2 = |⟨T⟩|`, for `T` of degree `p`).
The order is computed by `OrderW` (`WordRAM/Groups/Order.lean`); the factorials, their halves and
the comparisons by the bignum routines, in the register layout of `IsAltTestW` of the same file
(its factorial step `factBody` and its halving-and-comparison `tailPart` are reused with their
lemmas). No result of the paper is proved here.

## Level F

* `altP s t = decide (5 ≤ t) && t!/2 == s` (`altDeg? s bound = (List.range bound).find? (altP s)`);
  `optCode` (`0` for `none`, `t + 1` for `some t`).

## Program

* `AltDegW C` (`48 + K C` registers, `K C = 96 + OrderW.bk C`; the layout of `IsAltTestW` with
  `OrderW` in the bank at `48` and two more registers `five 19`, `tf 47`): `order O T` (`OrderW`;
  its block stays at `pQ`), `0! = 1` (`factInit`), and for `t < p + 3` (in `kk`): unless found,
  for `t ≥ 5`, `t!/2` and its comparison with the order (`tailPart`, frontier restored), recording
  `t + 1` in `tf` on equality; then `(t + 1)!` (`factBody`). **`tf = optCode (altDeg? (order O T)
  (p + 3))`**.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

/-- The test of the order test at `t`. -/
def altP (s t : ℕ) : Bool := decide (5 ≤ t) && t.factorial / 2 == s

/-- The order test is a search over `List.range`. -/
theorem altDeg?_eq_find (s bound : ℕ) : altDeg? s bound = (List.range bound).find? (altP s) := rfl

/-- An optional index as a word: `0` for `none`, `t + 1` for `some t`. -/
def optCode (o : Option ℕ) : ℕ := o.elim 0 (· + 1)

namespace AltDegW

open IsAltTestW

variable {O : MembershipOracle}

/-- The size of the bank (`OrderW`). -/
abbrev K (C : MembershipCode O) : ℕ := 96 + OrderW.bk C

/-- `OrderW` in the bank at `48`. -/
abbrev obankO (C : MembershipCode O) : Fin (96 + OrderW.bk C) → Fin (48 + K C) := obank le_rfl

/-- The constant `5`. -/
abbrev five {K' : ℕ} : Fin (48 + K') := ⟨19, by omega⟩
/-- Output: `optCode` of the degree found. -/
abbrev tf {K' : ℕ} : Fin (48 + K') := ⟨47, by omega⟩

section Regs

variable {C : MembershipCode O}

/-- Bank register `OrderW.pS`. -/
abbrev oS : Fin (48 + K C) := ⟨48, by unfold K OrderW.bk; omega⟩
/-- Bank register `OrderW.nn`. -/
abbrev oN : Fin (48 + K C) := ⟨49, by unfold K OrderW.bk; omega⟩
/-- Bank register `OrderW.beta`. -/
abbrev oB : Fin (48 + K C) := ⟨50, by unfold K OrderW.bk; omega⟩
/-- Bank register `OrderW.half`. -/
abbrev oH : Fin (48 + K C) := ⟨51, by unfold K OrderW.bk; omega⟩
/-- Bank register `OrderW.frontier`. -/
abbrev oF : Fin (48 + K C) := ⟨52, by unfold K OrderW.bk; omega⟩
/-- Bank register `OrderW.res`. -/
abbrev oRes : Fin (48 + K C) := ⟨53, by unfold K OrderW.bk; omega⟩

end Regs

/-- `OrderW` in its bank. -/
def orderCode (C : MembershipCode O) : Code .standard (48 + K C) :=
  (OrderW.program C).rename (obankO C)

/-- The constants, the bound `p + 3` and `tf = 0`, then `order O T` (block address in `pQ`). -/
def setup (C : MembershipCode O) : Code .standard (48 + K C) := ram[
  one ← #1; zero ← #0; ord ← #0; five ← #5; tmp ← #3; tdeg ← nn + tmp; tf ← #0;
  oS ← pX; oN ← nn; oB ← beta; oH ← half; oF ← frontier; ⟪orderCode C⟫; pQ ← oRes;
  frontier ← oF ]

/-- The test at `t = kk` (unless found, and for `t ≥ 5`): `t!/2` and its comparison with the
order (`tailPart`), the frontier restored, `tf ← t + 1` on equality, `ord` cleared. -/
def testPart {K' : ℕ} : Code .standard (48 + K') := ram[
  if tf = zero then [
    if kk < five then [ tmp ← tmp ] else [
      k1 ← frontier; ⟪tailPart⟫; frontier ← k1;
      if ord = one then [ tf ← kk + one ] else [ tmp ← tmp ]; ord ← zero ] ]
  else [ tmp ← tmp ] ]

/-- One iteration: the test at `kk`, then `(kk + 1)!` (`factBody`). -/
def body {K' : ℕ} : Code .standard (48 + K') := ram[ ⟪testPart⟫; ⟪factBody⟫ ]

/-- All `t < p + 3`. -/
def loop {K' : ℕ} : Code .standard (48 + K') := .loop (.lt kk tdeg) body

/-- **The order test** (`optCode (altDeg? (order O T) (p + 3))` in `tf`). -/
def program (C : MembershipCode O) : Code .standard (48 + K C) := ram[
  ⟪setup C⟫; ⟪factInit⟫; ⟪loop⟫ ]

/-- A renamed routine does not write a register outside the image of the renaming. -/
theorem rename_preserves_of_ne {B : Basis} {r s : ℕ} {f : Fin r → Fin s} {i : Fin s}
    {c : Code B r} (h : ∀ j, f j ≠ i) : (c.rename f).Preserves i := by
  induction c with
  | op o =>
    cases o <;> simp only [Code.rename, Code.Preserves, Op.rename, Op.dest, ne_eq,
      Option.some.injEq, reduceCtorEq, not_false_eq_true] <;> exact h _
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | branch cond pos neg ihp ihn => exact ⟨ihp, ihn⟩
  | loop cond body ih => exact ih
  | rand dst src => exact h dst

/-- A routine in the bank `20, …` of `IsAltTestW` does not write `tf`. -/
theorem xbank_preserves_tf {K' k : ℕ} (hk : k ≤ 27) (c : Code .standard k) :
    (c.rename (xbank (K := K') hk)).Preserves tf :=
  rename_preserves_of_ne fun j hj => by
    have h1 := congrArg Fin.val hj
    have h2 := j.2
    simp only [xbank] at h1
    omega

/-- `tailPart` does not write `tf`. -/
theorem tailPart_preserves_tf {K' : ℕ} : (tailPart (K := K')).Preserves tf := by
  simp only [tailPart, shrCode, cmpCode, Code.Preserves, xbank_preserves_tf]
  simp [Op.dest, Fin.ext_iff, xbank]

/-- `factInit` does not write `tf`. -/
theorem factInit_preserves_tf {K' : ℕ} : (factInit (K := K')).Preserves tf := by
  simp only [factInit, wordCode, Code.Preserves, xbank_preserves_tf]
  simp [Op.dest, Fin.ext_iff, xbank]

/-- `factBody` does not write `tf`. -/
theorem factBody_preserves_tf {K' : ℕ} : (factBody (K := K')).Preserves tf := by
  simp only [factBody, wordCode, mulCode, Code.Preserves, xbank_preserves_tf]
  simp [Op.dest, Op.bin, Fin.ext_iff, xbank]

/-- The instruction bound of the test, for degrees up to `t` and an order of at most `D`
digits. -/
def testTime (t D : ℕ) : ℕ := NatShr1.time (t * t + 1) + NatCmp.time D (t * t + 1) + 30

/-- Writing a scratch register keeps the invariant of the factorial. -/
theorem factInv_set_tmp {K' w : ℕ} {y₀ y : Data (48 + K')} {t F j : ℕ}
    (h : FactInv w y₀ t F j y) (v : ℕ) : FactInv w y₀ t F j (y.set tmp v) := by
  obtain ⟨hk, hkk, hj, hacc, hlo, hend, hhi, hmem⟩ := h
  refine ⟨fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp [hkk], hj, by wram_simp; exact hacc,
    by wram_simp; exact hlo, by wram_simp; exact hend, by wram_simp; exact hhi,
    fun c hc => by wram_simp; exact hmem c hc⟩
  wram_simp
  exact hk i hi h₁ h₂ h₃ h₄ h₅

set_option maxHeartbeats 4000000 in
/-- **The test at `t = j`**: the invariant of the factorial is kept, and `tf` records the search
over `0, …, j`. -/
theorem testPart_exec {K' w : ℕ} (hw : 2 ≤ w) {y₀ : Data (48 + K')} {t F s D : ℕ}
    (h1 : y₀.regs one = 1) (h0 : y₀.regs zero = 0) (hord : y₀.regs ord = 0)
    (h5 : y₀.regs five = 5) (hbeta : y₀.regs beta = radix w)
    (hs : Holds w y₀.mem (y₀.regs pQ) s) (hse : blockEnd w (y₀.regs pQ) s ≤ F)
    (hsd : digitLen w s ≤ D)
    (hft : Fits w (F + NatOfWord.alloc 1 + t * factIterAlloc t + NatShr1.alloc (t * t + 1)))
    {j : ℕ} (y : Data (48 + K')) (hy : FactInv w y₀ t F j y)
    (htf : y.regs tf = optCode ((List.range j).find? (altP s))) (hj : j < t) :
    ∃ z, ExecWithin w testPart y z (testTime t D) ∧ FactInv w y₀ t F j z ∧
      z.regs tf = optCode ((List.range (j + 1)).find? (altP s)) := by
  have hkk := hy.kk_eq
  have yone : y.regs one = 1 := (hy.keep one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp)).trans h1
  have yzero : y.regs zero = 0 := (hy.keep zero (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans h0
  have yfive : y.regs five = 5 := (hy.keep five (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)).trans h5
  have hsucc := rep_find?_range_succ (altP s) j
  rcases hfind : (List.range j).find? (altP s) with _ | t₀
  · rw [hfind, Option.none_or] at hsucc
    have htf0 : y.regs tf = 0 := by rw [htf, hfind]; rfl
    by_cases hj5 : j < 5
    · have hP : altP s j = false := by
        unfold altP
        rw [decide_eq_false (by omega), Bool.false_and]
      rw [hP] at hsucc
      unfold testPart
      wram_exec [htf0, yzero, hkk, yfive, hj5]
      refine ⟨by unfold testTime; omega, factInv_set_tmp hy _, ?_⟩
      wram_simp [htf0]
      rw [hsucc]
      rfl
    · -- the comparison of `j!/2` with the order
      obtain ⟨Fy, hFy⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
      have hend := hy.acc_end
      have hlo := hy.acc_lo
      have hhi := hy.hi
      rw [hFy] at hend hhi
      have hend' : y.regs pF + 1 + digitLen w j.factorial ≤ Fy := hend
      have hFFy : F ≤ Fy := by omega
      have hlj := digitLen_factorial_le hw (show j ≤ t by omega)
      have hIA : j * factIterAlloc t ≤ t * factIterAlloc t := Nat.mul_le_mul_right _ hj.le
      unfold testPart
      wram_exec [htf0, yzero, hkk, yfive, hj5, hFy]
      refine WP.name fun y₁ hy₁ => ?_
      have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
      have y₁F : y₁.regs frontier = Fy := by subst hy₁; wram_simp [hFy]
      have y₁beta : y₁.regs beta = radix w := by
        subst hy₁; wram_simp
        exact (hy.keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
      have y₁pF : y₁.regs pF = y.regs pF := by subst hy₁; wram_simp
      have y₁pQ : y₁.regs pQ = y₀.regs pQ := by
        subst hy₁; wram_simp
        exact hy.keep pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hE : Holds w y₁.mem (y₁.regs pF) j.factorial := by rw [em₁, y₁pF]; exact hy.acc
      have hQ : Holds w y₁.mem (y₁.regs pQ) s := by
        rw [em₁, y₁pQ]
        exact hs.of_eqOn fun c _ hc => hy.mem_eq c (by omega)
      obtain ⟨z, hz, hpost⟩ := tailPart_exec hw y₁ (Q := s) (E := j.factorial) (F := Fy) y₁F
        y₁beta hE (by rw [y₁pF]; exact hend) hQ (by rw [y₁pQ]; omega)
        (hft.of_le (by
          have : NatShr1.alloc (digitLen w j.factorial) ≤ NatShr1.alloc (t * t + 1) := by
            unfold NatShr1.alloc; omega
          omega))
      refine WP.of_execWithin hz ?_
      have zk1 : z.regs k1 = Fy := by
        rw [hpost.keep k1 (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
      have zkeep : ∀ i : Fin (48 + K'), i.val < 20 → i ≠ tmp → i ≠ frontier → i ≠ ord →
          i ≠ k1 → z.regs i = y.regs i := by
        intro i hi a b c d
        rw [hpost.keep i hi a b c]; subst hy₁; wram_simp
      have zone : z.regs one = 1 := by
        rw [zkeep one (by simp) (by simp) (by simp) (by simp) (by simp), yone]
      have zzero : z.regs zero = 0 := by
        rw [zkeep zero (by simp) (by simp) (by simp) (by simp) (by simp), yzero]
      have zkk : z.regs kk = j := by
        rw [zkeep kk (by simp) (by simp) (by simp) (by simp) (by simp), hkk]
      have zmem : ∀ c < Fy, z.mem c = y.mem c := fun c hc => by rw [hpost.mem_eq c hc, em₁]
      have hord₂ := hpost.ord_eq
      have hTT : NatShr1.time (digitLen w j.factorial) +
          NatCmp.time (digitLen w s) (digitLen w (j.factorial / 2)) + 12 + 10 ≤ testTime t D := by
        have := digitLen_mono (w := w) (Nat.div_le_self j.factorial 2)
        unfold testTime NatShr1.time NatCmp.time; omega
      have ztf : z.regs tf = 0 := by
        rw [hz.regs_eq tailPart_preserves_tf]; subst hy₁; wram_simp [htf0]
      -- the invariant of the factorial in the final state
      have hinv : ∀ z' : Data (48 + K'), z'.mem = z.mem → z'.regs frontier = Fy →
          z'.regs ord = 0 → (∀ i : Fin (48 + K'), i.val < 20 → i ≠ tmp → i ≠ frontier →
            i ≠ ord → i ≠ k1 → z'.regs i = z.regs i) → FactInv w y₀ t F j z' := by
        intro z' hm hf ho hk
        have zpF : z'.regs pF = y.regs pF := by
          rw [hk pF (by simp) (by simp) (by simp) (by simp) (by simp),
            zkeep pF (by simp) (by simp) (by simp) (by simp) (by simp)]
        refine ⟨fun i hi a b c d e => ?_, ?_, hy.j_le, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
        · by_cases hio : i = ord
          · rw [hio, ho, hord]
          · rw [hk i hi d e hio c, zkeep i hi d e hio c]
            exact hy.keep i hi a b c d e
        · rw [hk kk (by simp) (by simp) (by simp) (by simp) (by simp), zkk]
        · rw [hm, zpF]
          exact hy.acc.of_eqOn fun c _ hc => zmem c (by unfold blockEnd at hc; omega)
        · rw [zpF]; exact hlo
        · rw [zpF, hf]; exact hend
        · rw [hf]; exact hhi
        · rw [hm, zmem c (by omega)]; exact hy.mem_eq c hc
      rcases lt_trichotomy s (j.factorial / 2) with hlt | heq | hgt
      · rw [ite_eq_left hlt] at hord₂
        have hP : altP s j = false := by
          simp only [altP, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; right; omega
        rw [hP] at hsucc
        wram_exec [zk1, hord₂, zone, zzero]
        exact ⟨hinv _ (by wram_simp) (by wram_simp) (by wram_simp)
          (fun i hi _ _ _ _ => by have : i ≠ tf := Fin.ne_of_val_ne (by show i.val ≠ 47; omega)
                                  wram_simp),
          by wram_simp [ztf]; rw [hsucc]; rfl⟩
      · have ho1 : (if s < j.factorial / 2 then 0 else if s = j.factorial / 2 then 1 else 2) = 1 := by
          rw [ite_eq_right (by omega), ite_eq_left heq]
        rw [ho1] at hord₂
        have hP : altP s j = true := by
          simp only [altP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
        rw [hP] at hsucc
        have fj : Fits w (j + 1) := hft.of_le (by
          have := Nat.le_mul_self t; unfold NatShr1.alloc; omega)
        wram_exec [zk1, hord₂, zone, zzero, zkk]
        exact ⟨hinv _ (by wram_simp) (by wram_simp) (by wram_simp)
          (fun i hi _ _ _ _ => by have : i ≠ tf := Fin.ne_of_val_ne (by show i.val ≠ 47; omega)
                                  wram_simp),
          by wram_simp; rw [hsucc]; rfl⟩
      · have ho1 : (if s < j.factorial / 2 then 0 else if s = j.factorial / 2 then 1 else 2) = 2 := by
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ho1] at hord₂
        have hP : altP s j = false := by
          simp only [altP, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; right; omega
        rw [hP] at hsucc
        wram_exec [zk1, hord₂, zone, zzero]
        exact ⟨hinv _ (by wram_simp) (by wram_simp) (by wram_simp)
          (fun i hi _ _ _ _ => by have : i ≠ tf := Fin.ne_of_val_ne (by show i.val ≠ 47; omega)
                                  wram_simp),
          by wram_simp [ztf]; rw [hsucc]; rfl⟩
  · -- already found: nothing happens
    rw [hfind] at hsucc
    have htf1 : y.regs tf = t₀ + 1 := by rw [htf, hfind]; rfl
    unfold testPart
    wram_exec [htf1, yzero]
    exact ⟨by unfold testTime; omega, factInv_set_tmp hy _, by wram_simp [htf1]; rw [hsucc]; rfl⟩

/-- **One iteration**: the test at `j`, then `(j + 1)!`. -/
theorem body_exec {K' w : ℕ} (hw : 2 ≤ w) {y₀ : Data (48 + K')} {t F s D : ℕ}
    (h1 : y₀.regs one = 1) (h0 : y₀.regs zero = 0) (hord : y₀.regs ord = 0)
    (h5 : y₀.regs five = 5) (hbeta : y₀.regs beta = radix w)
    (hs : Holds w y₀.mem (y₀.regs pQ) s) (hse : blockEnd w (y₀.regs pQ) s ≤ F)
    (hsd : digitLen w s ≤ D) (htw : Fits w t)
    (hft : Fits w (F + NatOfWord.alloc 1 + t * factIterAlloc t + NatShr1.alloc (t * t + 1)))
    {j : ℕ} (y : Data (48 + K')) (hy : FactInv w y₀ t F j y)
    (htf : y.regs tf = optCode ((List.range j).find? (altP s))) (hj : j < t) :
    ∃ z, ExecWithin w body y z (testTime t D + factIterTime t) ∧ FactInv w y₀ t F (j + 1) z ∧
      z.regs tf = optCode ((List.range (j + 1)).find? (altP s)) ∧ z.regs kk = j + 1 := by
  obtain ⟨z₁, hz₁, hI₁, htf₁⟩ := testPart_exec hw h1 h0 hord h5 hbeta hs hse hsd hft y hy htf hj
  obtain ⟨z₂, hz₂, hI₂, hkk₂⟩ := factBody_exec hw hbeta h1 htw (hft.of_le (by omega)) z₁ hI₁ hj
  exact ⟨z₂, ExecWithin.seq hz₁ hz₂, hI₂, by rw [hz₂.regs_eq factBody_preserves_tf, htf₁], hkk₂⟩

/-- **The instruction bound** for degree `N` and `s` generators. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  OrderW.time C N s + NatOfWord.time 1 +
    (N + 3) * (testTime (N + 3) (N * N + 1) + factIterTime (N + 3) + 2) + 60

/-- **The cells used.** -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  OrderW.alloc C N s + NatOfWord.alloc 1 + (N + 3) * factIterAlloc (N + 3) +
    NatShr1.alloc ((N + 3) * (N + 3) + 1)

set_option maxHeartbeats 4000000 in
/-- **The order test on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `T` of degree `N` at `pX` (`PermListAt`) below the frontier `f`, `N` in `nn`, and
`f + alloc C N |T|` fitting a word, the program leaves `optCode (altDeg? (order O T) (N + 3))` in
`tf` and the block of `order O T` at the address in `pQ`, within `time C N |T|` instructions. The
frontier ends in `[f, f + alloc C N |T|]`; memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (48 + K C)) {N f : ℕ}
    {T : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pX) T f) (hfit : Fits w (f + alloc C N T.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N T.length) ∧
      y.regs tf = optCode (altDeg? (PermGroup.order O T) (N + 3)) ∧
      Holds w y.mem (y.regs pQ) (PermGroup.order O T) ∧
      blockEnd w (y.regs pQ) (PermGroup.order O T) ≤ y.regs frontier ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pX = x.regs pX ∧ y.regs nn = N ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set s := PermGroup.order O T with hsdef
  have hal : alloc C N T.length = OrderW.alloc C N T.length + NatOfWord.alloc 1 +
      (N + 3) * factIterAlloc (N + 3) + NatShr1.alloc ((N + 3) * (N + 3) + 1) := rfl
  have hNA : N + 3 ≤ NatShr1.alloc ((N + 3) * (N + 3) + 1) := by
    have := Nat.le_mul_self (N + 3); unfold NatShr1.alloc; omega
  have hOA : 4 ≤ OrderW.alloc C N T.length := by
    unfold OrderW.alloc PruneW.alloc NatOfWord.alloc; omega
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have f3 : Fits w 3 := hfit.of_le (by omega)
  have fN3 : Fits w (N + 3) := hfit.of_le (by omega)
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f0 : Fits w 0 := hfit.of_le (by omega)
  unfold program setup
  wram_exec [hn, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (OrderW.exec C hw (y₁.comap (obankO C)) (N := N) (f := f) (S := T)
      (by show y₁.regs oF = f; subst hy₁; wram_simp)
      (by show y₁.regs oN = N; subst hy₁; wram_simp)
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs oH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs oS) T f; subst hy₁; wram_simp; exact hT)
      (hfit.of_le (by omega)))
    renamed (IsAltTestW.obank_injective le_rfl) with y₂ ⟨⟨hord₂, hlo₂, hend₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  have k₂ : ∀ q : Fin (48 + K C), q.val < 48 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => IsAltTestW.obank_ne le_rfl k q hq
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oF = v := ⟨_, rfl⟩
  have hs₂ : Holds w y₂.mem R s := by rw [← hR]; exact hord₂
  have hse₂ : blockEnd w R s ≤ F₂ := by rw [← hR, ← hF₂]; exact hend₂
  have hRlo : f ≤ R := by rw [← hR]; exact hlo₂
  have hF₂hi : F₂ ≤ f + OrderW.alloc C N T.length := by rw [← hF₂]; exact hhi₂
  have hF₂lo : f ≤ F₂ := by unfold blockEnd at hse₂; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hR, hF₂]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y₂.mem := by subst hy₀; rfl
  have r₀ : ∀ q : Fin (48 + K C), q.val < 48 → q.val ≠ 10 → q.val ≠ 5 →
      y₀.regs q = y₁.regs q := by
    intro q hq h10 h5
    have e1 : q ≠ pQ := Fin.ne_of_val_ne h10
    have e2 : q ≠ IsAltTestW.frontier := Fin.ne_of_val_ne h5
    subst hy₀; wram_simp
    exact k₂ q hq
  have y₀one : y₀.regs one = 1 := by
    rw [r₀ one (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀zero : y₀.regs zero = 0 := by
    rw [r₀ zero (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀ord : y₀.regs ord = 0 := by
    rw [r₀ ord (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀five : y₀.regs five = 5 := by
    rw [r₀ five (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀tdeg : y₀.regs tdeg = N + 3 := by
    rw [r₀ tdeg (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hn]
  have y₀tf : y₀.regs tf = 0 := by
    rw [r₀ tf (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀beta : y₀.regs beta = radix w := by
    rw [r₀ beta (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₀half : y₀.regs half = w / 2 := by
    rw [r₀ half (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hhalf]
  have y₀nn : y₀.regs nn = N := by
    rw [r₀ nn (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hn]
  have y₀pX : y₀.regs pX = x.regs pX := by
    rw [r₀ pX (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have y₀pQ : y₀.regs pQ = R := by subst hy₀; wram_simp
  have y₀F : y₀.regs IsAltTestW.frontier = F₂ := by subst hy₀; wram_simp
  have hs₀ : Holds w y₀.mem (y₀.regs pQ) s := by rw [em₀, y₀pQ]; exact hs₂
  have hse₀ : blockEnd w (y₀.regs pQ) s ≤ F₂ := by rw [y₀pQ]; exact hse₂
  have hsd : digitLen w s ≤ N * N + 1 := digitLen_permOrder_le hw O T
  have hft : Fits w (F₂ + NatOfWord.alloc 1 + (N + 3) * factIterAlloc (N + 3) +
      NatShr1.alloc ((N + 3) * (N + 3) + 1)) := hfit.of_le (by omega)
  obtain ⟨y₃, hz₃, hI₃⟩ := factInit_exec (t := N + 3) hw y₀ y₀F y₀beta y₀one
    (hft.of_le (by omega))
  refine WP.of_execWithin hz₃ ?_
  have htf₃ : y₃.regs tf = optCode ((List.range 0).find? (altP s)) := by
    rw [hz₃.regs_eq factInit_preserves_tf, y₀tf]; rfl
  obtain ⟨y₄, hz₄, ⟨hI₄, htf₄⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := tdeg)
    (body := body) (N := N + 3) (T := testTime (N + 3) (N * N + 1) + factIterTime (N + 3))
    (fun j y => FactInv w y₀ (N + 3) F₂ j y ∧ y.regs tf = optCode ((List.range j).find? (altP s)))
    (fun y hy => (hy.1.keep tdeg (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans y₀tdeg)
    (fun y hy hlt => by
      obtain ⟨z, hz, hI, htf, hkk⟩ := body_exec hw y₀one y₀zero y₀ord y₀five y₀beta hs₀ hse₀ hsd
        fN3 hft y (hy.1) hy.2 hlt
      exact ⟨z, hz, ⟨hI, htf⟩, hkk⟩)
    (by rw [hI₃.kk_eq]; omega) ⟨by rw [hI₃.kk_eq]; exact hI₃, by rw [hI₃.kk_eq]; exact htf₃⟩
  rw [hI₃.kk_eq, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  have hk₄ : ∀ q : Fin (48 + K C), q.val < 20 → q.val ≠ 11 → q.val ≠ 12 → q.val ≠ 18 →
      q.val ≠ 13 → q.val ≠ 5 → y₄.regs q = y₀.regs q := fun q hq a b c d e =>
    hI₄.keep q hq (Fin.ne_of_val_ne a) (Fin.ne_of_val_ne b) (Fin.ne_of_val_ne c)
      (Fin.ne_of_val_ne d) (Fin.ne_of_val_ne e)
  have hfr₄lo : F₂ ≤ y₄.regs IsAltTestW.frontier := by
    have := hI₄.acc_lo; have := hI₄.acc_end; unfold blockEnd at this; omega
  have hfr₄hi := hI₄.hi
  refine ⟨by unfold time; omega, by rw [htf₄, altDeg?_eq_find], ?_, ?_, by omega,
    by rw [hal]; omega, fun a ha => by rw [hI₄.mem_eq a (by omega), em₀, m₂ a ha], ?_, ?_, ?_, ?_⟩
  · rw [hk₄ pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀pQ]
    exact hs₂.of_eqOn fun c _ hc => by rw [hI₄.mem_eq c (by omega), em₀]
  · rw [hk₄ pQ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀pQ]; omega
  · rw [hk₄ pX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀pX]
  · rw [hk₄ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀nn]
  · rw [hk₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀beta]
  · rw [hk₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₀half]

/-- **The order test on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (48 + K C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {T : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = N)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hT : PermListAt w x.mem (x.regs (gr pX)) T f) (hfit : Fits w (f + alloc C N T.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N T.length) ∧
      y.regs (gr tf) = optCode (altDeg? (PermGroup.order O T) (N + 3)) ∧
      Holds w y.mem (y.regs (gr pQ)) (PermGroup.order O T) ∧
      blockEnd w (y.regs (gr pQ)) (PermGroup.order O T) ≤ y.regs (gr frontier) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pX) = x.regs (gr pX) ∧ y.regs (gr nn) = N ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hn hbeta hhalf hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end AltDegW

end ShortestVectorLIP.WordRAM.KL90W
