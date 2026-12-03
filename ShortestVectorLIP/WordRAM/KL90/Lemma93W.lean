import ShortestVectorLIP.WordRAM.KL90.PrimActW
import ShortestVectorLIP.WordRAM.KL90.Lemma92W
import ShortestVectorLIP.WordRAM.KL90.BruteW
import ShortestVectorLIP.WordRAM.KL90.PNSWMoved
import ShortestVectorLIP.WordRAM.KL90.PreimageW
import ShortestVectorLIP.WordRAM.KL90.RadicalGensW
import ShortestVectorLIP.WordRAM.KL90.CentralizerModRadW

/-!
# [KL90] stage W3 on the word RAM: Lemma 9.3′

`lemma93 O S` (`Algorithm/KL90/Lemma93.lean`, Luk93, Lemma 9.3 read for abelian normal subgroups):
on the orbit of the first moved point `x` (kl-w4's `MovedPtW`, `PNSWMoved.lean`), the kernel `K` of
the action on a minimal block system (`PrimActW` with `finActCode`, `finEqCode`, fuel `n`;
`KernelGensW`); `K` if it is proper and nontrivial (`TrivBW`, `SubBW`); otherwise, for
`|G| ≤ n²` (`OrderW` and the block test `[1, d ≤ n²]`), the brute force (`BruteW`), and else
Lemma 9.2 (`Lemma92W`) with the preimage (`PreimageGensW`). `Lemma93W C` computes it exactly;
`lemma93CodeOf C : Lemma93Code O` is the code of SOL-NORM. No result of the paper is proved here.

## Main results

* `holds_le_iff_cells` (Level F): a positive bignum is at most a word `K` iff its block is `[1, d]`
  with `d ≤ K`;
* the parts `ordCode` (order test), `kerCode`, `subCode`, `smallCode`, `bigCode` with their `exec`
  lemmas, and `Lemma93W.exec`;
* `lemma93CodeOf C : Lemma93Code O` (bound the envelope of `time + alloc`),
  `lemma93CodeOf_code` (rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

/-- A positive bignum is at most a word `K` iff its block is `[1, d]` with `d ≤ K`. -/
theorem holds_le_iff_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p N K : ℕ} (h : Holds w m p N)
    (hN : 0 < N) (hK : K < radix w) : N ≤ K ↔ m p = 1 ∧ m (p + 1) ≤ K := by
  constructor
  · intro hle
    have hd : digitsOf w N = [N] := Nat.digits_of_lt (radix w) N hN.ne' (by omega)
    obtain ⟨h1, h2⟩ := h
    have hl : digitLen w N = 1 := by rw [digitLen, hd]; rfl
    refine ⟨h1.trans hl, ?_⟩
    have := h2 0 (by rw [hl]; omega)
    rw [hd] at this
    simp only [List.getD_cons_zero, Nat.add_zero] at this
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨hl, hc⟩ := h
    have hlen : digitLen w N = 1 := hl.symm.trans h1
    have hrad : 1 < radix w := by
      unfold radix
      exact Nat.one_lt_two_pow (by omega)
    have hlt : N < radix w := by
      have := Nat.lt_base_pow_length_digits hrad (m := N)
      unfold digitLen digitsOf at hlen
      rw [hlen, pow_one] at this
      exact this
    have hd : digitsOf w N = [N] := Nat.digits_of_lt (radix w) N hN.ne' hlt
    have := hc 0 (by rw [hlen]; omega)
    rw [hd] at this
    simp only [List.getD_cons_zero, Nat.add_zero] at this
    omega

/-- A word `p` with `4 p² < 2^w` is below the radix. -/
theorem l93_lt_radix_of_fits {w p : ℕ} (h : Fits w (4 * p * p)) : p < radix w := by
  unfold Fits at h
  unfold radix
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ (w / 2) * 2 ^ (w / 2) ≤ p * p := Nat.mul_le_mul hcon hcon
  have h2 : 2 ^ w ≤ 4 * (2 ^ (w / 2) * 2 ^ (w / 2)) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

/-- The order of a permutation group is positive. -/
theorem order_pos (O : MembershipOracle) {n : ℕ} (S : List (Equiv.Perm (Fin n))) :
    0 < PermGroup.order O S := by
  rw [PermGroup.order_eq_card]
  exact Nat.card_pos

/-- The orbit of a point has at most `n` entries. -/
theorem length_actOrbit_eqRel_le {n : ℕ} (S : List (Equiv.Perm (Fin n))) (x : Fin n) :
    (KL90.actOrbit KL90.eqRel S [x] n).length ≤ n := by
  have := KL90.length_orbitPts_eqRel_le S x
  unfold KL90.orbitPts at this
  rwa [List.length_map] at this

/-- `movedVal` is `n` exactly when no point is moved. -/
theorem movedVal_eq_iff {n : ℕ} (S : List (Equiv.Perm (Fin n))) :
    (KL90.movedPt S = none ↔ movedVal S = n) ∧
      ∀ x : Fin n, KL90.movedPt S = some x → movedVal S = x := by
  unfold movedVal
  refine ⟨⟨fun h => by rw [h]; rfl, fun h => ?_⟩, fun x hx => by rw [hx]; rfl⟩
  rcases h' : KL90.movedPt S with _ | x
  · rfl
  · rw [h'] at h; simp at h; have := x.2; omega

namespace Lemma93W

variable {O : MembershipOracle}

/-! ### Registers -/

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ :=
  max (32 + PrimActW.KB finActCode finEqCode) (max (16 + KernelGensW.bk C) (max (C.r + 16)
    (max (96 + OrderW.bk C) (max (32 + BruteW.KB C) (max (32 + Lemma92W.KB C)
      (16 + PreimageGensW.bk C))))))

section Le

variable (C : MembershipCode O)

theorem hA : 32 + PrimActW.KB finActCode finEqCode ≤ KB C := le_max_left _ _
theorem hK : 16 + KernelGensW.bk C ≤ KB C := (le_max_left _ _).trans (le_max_right _ _)
theorem hU : C.r + 16 ≤ KB C :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem hO : 96 + OrderW.bk C ≤ KB C :=
  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem hB : 32 + BruteW.KB C ≤ KB C :=
  ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
theorem hL : 32 + Lemma92W.KB C ≤ KB C :=
  (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem hP : 16 + PreimageGensW.bk C ≤ KB C :=
  (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
theorem hT : 16 ≤ KB C := le_trans (Nat.le_add_right 16 _) (hK C)
theorem h96 : 96 ≤ KB C := le_trans (Nat.le_add_right 96 _) (hO C)

end Le

/-- The shared bank: register `j` of a routine is register `32 + j`. -/
def bnk (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem bnk_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) : (bnk C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bnk] at this; exact Fin.ext (by omega)

theorem bnk_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ KB C) (j : Fin k) (i : Fin (32 + KB C))
    (hi : i.val < 32) : bnk C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bnk] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: `1` iff `lemma93 O S` is `some _`. -/
abbrev flag : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the list `N`. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨8, by omega⟩
/-- The first moved point (or `n`). -/
abbrev xv : Fin (32 + M) := ⟨9, by omega⟩
/-- The cell holding the moved point. -/
abbrev px : Fin (32 + M) := ⟨10, by omega⟩
/-- The images `S.map φ` of the action on the blocks. -/
abbrev pT2 : Fin (32 + M) := ⟨11, by omega⟩
/-- The number of blocks. -/
abbrev mbv : Fin (32 + M) := ⟨12, by omega⟩
/-- The kernel `K`. -/
abbrev pK : Fin (32 + M) := ⟨13, by omega⟩
/-- The triviality flag. -/
abbrev tf : Fin (32 + M) := ⟨14, by omega⟩
/-- The inclusion flag. -/
abbrev sf : Fin (32 + M) := ⟨15, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨16, by omega⟩
/-- The order. -/
abbrev ov : Fin (32 + M) := ⟨17, by omega⟩
/-- `n²`. -/
abbrev nsq : Fin (32 + M) := ⟨18, by omega⟩
/-- The answer of Lemma 9.2. -/
abbrev pY : Fin (32 + M) := ⟨19, by omega⟩
/-- The flag of Lemma 9.2. -/
abbrev yf : Fin (32 + M) := ⟨20, by omega⟩
/-- `1` iff `order O S ≤ n²`. -/
abbrev sm : Fin (32 + M) := ⟨21, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `0`. -/
abbrev b0 : Fin (32 + KB C) := ⟨32, by have := h96 C; omega⟩
/-- Bank register `1`. -/
abbrev b1 : Fin (32 + KB C) := ⟨33, by have := h96 C; omega⟩
/-- Bank register `2`. -/
abbrev b2 : Fin (32 + KB C) := ⟨34, by have := h96 C; omega⟩
/-- Bank register `3`. -/
abbrev b3 : Fin (32 + KB C) := ⟨35, by have := h96 C; omega⟩
/-- Bank register `4`. -/
abbrev b4 : Fin (32 + KB C) := ⟨36, by have := h96 C; omega⟩
/-- Bank register `5`. -/
abbrev b5 : Fin (32 + KB C) := ⟨37, by have := h96 C; omega⟩
/-- Bank register `6`. -/
abbrev b6 : Fin (32 + KB C) := ⟨38, by have := h96 C; omega⟩
/-- Bank register `7`. -/
abbrev b7 : Fin (32 + KB C) := ⟨39, by have := h96 C; omega⟩
/-- Bank register `8`. -/
abbrev b8 : Fin (32 + KB C) := ⟨40, by have := h96 C; omega⟩
/-- Bank register `9`. -/
abbrev b9 : Fin (32 + KB C) := ⟨41, by have := h96 C; omega⟩
/-- Bank register `15`. -/
abbrev b15 : Fin (32 + KB C) := ⟨47, by have := h96 C; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev uS : Fin (32 + KB C) := bnk C (hU C) SubBW.pS
/-- Bank register `SubBW.pT`. -/
abbrev uT : Fin (32 + KB C) := bnk C (hU C) SubBW.pT
/-- Bank register `SubBW.beta`. -/
abbrev uBeta : Fin (32 + KB C) := bnk C (hU C) SubBW.beta
/-- Bank register `SubBW.half`. -/
abbrev uHalf : Fin (32 + KB C) := bnk C (hU C) SubBW.half
/-- Bank register `SubBW.frontier`. -/
abbrev uFr : Fin (32 + KB C) := bnk C (hU C) SubBW.frontier
/-- Bank register `SubBW.flag`. -/
abbrev uFlag : Fin (32 + KB C) := bnk C (hU C) SubBW.flag

end BRegs

/-! ### The program -/

variable (C : MembershipCode O)

/-- The orbit of the moved point and the action on a minimal block system of it. -/
def orbCode : Code .standard (32 + KB C) := ram[
  px ← frontier; *px ← xv; frontier ← px + one;
  b0 ← pS; b1 ← px; b2 ← pS; b3 ← nn; b4 ← beta; b5 ← half; b6 ← frontier; b8 ← nn;
  ⟪(PrimActW.program finActCode finEqCode).rename (bnk C (hA C))⟫;
  t ← b9; pT2 ← b7; mbv ← b15; frontier ← b6 ]

/-- The kernel `K` and its triviality flag. -/
def kerCode : Code .standard (32 + KB C) := ram[
  b0 ← pS; b1 ← pT2; b2 ← nn; b3 ← mbv; b4 ← beta; b5 ← half; b6 ← frontier;
  ⟪(KernelGensW.program C).rename (bnk C (hK C))⟫; pK ← b7; frontier ← b6;
  b0 ← pK; b1 ← nn; ⟪TrivBW.program.rename (bnk C (hT C))⟫; tf ← b2 ]

/-- The inclusion test `subB O S K`; the answer `K` if it fails. -/
def subCode : Code .standard (32 + KB C) := ram[
  uS ← pS; uT ← pK; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪(SubBW.program C).rename (bnk C (hU C))⟫; sf ← uFlag;
  if sf = zero then [ flag ← one; res ← pK ] else [ t ← t ] ]

/-- The order and the test `order O S ≤ n²` (flag `sm`). -/
def ordCode : Code .standard (32 + KB C) := ram[
  b0 ← pS; b1 ← nn; b2 ← beta; b3 ← half; b4 ← frontier;
  ⟪(OrderW.program C).rename (bnk C (hO C))⟫; ov ← b5; frontier ← b4;
  nsq ← nn * nn; t ← *ov; sm ← zero;
  if t = one then [ t ← ov + one; t ← *t; if nsq < t then [ sm ← zero ] else [ sm ← one ] ]
  else [ sm ← zero ] ]

/-- The brute force (`order O S ≤ n²`). -/
def smallCode : Code .standard (32 + KB C) := ram[
  b0 ← pS; b1 ← nn; b2 ← beta; b3 ← half; b4 ← frontier;
  ⟪(BruteW.program C).rename (bnk C (hB C))⟫; flag ← b5; res ← b6; frontier ← b4 ]

/-- Lemma 9.2 on the blocks and the preimage (`order O S > n²`). -/
def bigCode : Code .standard (32 + KB C) := ram[
  b0 ← pT2; b1 ← mbv; b2 ← beta; b3 ← half; b4 ← frontier;
  ⟪(Lemma92W.program C).rename (bnk C (hL C))⟫; yf ← b5; pY ← b6; frontier ← b4;
  if yf = zero then [ t ← t ] else [
    b0 ← pS; b1 ← pT2; b2 ← pY; b3 ← nn; b4 ← mbv; b5 ← beta; b6 ← half; b7 ← frontier;
    ⟪(PreimageGensW.program C).rename (bnk C (hP C))⟫; flag ← one; res ← b8; frontier ← b7 ] ]

/-- **Lemma 9.3′ on the word RAM.** -/
def program : Code .standard (32 + KB C) := ram[
  zero ← #0; one ← #1; flag ← #0; res ← #0; b0 ← pS; b1 ← nn;
  ⟪MovedPtW.program.rename (bnk C (hT C))⟫; xv ← b2;
  if xv = nn then [ t ← t ] else [
    ⟪orbCode C⟫;
    if t = zero then [ t ← t ] else [
      ⟪kerCode C⟫;
      if tf = zero then [ ⟪subCode C⟫ ] else [
        ⟪ordCode C⟫;
        if sm = zero then [ ⟪bigCode C⟫ ] else [ ⟪smallCode C⟫ ] ] ] ] ]

/-- The bound of the branch of Lemma 9.2, over at most `n` blocks. -/
def bigTime (n s : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun b => Lemma92W.time C b s (b * b) ((b + b * b) * (b + b * b)) +
    PreimageGensW.time C n b s s ((b + b * b) * (b + b * b))

/-- The cells of the branch of Lemma 9.2, over at most `n` blocks. -/
def bigAlloc (n s : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun b => Lemma92W.alloc C b s (b * b) ((b + b * b) * (b + b * b)) +
    PreimageGensW.alloc C n b s s ((b + b * b) * (b + b * b))

/-- **The instruction bound** for degree `n` and `s` generators. -/
def time (n s : ℕ) : ℕ :=
  MovedPtW.time n s + PrimActW.time finActCode finEqCode n s 0 n n n +
    KernelGensW.time C n n s + TrivBW.time n ((n + n) * (n + n)) +
    SubBW.time C n s ((n + n) * (n + n)) + OrderW.time C n s + BruteW.time C n s +
    bigTime C n s + 200

/-- The cells allocated (and the scratch of the tests). -/
def alloc (n s : ℕ) : ℕ :=
  1 + n * s + PrimActW.alloc finActCode finEqCode n s 0 n n n + KernelGensW.alloc C n n s +
    (n + n) * (n + n) * n + citedPolyBound C.c (n + (n + n) * (n + n)) + OrderW.alloc C n s +
    BruteW.alloc C n s + bigAlloc C n s + 4 * (n * n) * (n * n)

/-! ### The parts -/

set_option maxHeartbeats 8000000 in
/-- **The orbit part**: the cell of `x`, and `PrimActW` on the orbit of `x` (fuel and cap `n`). -/
theorem orbCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {X : Fin n} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hxv : x.regs xv = X)
    (hone : x.regs one = 1) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + 1 + PrimActW.alloc finActCode finEqCode n S.length 0 n n n)) :
    ∃ y, ExecWithin w (orbCode C) x y (PrimActW.time finActCode finEqCode n S.length 0 n n n + 20) ∧
      (∀ h : 2 ≤ (KL90.orbitPts KL90.eqRel S [X] n).length,
        y.regs t = 1 ∧ y.regs mbv = (KL90.primPts KL90.eqRel S X n (by omega)).length ∧
        PermListAt w y.mem (y.regs pT2) (S.map (KL90.primAct KL90.eqRel S X n (by omega)))
          (y.regs frontier)) ∧
      ((KL90.orbitPts KL90.eqRel S [X] n).length < 2 → y.regs t = 0) ∧
      f + 1 ≤ y.regs frontier ∧
      y.regs frontier ≤ f + 1 + PrimActW.alloc finActCode finEqCode n S.length 0 n n n ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ px → q ≠ t → q ≠ pT2 → q ≠ mbv → q ≠ frontier →
        y.regs q = x.regs q := by
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hX := X.2
  have eP : PrimActW.time finActCode finEqCode n S.length (unitCtxRep.size (N := n) ()) n n n =
      PrimActW.time finActCode finEqCode n S.length 0 n n n := rfl
  have eA : PrimActW.alloc finActCode finEqCode n S.length (unitCtxRep.size (N := n) ()) n n n =
      PrimActW.alloc finActCode finEqCode n S.length 0 n n n := rfl
  unfold orbCode
  wram_exec [hf, hxv, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  wram_call (PrimActW.exec finActCode finEqCode (X := fun N => Fin N) (fun g q => rfl)
      (fun q => rfl) hw (y₁.comap (bnk C (hA C))) (N := n) (f := f + 1) (F := n) (S := S)
      (c := ()) (x₀ := X)
      (by show y₁.regs b6 = f + 1; subst hy₁; wram_simp)
      (by show y₁.regs b3 = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs b4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs b8 = n; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs b0) S (f + 1)
          have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp
          rw [e]; exact (hS.mono_mem m₁).mono (by omega))
      (by show finRep.At w y₁.mem (y₁.regs b1) X (f + 1)
          refine ⟨by subst hy₁; wram_simp; omega, by subst hy₁; wram_simp⟩)
      trivial (length_actOrbit_eqRel_le S X)
      (by show Fits w (f + 1 + PrimActW.alloc finActCode finEqCode n S.length 0 n n n)
          exact hfit.of_le (by omega)))
    renamed (bnk_injective C (hA C)) with y₂ ⟨⟨hpos₂, hneg₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => bnk_ne C (hA C) j q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
  have hF₂lo : f + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hF₂hi : F₂ ≤ f + 1 + PrimActW.alloc finActCode finEqCode n S.length 0 n n n := by
    rw [← hF₂]; exact hhi₂
  obtain ⟨V9, hV9⟩ : ∃ v, y₂.regs b9 = v := ⟨_, rfl⟩
  obtain ⟨V7, hV7⟩ : ∃ v, y₂.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨V15, hV15⟩ : ∃ v, y₂.regs b15 = v := ⟨_, rfl⟩
  wram_exec [hV9, hV7, hV15, hF₂]
  refine ⟨fun h => ?_, fun h => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a (by omega), m₁ a ha], fun q hq e1 e2 e3 e4 e5 => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hpos₂ h
    refine ⟨by wram_simp; rw [← hV9]; exact a1, by wram_simp; rw [← hV15]; exact a2, ?_⟩
    wram_simp; rw [← hV7, ← hF₂]; exact a3
  · wram_simp; rw [← hV9]; exact hneg₂ h
  · have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have a8 : q ≠ b8 := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The kernel part**: `kernelGens O S T` and its triviality flag. -/
theorem kerCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n b F : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin b))} (hf : x.regs frontier = F)
    (hnn : x.regs nn = n) (hmb : x.regs mbv = b) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S F)
    (hT : PermListAt w x.mem (x.regs pT2) T F)
    (hfit : Fits w (F + KernelGensW.alloc C n b (min S.length T.length) +
      (KL90.kernelGens O S T).length * n)) :
    ∃ y, ExecWithin w (kerCode C) x y (KernelGensW.time C n b (min S.length T.length) +
        TrivBW.time n (KL90.kernelGens O S T).length + 20) ∧
      PermListAt w y.mem (y.regs pK) (KL90.kernelGens O S T) (y.regs frontier) ∧
      y.regs tf = (if KL90.trivB (KL90.kernelGens O S T) = true then 1 else 0) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + KernelGensW.alloc C n b (min S.length T.length) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ pK → q ≠ frontier → q ≠ tf → y.regs q = x.regs q := by
  unfold kerCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (KernelGensW.exec C hw (y₁.comap (bnk C (hK C))) (n := n) (m := b) (f := F)
      (S := S) (T := T)
      (by show y₁.regs b6 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs b2 = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs b3 = b; subst hy₁; wram_simp [hmb])
      (by show y₁.regs b4 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b5 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs b0) S F
          have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp
          rw [e, em₁]; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs b1) T F
          have e : y₁.regs b1 = x.regs pT2 := by subst hy₁; wram_simp
          rw [e, em₁]; exact hT)
      (hfit.of_le (by omega)))
    renamed (bnk_injective C (hK C)) with y₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => bnk_ne C (hK C) j q hq
  obtain ⟨PK, hPK⟩ : ∃ v, y₂.regs b7 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
  have hK₂' : PermListAt w y₂.mem PK (KL90.kernelGens O S T) F₁ := by
    rw [← hPK, ← hF₁]; exact hK₂
  have hPKlo : F ≤ PK := by rw [← hPK]; exact hlo₂
  have hF₁hi : F₁ ≤ F + KernelGensW.alloc C n b (min S.length T.length) := by
    rw [← hF₁]; exact hhi₂
  have y₂nn : y₂.regs nn = n := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  wram_exec [hPK, hF₁, y₂nn]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, htf₄, hmem₄, -, -, hframe₄⟩ :=
    TrivBW.exec_rename (bnk C (Lemma93W.hT C)) (bnk_injective C (Lemma93W.hT C)) y₃ (N := n)
      (f := F₁)
      (L := KL90.kernelGens O S T)
      (by show PermListAt w y₃.mem (y₃.regs b0) _ F₁
          have e : y₃.regs b0 = PK := by subst hy₃; wram_simp
          rw [e, em₃]; exact hK₂')
      (by show y₃.regs b1 = n; subst hy₃; wram_simp)
      (hfit.of_le (by have := hK₂'.1; omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hframe₄ q fun j => bnk_ne C (Lemma93W.hT C) j q hq
  have htf₄' : y₄.regs b2 = (if KL90.trivB (KL90.kernelGens O S T) = true then 1 else 0) := htf₄
  have hF₁lo : F ≤ F₁ := by have := hK₂'.1; omega
  wram_exec [htf₄']
  refine ⟨?_, by wram_simp, by wram_simp; rw [k₄ frontier (by simp)]; subst hy₃; wram_simp; omega,
    by wram_simp; rw [k₄ frontier (by simp)]; subst hy₃; wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₄, em₃, hmem₂ a ha, em₁], fun q hq e1 e2 e3 => ?_⟩
  · wram_simp
    rw [k₄ pK (by simp), k₄ frontier (by simp), hmem₄, em₃]
    subst hy₃; wram_simp; exact hK₂'
  · have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The inclusion part**: `subB O S K`; the answer `K` if it fails. -/
theorem subCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n F : ℕ}
    {S K : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = F) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hS : PermListAt w x.mem (x.regs pS) S F) (hK : PermListAt w x.mem (x.regs pK) K F)
    (hfit : Fits w (F + citedPolyBound C.c (n + K.length))) :
    ∃ y, ExecWithin w (subCode C) x y (SubBW.time C n S.length K.length + 20) ∧
      (KL90.subB O S K = true → y.regs flag = x.regs flag) ∧
      (KL90.subB O S K = false → y.regs flag = 1 ∧ y.regs res = x.regs pK) ∧
      y.regs frontier = F ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag → q ≠ res → q ≠ sf → q ≠ t →
        y.regs q = x.regs q := by
  have b1 : uS (C := C) ≠ uT := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b2 : uS (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b3 : uS (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b4 : uS (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b5 : uT (C := C) ≠ uBeta := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b6 : uT (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b7 : uT (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b8 : uBeta (C := C) ≠ uHalf := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b9 : uBeta (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  have b10 : uHalf (C := C) ≠ uFr := fun e => by have := congrArg Fin.val e; simp [bnk] at this
  unfold subCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have e1 : ∀ j, bnk C (hU C) j ≠ q := fun j => bnk_ne C (hU C) j q hq
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hsf₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
    SubBW.exec_rename C (bnk C (hU C)) (bnk_injective C (hU C)) hw y₁ (S := S) (T := K) (f := F)
      (by show y₁.regs uFr = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs uBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs uHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs uS) S F
          rw [em₁]; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs uT) K F
          rw [em₁]; subst hy₁; wram_simp; exact hK)
      hfit
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = x.regs q :=
    fun q hq => by rw [hframe₂ q fun j => bnk_ne C (hU C) j q hq, s₁ q hq]
  have hsf₂' : y₂.regs uFlag = (if KL90.subB O S K = true then 1 else 0) := hsf₂
  by_cases hsub : KL90.subB O S K = true
  · have hs : y₂.regs uFlag = 1 := by rw [hsf₂', ite_eq_left_iff.2 (fun h => absurd hsub h)]
    wram_exec [hs, k₂ zero (by simp), hzero]
    refine ⟨fun _ => by wram_simp [k₂ flag (by simp)], fun h => absurd h (by simp [hsub]),
      by wram_simp [k₂ frontier (by simp), hf], fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq e1 e2 e3 e4 => by wram_simp; exact k₂ q hq⟩
  · have hs : y₂.regs uFlag = 0 := by rw [hsf₂', ite_eq_right_iff.2 (fun h => absurd h hsub)]
    wram_exec [hs, k₂ zero (by simp), hzero, k₂ one (by simp), hone, k₂ pK (by simp)]
    refine ⟨fun h => absurd h hsub, fun _ => ⟨by wram_simp, by wram_simp⟩,
      by wram_simp [k₂ frontier (by simp), hf], fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      fun q hq e1 e2 e3 e4 => by wram_simp; exact k₂ q hq⟩

set_option maxHeartbeats 8000000 in
/-- **The order part**: `sm = 1` iff `order O S ≤ n²`. -/
theorem ordCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n F : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = F) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hzero : x.regs zero = 0)
    (hone : x.regs one = 1) (hS : PermListAt w x.mem (x.regs pS) S F)
    (hfit : Fits w (F + OrderW.alloc C n S.length)) (hnsq4 : Fits w (4 * (n * n) * (n * n))) :
    ∃ y, ExecWithin w (ordCode C) x y (OrderW.time C n S.length + 30) ∧
      y.regs sm = (if PermGroup.order O S ≤ n * n then 1 else 0) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + OrderW.alloc C n S.length ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ ov → q ≠ frontier → q ≠ nsq → q ≠ t → q ≠ sm →
        y.regs q = x.regs q := by
  have hrad : n * n < radix w := l93_lt_radix_of_fits hnsq4
  have hnsq : Fits w (n * n) := hnsq4.of_le (by
    have h1 := Nat.le_mul_self (n * n)
    have h2 : 4 * (n * n) * (n * n) = 4 * ((n * n) * (n * n)) := Nat.mul_assoc _ _ _
    omega)
  unfold ordCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hH₂, hlo₂, hbe₂, hhi₂, hmem₂, -, -, -, -, hframe₂⟩ :=
    OrderW.exec_rename C (bnk C (hO C)) (bnk_injective C (hO C)) hw y₁ (N := n) (f := F) (S := S)
      (by show y₁.regs b4 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs b1 = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs b2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs b0) S F
          have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp
          rw [e, em₁]; exact hS)
      hfit
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = x.regs q :=
    fun q hq => by rw [hframe₂ q fun j => bnk_ne C (hO C) j q hq, s₁ q hq]
  obtain ⟨OV, hOV⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b4 = v := ⟨_, rfl⟩
  have hH₂' : Holds w y₂.mem OV (PermGroup.order O S) := by rw [← hOV]; exact hH₂
  have hbe₂' : blockEnd w OV (PermGroup.order O S) ≤ F₂ := by rw [← hOV, ← hF₂]; exact hbe₂
  have hOVlo : F ≤ OV := by rw [← hOV]; exact hlo₂
  have hF₂hi : F₂ ≤ F + OrderW.alloc C n S.length := by rw [← hF₂]; exact hhi₂
  have hpos := order_pos O S
  have hdl : 1 ≤ digitLen w (PermGroup.order O S) := by
    unfold digitLen digitsOf
    rw [Nat.digits_def' (by unfold radix; exact Nat.one_lt_two_pow (by omega)) hpos]
    simp
  have hbe : OV + 1 < F₂ := by unfold blockEnd at hbe₂'; omega
  have fOV : Fits w (OV + 1) := hfit.of_le (by omega)
  have hiff := holds_le_iff_cells hw hH₂' hpos hrad
  have y₂n : y₂.regs nn = n := by rw [k₂ nn (by simp), hnn]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), hone]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp), hzero]
  have hkeep : ∀ (z : Data (32 + KB C)), (∀ q : Fin (32 + KB C), q.val < 32 → q ≠ ov →
      q ≠ frontier → q ≠ nsq → q ≠ t → q ≠ sm → z.regs q = y₂.regs q) →
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ ov → q ≠ frontier → q ≠ nsq → q ≠ t → q ≠ sm →
        z.regs q = x.regs q :=
    fun z hz q hq e1 e2 e3 e4 e5 => by rw [hz q hq e1 e2 e3 e4 e5, k₂ q hq]
  by_cases hle : PermGroup.order O S ≤ n * n
  · obtain ⟨hc1, hc2⟩ := hiff.1 hle
    wram_exec [hOV, hF₂, y₂n, hc1, y₂one, y₂zero, hc2]
    refine ⟨by wram_simp; rw [ite_eq_left_iff.2 (fun h => absurd hle h)], by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
      hkeep _ fun q hq e1 e2 e3 e4 e5 => by wram_simp⟩
  · by_cases hc1 : y₂.mem OV = 1
    · have hc2 : ¬ y₂.mem (OV + 1) ≤ n * n := fun h => hle (hiff.2 ⟨hc1, h⟩)
      wram_exec [hOV, hF₂, y₂n, hc1, y₂one, y₂zero, hc2]
      refine ⟨by wram_simp; rw [ite_eq_right_iff.2 (fun h => absurd h hle)], by wram_simp; omega,
        by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
        hkeep _ fun q hq e1 e2 e3 e4 e5 => by wram_simp⟩
    · wram_exec [hOV, hF₂, y₂n, hc1, y₂one, y₂zero]
      refine ⟨by wram_simp; rw [ite_eq_right_iff.2 (fun h => absurd h hle)], by wram_simp; omega,
        by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
        hkeep _ fun q hq e1 e2 e3 e4 e5 => by wram_simp⟩

set_option maxHeartbeats 8000000 in
/-- **The brute-force part** (`order O S ≤ n²`). -/
theorem smallCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n F : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = F) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S F) (hord : PermGroup.order O S ≤ n * n)
    (hfit : Fits w (F + BruteW.alloc C n S.length)) :
    ∃ y, ExecWithin w (smallCode C) x y (BruteW.time C n S.length + 10) ∧
      (match KL90.bruteNormal O S with
        | none => y.regs flag = 0
        | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + BruteW.alloc C n S.length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag → q ≠ res → q ≠ frontier →
        y.regs q = x.regs q := by
  unfold smallCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (BruteW.exec C hw (y₁.comap (bnk C (hB C))) (n := n) (f := F) (S := S)
      (by show y₁.regs b4 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs b1 = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs b2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs b0) S F
          have e : y₁.regs b0 = x.regs pS := by subst hy₁; wram_simp
          rw [e, em₁]; exact hS)
      hord hfit)
    renamed (bnk_injective C (hB C)) with y₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne C (hB C) j q hq
  obtain ⟨V5, hV5⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨V6, hV6⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b4 = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + BruteW.alloc C n S.length := by rw [← hF₂]; exact hhi₂
  wram_exec [hV5, hV6, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun q hq e1 e2 e3 => ?_⟩
  · rcases hbn : KL90.bruteNormal O S with _ | N
    · have h := hout₂; rw [hbn] at h
      show _ = 0
      wram_simp; rw [← hV5]; exact h
    · have h := hout₂; rw [hbn] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨by wram_simp; rw [← hV5]; exact h1, ?_⟩
      wram_simp; rw [← hV6, ← hF₂]; exact h2
  · have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    wram_simp
    rw [k₂ q hq]; subst hy₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The Lemma 9.2 part** (`order O S > n²`): `(lemma92 O T).map (preimageGens O S T)`. -/
theorem bigCode_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n b F : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin b))} (hf : x.regs frontier = F)
    (hnn : x.regs nn = n) (hmb : x.regs mbv = b) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hS : PermListAt w x.mem (x.regs pS) S F) (hT : PermListAt w x.mem (x.regs pT2) T F)
    (hfit : Fits w (F + Lemma92W.alloc C b T.length (b * b) ((b + b * b) * (b + b * b)) +
      PreimageGensW.alloc C n b S.length T.length ((b + b * b) * (b + b * b)))) :
    ∃ y, ExecWithin w (bigCode C) x y (Lemma92W.time C b T.length (b * b)
        ((b + b * b) * (b + b * b)) +
        PreimageGensW.time C n b S.length T.length ((b + b * b) * (b + b * b)) + 30) ∧
      (match (KL90.lemma92 O T).map (KL90.preimageGens O S T) with
        | none => y.regs flag = x.regs flag
        | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + Lemma92W.alloc C b T.length (b * b)
        ((b + b * b) * (b + b * b)) +
        PreimageGensW.alloc C n b S.length T.length ((b + b * b) * (b + b * b)) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag → q ≠ res → q ≠ frontier → q ≠ yf →
        q ≠ pY → q ≠ t → y.regs q = x.regs q := by
  unfold bigCode
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (Lemma92W.exec C hw (y₁.comap (bnk C (hL C))) (m := b) (f := F) (T := T)
      (by show y₁.regs b4 = F; subst hy₁; wram_simp [hf])
      (by show y₁.regs b1 = b; subst hy₁; wram_simp [hmb])
      (by show y₁.regs b2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs b0) T F
          have e : y₁.regs b0 = x.regs pT2 := by subst hy₁; wram_simp
          rw [e, em₁]; exact hT)
      (hfit.of_le (by omega)))
    renamed (bnk_injective C (hL C)) with y₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hframe₂ q fun j => bnk_ne C (hL C) j q hq
  have s₁ : ∀ q : Fin (32 + KB C), q.val < 32 → y₁.regs q = x.regs q := by
    intro q hq
    have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    subst hy₁; wram_simp
  have g₂ : ∀ q : Fin (32 + KB C), q.val < 32 → y₂.regs q = x.regs q := fun q hq => by
    rw [k₂ q hq, s₁ q hq]
  obtain ⟨V5, hV5⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨V6, hV6⟩ : ∃ v, y₂.regs b6 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b4 = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + Lemma92W.alloc C b T.length (b * b) ((b + b * b) * (b + b * b)) := by
    rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hkeep : ∀ (z : Data (32 + KB C)), (∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag →
      q ≠ res → q ≠ frontier → q ≠ yf → q ≠ pY → q ≠ t → z.regs q = y₂.regs q) →
      ∀ q : Fin (32 + KB C), q.val < 32 → q ≠ flag → q ≠ res → q ≠ frontier → q ≠ yf →
        q ≠ pY → q ≠ t → z.regs q = x.regs q :=
    fun z hz q hq e1 e2 e3 e4 e5 e6 => by rw [hz q hq e1 e2 e3 e4 e5 e6, g₂ q hq]
  have hPm := @CentralizerModRadW.preimage_alloc_mono O C n b S.length T.length
  have hPt := @CentralizerModRadW.preimage_time_mono O C n b S.length T.length
  rcases hl : KL90.lemma92 O T with _ | Y
  · have h := hout₂; rw [hl] at h
    have hfl : y₂.regs b5 = 0 := h
    have hPA0 := hPm (Nat.zero_le ((b + b * b) * (b + b * b)))
    wram_exec [hfl, g₂ zero (by simp), hzero, hF₂]
    refine ⟨by simp only [Option.map_none]; wram_simp [g₂ flag (by simp)], by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact m₂ a ha,
      hkeep _ fun q hq e1 e2 e3 e4 e5 e6 => by wram_simp⟩
  · have h := hout₂; rw [hl] at h
    obtain ⟨hfl, hY⟩ := h
    have hfl' : y₂.regs b5 = 1 := hfl
    have hY' : PermListAt w y₂.mem V6 Y F₂ := by rw [← hV6, ← hF₂]; exact hY
    have hYl : Y.length ≤ (b + b * b) * (b + b * b) := KL90.length_lemma92_le hl
    have hPA := hPm hYl
    have hPT := hPt hYl
    wram_exec [hfl', g₂ zero (by simp), hzero, hV6, hF₂, g₂ pS (by simp), g₂ pT2 (by simp),
      g₂ nn (by simp), hnn, g₂ mbv (by simp), hmb, g₂ beta (by simp), hbeta, g₂ half (by simp),
      hhalf]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (PreimageGensW.exec C hw (y₃.comap (bnk C (hP C))) (n := n) (m := b) (f := F₂)
        (S := S) (T := T) (U := Y)
        (by show y₃.regs b7 = F₂; subst hy₃; wram_simp)
        (by show y₃.regs b3 = n; subst hy₃; wram_simp)
        (by show y₃.regs b4 = b; subst hy₃; wram_simp)
        (by show y₃.regs b5 = radix w; subst hy₃; wram_simp)
        (by show y₃.regs b6 = w / 2; subst hy₃; wram_simp)
        (by show PermListAt w y₃.mem (y₃.regs b0) S F₂
            have e : y₃.regs b0 = x.regs pS := by subst hy₃; wram_simp
            rw [e, em₃]; exact (hS.mono_mem m₂).mono hlo₂')
        (by show PermListAt w y₃.mem (y₃.regs b1) T F₂
            have e : y₃.regs b1 = x.regs pT2 := by subst hy₃; wram_simp
            rw [e, em₃]; exact (hT.mono_mem m₂).mono hlo₂')
        (by show PermListAt w y₃.mem (y₃.regs b2) Y F₂
            have e : y₃.regs b2 = V6 := by subst hy₃; wram_simp
            rw [e, em₃]; exact hY')
        (hfit.of_le (by omega)))
      renamed (bnk_injective C (hP C)) with y₄ ⟨⟨hU₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, -⟩,
        hframe₄⟩
    have k₄ : ∀ q : Fin (32 + KB C), q.val < 32 → y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun j => bnk_ne C (hP C) j q hq
    obtain ⟨PU, hPU⟩ : ∃ v, y₄.regs b8 = v := ⟨_, rfl⟩
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs b7 = v := ⟨_, rfl⟩
    have hU₄' : PermListAt w y₄.mem PU (KL90.preimageGens O S T Y) F₄ := by
      rw [← hPU, ← hF₄]; exact hU₄
    have hPUlo : F₂ ≤ PU := by rw [← hPU]; exact hlo₄
    have hF₄hi : F₄ ≤ F₂ + PreimageGensW.alloc C n b S.length T.length Y.length := by
      rw [← hF₄]; exact hhi₄
    have hF₄lo : F₂ ≤ F₄ := by have := hU₄'.1; omega
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by simp)]; subst hy₃; wram_simp; rw [g₂ one (by simp), hone]
    wram_exec [y₄one, hPU, hF₄]
    refine ⟨⟨by wram_simp, by wram_simp; exact hU₄'⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hmem₄ a (by omega), em₃, m₂ a ha],
      hkeep _ fun q hq e1 e2 e3 e4 e5 e6 => ?_⟩
    have a0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have a1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have a2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have a3 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have a4 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have a5 : q ≠ b5 := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have a6 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    have a7 : q ≠ b7 := Fin.ne_of_val_ne (by show q.val ≠ 39; omega)
    wram_simp
    rw [k₄ q hq]; subst hy₃; wram_simp

end Lemma93W

end ShortestVectorLIP.WordRAM.KL90W
