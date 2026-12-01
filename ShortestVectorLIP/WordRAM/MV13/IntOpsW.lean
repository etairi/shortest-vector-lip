import ShortestVectorLIP.WordRAM.MV13.Basic

/-!
# [MV13] on the word RAM, VII: integer operations in a bank

Wrappers of the integer routines of `WordRAM/Bignum/Int.lean` (`IntAdd`, `IntMul`, `IntCmp`,
`IntNeg`) run in the bank `0, …, k − 1` of a larger register file (`natBank`), with the frame of the
registers above the bank, in the form used by the programs of the word-RAM implementation of the
Voronoi cell algorithm of Micciancio–Voulgaris. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

section Calls

variable {r w : ℕ}

/-- **`IntAdd` in a bank.** -/
theorem intAdd_call (hr : 30 ≤ r) (hw : 2 ≤ w) (x : Data r) {z₁ z₂ : ℤ} {F P₁ P₂ : ℕ}
    (hbeta : x.regs (natBank hr IntAdd.beta) = radix w)
    (hf : x.regs (natBank hr IntAdd.frontier) = F)
    (hpa : x.regs (natBank hr IntAdd.pa) = P₁) (hpb : x.regs (natBank hr IntAdd.pb) = P₂)
    (h₁ : IntAt w x.mem P₁ z₁ F) (h₂ : IntAt w x.mem P₂ z₂ F)
    (hfit : Fits w (F + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (IntAdd.program.rename (natBank hr)) x y
        (IntAdd.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (natBank hr IntAdd.res) = F ∧
      IntAt w y.mem F (z₁ + z₂) (y.regs (natBank hr IntAdd.frontier)) ∧
      y.regs (natBank hr IntAdd.frontier) ≤
        F + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin r, 30 ≤ q.val → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃', h₄', -, -, -⟩, hout⟩ :=
    ExecWithin.rename_post (natBank_injective hr)
      (IntAdd.exec hw (x.comap (natBank hr)) hbeta hf (by rw [Data.comap_regs, hpa]; exact h₁)
        (by rw [Data.comap_regs, hpb]; exact h₂) hfit)
  exact ⟨y, hy, h₁', h₂', h₃', h₄', fun q hq => hout q (natBank_ne hr hq)⟩

/-- **`IntMul` in a bank.** -/
theorem intMul_call (hr : 36 ≤ r) (hw : 2 ≤ w) (x : Data r) {z₁ z₂ : ℤ} {F P₁ P₂ : ℕ}
    (hbeta : x.regs (natBank hr IntMul.beta) = radix w)
    (hf : x.regs (natBank hr IntMul.frontier) = F)
    (hpa : x.regs (natBank hr IntMul.pa) = P₁) (hpb : x.regs (natBank hr IntMul.pb) = P₂)
    (h₁ : IntAt w x.mem P₁ z₁ F) (h₂ : IntAt w x.mem P₂ z₂ F)
    (hfit : Fits w (F + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (IntMul.program.rename (natBank hr)) x y
        (IntMul.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (natBank hr IntMul.res) = F ∧
      IntAt w y.mem F (z₁ * z₂) (y.regs (natBank hr IntMul.frontier)) ∧
      y.regs (natBank hr IntMul.frontier) ≤
        F + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin r, 36 ≤ q.val → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃', h₄', -, -, -⟩, hout⟩ :=
    ExecWithin.rename_post (natBank_injective hr)
      (IntMul.exec hw (x.comap (natBank hr)) hbeta hf (by rw [Data.comap_regs, hpa]; exact h₁)
        (by rw [Data.comap_regs, hpb]; exact h₂) hfit)
  exact ⟨y, hy, h₁', h₂', h₃', h₄', fun q hq => hout q (natBank_ne hr hq)⟩

/-- **`IntNeg` in a bank.** -/
theorem intNeg_call (hr : 20 ≤ r) (hw : 2 ≤ w) (x : Data r) {z : ℤ} {F P : ℕ}
    (hbeta : x.regs (natBank hr IntNeg.beta) = radix w)
    (hf : x.regs (natBank hr IntNeg.frontier) = F)
    (hpa : x.regs (natBank hr IntNeg.pa) = P) (h : IntAt w x.mem P z F)
    (hfit : Fits w (F + IntNeg.alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w (IntNeg.program.rename (natBank hr)) x y
        (IntNeg.time (digitLen w z.natAbs)) ∧
      y.regs (natBank hr IntNeg.res) = F ∧
      IntAt w y.mem F (-z) (y.regs (natBank hr IntNeg.frontier)) ∧
      y.regs (natBank hr IntNeg.frontier) ≤ F + IntNeg.alloc (digitLen w z.natAbs) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin r, 20 ≤ q.val → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃', h₄', -, -⟩, hout⟩ :=
    ExecWithin.rename_post (natBank_injective hr)
      (IntNeg.exec hw (x.comap (natBank hr)) hbeta hf (by rw [Data.comap_regs, hpa]; exact h)
        hfit)
  exact ⟨y, hy, h₁', h₂', h₃', h₄', fun q hq => hout q (natBank_ne hr hq)⟩

/-- **`IntCmp` in a bank**: `0`, `1`, `2` for `<`, `=`, `>`; memory unchanged. -/
theorem intCmp_call (hr : 18 ≤ r) (hw : 2 ≤ w) (x : Data r) {z₁ z₂ : ℤ} {F P₁ P₂ : ℕ}
    (hpa : x.regs (natBank hr IntCmp.pa) = P₁) (hpb : x.regs (natBank hr IntCmp.pb) = P₂)
    (h₁ : IntAt w x.mem P₁ z₁ F) (h₂ : IntAt w x.mem P₂ z₂ F) (hfit : Fits w F) :
    ∃ y, ExecWithin w (IntCmp.program.rename (natBank hr)) x y
        (IntCmp.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (natBank hr IntCmp.ord) = (if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2) ∧
      y.mem = x.mem ∧ ∀ q : Fin r, 18 ≤ q.val → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁', h₂', -, -⟩, hout⟩ :=
    ExecWithin.rename_post (natBank_injective hr)
      (IntCmp.exec hw (x.comap (natBank hr)) (by rw [Data.comap_regs, hpa]; exact h₁)
        (by rw [Data.comap_regs, hpb]; exact h₂) hfit)
  exact ⟨y, hy, h₁', h₂', fun q hq => hout q (natBank_ne hr hq)⟩

end Calls

/-! ### Digit bounds of sums and products -/

/-- The digits of a sum of integers below `2 ^ K`. -/
theorem digitLen_add_le' {w : ℕ} (hw : 2 ≤ w) {z₁ z₂ : ℤ} {K : ℕ}
    (h₁ : z₁.natAbs < 2 ^ K) (h₂ : z₂.natAbs < 2 ^ K) :
    digitLen w (z₁ + z₂).natAbs ≤ K + 1 := by
  refine digitLen_le_of_lt_pow hw ?_
  have := Int.natAbs_add_le z₁ z₂
  rw [pow_succ]; omega

/-- The digits of a product of integers below `2 ^ K₁` and `2 ^ K₂`. -/
theorem digitLen_mul_le' {w : ℕ} (hw : 2 ≤ w) {z₁ z₂ : ℤ} {K₁ K₂ : ℕ}
    (h₁ : z₁.natAbs < 2 ^ K₁) (h₂ : z₂.natAbs < 2 ^ K₂) :
    digitLen w (z₁ * z₂).natAbs ≤ K₁ + K₂ := by
  refine digitLen_le_of_lt_pow hw ?_
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul'' h₁ h₂

end ShortestVectorLIP.WordRAM.MV13W
