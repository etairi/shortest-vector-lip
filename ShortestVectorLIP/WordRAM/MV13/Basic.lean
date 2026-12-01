import ShortestVectorLIP.WordRAM.LLL.LLLW2
import CslibFrontier.Computability.WordRAM.Copy

/-!
# [MV13] on the word RAM, I: integer vectors and lists of vectors

The representations and the vector routines shared by the word-RAM implementation of the
Voronoi cell algorithm of Micciancio–Voulgaris ([MV13], `ShortestVectorLIP.MV13.mv13Run`). It
proves no numbered lemma of the paper.

## Representations

All data are persistent: a structure is never modified once written, every routine writes its
results at the frontier, and a structure valid below the frontier stays valid as long as memory
below the frontier is unchanged (the frame lemmas `mono_mem`).

* `PVecAt w mem P v F`: an integer vector `v : Fin m → ℤ` as the `m` cells `P, …, P + m − 1`, the
  cell `P + c` a pointer to the integer `v c` (`IntAt`); this is the layout of a row of an
  `IntTableAt`, so the rows of an integer table are vectors without copying.
* `VNAt w mem R v F`: a vector with its squared norm, the two cells `R` (a pointer to the vector)
  and `R + 1` (a pointer to the integer `v ⬝ᵥ v`).
* `VNListAt w mem L vs F`: a list of vectors with their norms, the cell `L + i` a pointer to a
  record (`VNAt`) of `vs[i]`. The length is kept in a register.

## Routines

* `dot_exec`: `LLLDotW` (`WordRAM/LLL/LLLW2`) on two vectors: `u ⬝ᵥ v`.
* `AxpyW`: the fresh vector `u − r v` (`ArrayCopy`, then `LLLAxpyW` on the copy).
* `NormRecW`: a record of a vector with its squared norm.
* `AppendW`: a list with one more entry, as a fresh copy (so that lists stay persistent).
* `ConstsW`: the integers `0`, `1`, `−1`, the zero vector and its record.
* `MapAxpyW`: the list of the vectors `z − r v`, `v` in a list.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

/-! ### Entries indexed by natural numbers -/

section Ext

variable {m : ℕ}

/-- The entries of `v`, indexed by natural numbers, `0` from `m` on. -/
def ext (v : Fin m → ℤ) (c : ℕ) : ℤ := if h : c < m then v ⟨c, h⟩ else 0

/-- An entry of `ext v` inside the range. -/
theorem ext_of_lt (v : Fin m → ℤ) {c : ℕ} (hc : c < m) : ext v c = v ⟨c, hc⟩ :=
  dite_eq_left hc

/-- An entry of `ext v` at a `Fin` index. -/
@[simp] theorem ext_fin (v : Fin m → ℤ) (c : Fin m) : ext v c = v c := ext_of_lt v c.2

/-- The dot product as a sum over natural-number indices. -/
theorem dot_eq_sum_ext (u v : Fin m → ℤ) :
    u ⬝ᵥ v = ∑ c ∈ Finset.range m, ext u c * ext v c := by
  rw [dotProduct, ← Fin.sum_univ_eq_sum_range (fun c => ext u c * ext v c) m]
  simp only [ext_fin]

/-- A squared norm is nonnegative. -/
theorem dot_self_nonneg' (v : Fin m → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- An entry is at most the squared norm: `|v_c| ≤ v_c² ≤ v ⬝ᵥ v`. -/
theorem natAbs_entry_le (v : Fin m → ℤ) (c : Fin m) : ((v c).natAbs : ℤ) ≤ v ⬝ᵥ v := by
  have h1 : v c * v c ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun l => v l * v l) (fun l _ => mul_self_nonneg (v l))
      (Finset.mem_univ c)
  have h2 : ((v c).natAbs : ℤ) ≤ v c * v c := by
    rcases Nat.eq_zero_or_pos (v c).natAbs with h0 | hpos
    · rw [h0]; exact mul_self_nonneg _
    · have : ((v c).natAbs : ℤ) * 1 ≤ ((v c).natAbs : ℤ) * ((v c).natAbs : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hpos) (by positivity)
      rw [Int.natAbs_mul_self'] at this
      linarith
  linarith

/-- An entry indexed by a natural number is at most the squared norm. -/
theorem natAbs_ext_le (v : Fin m → ℤ) (c : ℕ) : ((ext v c).natAbs : ℤ) ≤ v ⬝ᵥ v := by
  by_cases hc : c < m
  · rw [ext_of_lt v hc]; exact natAbs_entry_le v ⟨c, hc⟩
  · rw [ext, dite_eq_right hc]; simpa using dot_self_nonneg' v

/-- `|ab| ≤ a² + b²` for integers. -/
theorem natAbs_mul_le_sq_add_sq (a b : ℤ) : ((a * b).natAbs : ℤ) ≤ a * a + b * b := by
  rw [Int.natAbs_mul]
  push_cast
  have h1 : (0 : ℤ) ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have h2 : |a| * |a| = a * a := abs_mul_abs_self a
  have h3 : |b| * |b| = b * b := abs_mul_abs_self b
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- **Partial dot products** are bounded by the sum of the squared norms. -/
theorem natAbs_partial_dot_le (u v : Fin m → ℤ) (t : ℕ) :
    ((∑ c ∈ Finset.range t, ext u c * ext v c).natAbs : ℤ) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have h1 : ((∑ c ∈ Finset.range t, ext u c * ext v c).natAbs : ℤ) ≤
      ∑ c ∈ Finset.range t, ((ext u c * ext v c).natAbs : ℤ) := by
    have := Int.natAbs_sum_le (Finset.range t) (fun c => ext u c * ext v c)
    exact_mod_cast this
  have h2 : ∑ c ∈ Finset.range t, ((ext u c * ext v c).natAbs : ℤ) ≤
      ∑ c ∈ Finset.range t, (ext u c * ext u c + ext v c * ext v c) :=
    Finset.sum_le_sum fun c _ => natAbs_mul_le_sq_add_sq _ _
  have h3 : ∀ c, m ≤ c → ext u c * ext u c + ext v c * ext v c = 0 := by
    intro c hc
    rw [ext, dite_eq_right (by omega), ext, dite_eq_right (by omega)]; ring
  have h4 : ∑ c ∈ Finset.range t, (ext u c * ext u c + ext v c * ext v c) ≤
      ∑ c ∈ Finset.range m, (ext u c * ext u c + ext v c * ext v c) := by
    rcases le_total t m with htm | hmt
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr htm)
        fun c _ _ => by nlinarith [mul_self_nonneg (ext u c), mul_self_nonneg (ext v c)]
    · rw [← Finset.sum_range_add_sum_Ico _ hmt]
      have : ∑ c ∈ Finset.Ico m t, (ext u c * ext u c + ext v c * ext v c) = 0 :=
        Finset.sum_eq_zero fun c hc => h3 c (Finset.mem_Ico.mp hc).1
      rw [this, add_zero]
  have h5 : ∑ c ∈ Finset.range m, (ext u c * ext u c + ext v c * ext v c) = u ⬝ᵥ u + v ⬝ᵥ v := by
    rw [Finset.sum_add_distrib, ← dot_eq_sum_ext, ← dot_eq_sum_ext]
  linarith

/-- The entries of `u − r v`. -/
theorem ext_axpy (u v : Fin m → ℤ) (r : ℤ) (c : ℕ) (hc : c < m) :
    ext (fun c => u c - r * v c) c = ext u c - r * ext v c := by
  rw [ext_of_lt _ hc, ext_of_lt _ hc, ext_of_lt _ hc]

end Ext

/-! ### Representations -/

section Repr

variable {w : ℕ} {mem mem' : ℕ → ℕ} {F F' : ℕ} {m : ℕ}

/-- An integer vector `v` of length `m` at `P`: the cell `P + c` holds a pointer to the integer
`v c`, all below `F`. -/
def PVecAt (w : ℕ) (mem : ℕ → ℕ) (P : ℕ) {m : ℕ} (v : Fin m → ℤ) (F : ℕ) : Prop :=
  P + m ≤ F ∧ ∀ c : Fin m, IntAt w mem (mem (P + c)) (v c) F

/-- A vector with its squared norm at `R`: the cell `R` holds a pointer to the vector
(`PVecAt`) and the cell `R + 1` a pointer to the integer `v ⬝ᵥ v`, all below `F`. -/
def VNAt (w : ℕ) (mem : ℕ → ℕ) (R : ℕ) {m : ℕ} (v : Fin m → ℤ) (F : ℕ) : Prop :=
  R + 2 ≤ F ∧ PVecAt w mem (mem R) v F ∧ IntAt w mem (mem (R + 1)) (v ⬝ᵥ v) F

/-- A list of vectors with their norms at `L`: the cell `L + i` holds a pointer to a record
(`VNAt`) of `vs[i]`, all below `F`. -/
def VNListAt (w : ℕ) (mem : ℕ → ℕ) (L : ℕ) {m : ℕ} (vs : List (Fin m → ℤ)) (F : ℕ) : Prop :=
  L + vs.length ≤ F ∧ ∀ (i : ℕ) (hi : i < vs.length), VNAt w mem (mem (L + i)) vs[i] F

/-- An entry of a vector, indexed by a natural number. -/
theorem PVecAt.entry {P : ℕ} {v : Fin m → ℤ} (h : PVecAt w mem P v F) {c : ℕ} (hc : c < m) :
    IntAt w mem (mem (P + c)) (ext v c) F := by
  rw [ext_of_lt v hc]; exact h.2 ⟨c, hc⟩

/-- **Frame.** -/
theorem PVecAt.mono_mem {P : ℕ} {v : Fin m → ℤ} (h : PVecAt w mem P v F)
    (hm : ∀ a < F, mem' a = mem a) : PVecAt w mem' P v F := by
  refine ⟨h.1, fun c => ?_⟩
  rw [hm (P + c) (by have := c.2; have := h.1; omega)]
  exact (h.2 c).mono_mem hm

/-- Raising the bound keeps a vector. -/
theorem PVecAt.mono {P : ℕ} {v : Fin m → ℤ} (h : PVecAt w mem P v F) (hF : F ≤ F') :
    PVecAt w mem P v F' :=
  ⟨h.1.trans hF, fun c => (h.2 c).mono hF⟩

/-- **Frame.** -/
theorem VNAt.mono_mem {R : ℕ} {v : Fin m → ℤ} (h : VNAt w mem R v F)
    (hm : ∀ a < F, mem' a = mem a) : VNAt w mem' R v F := by
  obtain ⟨hR, hP, hN⟩ := h
  refine ⟨hR, ?_, ?_⟩
  · rw [hm R (by omega)]; exact hP.mono_mem hm
  · rw [hm (R + 1) (by omega)]; exact hN.mono_mem hm

/-- Raising the bound keeps a record. -/
theorem VNAt.mono {R : ℕ} {v : Fin m → ℤ} (h : VNAt w mem R v F) (hF : F ≤ F') :
    VNAt w mem R v F' :=
  ⟨h.1.trans hF, h.2.1.mono hF, h.2.2.mono hF⟩

/-- **Frame.** -/
theorem VNListAt.mono_mem {L : ℕ} {vs : List (Fin m → ℤ)} (h : VNListAt w mem L vs F)
    (hm : ∀ a < F, mem' a = mem a) : VNListAt w mem' L vs F := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [hm (L + i) (by have := h.1; omega)]
  exact (h.2 i hi).mono_mem hm

/-- Raising the bound keeps a list of records. -/
theorem VNListAt.mono {L : ℕ} {vs : List (Fin m → ℤ)} (h : VNListAt w mem L vs F)
    (hF : F ≤ F') : VNListAt w mem L vs F' :=
  ⟨h.1.trans hF, fun i hi => (h.2 i hi).mono hF⟩

/-- The empty list, at any address below `F`. -/
theorem VNListAt.nil {L : ℕ} (hL : L ≤ F) : VNListAt w mem L ([] : List (Fin m → ℤ)) F :=
  ⟨by simpa using hL, fun i hi => absurd hi (by simp)⟩

/-- The record of an entry of a list. -/
theorem VNListAt.get {L : ℕ} {vs : List (Fin m → ℤ)} (h : VNListAt w mem L vs F) {i : ℕ}
    (hi : i < vs.length) : VNAt w mem (mem (L + i)) vs[i] F :=
  h.2 i hi

/-- A list whose cells are those of another list. -/
theorem VNListAt.of_cells {L L' : ℕ} {vs : List (Fin m → ℤ)} (h : VNListAt w mem L vs F)
    (hL' : L' + vs.length ≤ F) (hc : ∀ i < vs.length, mem (L' + i) = mem (L + i)) :
    VNListAt w mem L' vs F :=
  ⟨hL', fun i hi => by rw [hc i hi]; exact h.2 i hi⟩

end Repr

/-! ### Small integers -/

section Small

variable {w : ℕ} {mem : ℕ → ℕ}

/-- The digits of `1`. -/
theorem digitsOf_one {w : ℕ} (hw : 2 ≤ w) : digitsOf w 1 = [1] := by
  unfold digitsOf
  exact Nat.digits_of_lt _ 1 one_ne_zero (one_lt_radix hw)

/-- The integer `1` has one digit. -/
theorem digitLen_one {w : ℕ} (hw : 2 ≤ w) : digitLen w 1 = 1 := by
  rw [digitLen, digitsOf_one hw]; rfl

/-- The integer `0` from its two cells. -/
theorem intAt_zero_cells {p f : ℕ} (h0 : mem p = 0) (h1 : mem (p + 1) = 0) (hf : p + 2 ≤ f) :
    IntAt w mem p 0 f := by
  refine ⟨by rw [h0]; rfl, holds_zero h1, ?_⟩
  unfold blockEnd
  rw [Int.natAbs_zero, digitLen_zero]
  omega

/-- The integer `1` from its three cells. -/
theorem intAt_one_cells (hw : 2 ≤ w) {p f : ℕ} (h0 : mem p = 0) (h1 : mem (p + 1) = 1)
    (h2 : mem (p + 2) = 1) (hf : p + 3 ≤ f) : IntAt w mem p 1 f := by
  refine ⟨by rw [h0]; rfl, ⟨?_, fun i hi => ?_⟩, ?_⟩
  · show mem (p + 1) = digitLen w (1 : ℤ).natAbs
    rw [h1]; simp [digitLen_one hw]
  · have hi' : i < 1 := by simpa [digitLen_one hw] using hi
    have : i = 0 := by omega
    subst this
    show mem (p + 1 + 1 + 0) = (digitsOf w (1 : ℤ).natAbs).getD 0 0
    simp [digitsOf_one hw, h2]
  · unfold blockEnd
    simp [digitLen_one hw]
    omega

/-- The integer `−1` from its three cells. -/
theorem intAt_negOne_cells (hw : 2 ≤ w) {p f : ℕ} (h0 : mem p = 1) (h1 : mem (p + 1) = 1)
    (h2 : mem (p + 2) = 1) (hf : p + 3 ≤ f) : IntAt w mem p (-1) f := by
  refine ⟨by rw [h0]; rfl, ⟨?_, fun i hi => ?_⟩, ?_⟩
  · show mem (p + 1) = digitLen w (-1 : ℤ).natAbs
    rw [h1]; simp [digitLen_one hw]
  · have hi' : i < 1 := by simpa [digitLen_one hw] using hi
    have : i = 0 := by omega
    subst this
    show mem (p + 1 + 1 + 0) = (digitsOf w (-1 : ℤ).natAbs).getD 0 0
    simp [digitsOf_one hw, h2]
  · unfold blockEnd
    simp [digitLen_one hw]
    omega

/-- An integer below `2 ^ K` in absolute value has at most `K` digits. -/
theorem digitLen_le_of_lt_pow {w : ℕ} (hw : 2 ≤ w) {N K : ℕ} (h : N < 2 ^ K) :
    digitLen w N ≤ K := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, digitLen_zero]; omega
  · have h1 := digitLen_le_log hw N
    have h2 : Nat.log 2 N < K := Nat.log_lt_of_lt_pow hpos.ne' h
    omega

end Small

/-! ### Dot products -/

/-- **The dot product** `u ⬝ᵥ v` of two vectors (`LLLDotW` with an empty table region), on
renamed registers. With squared norms at most `X` and `2 X < 2 ^ K`, every entry and partial sum
is below `2 ^ K` (`natAbs_partial_dot_le`). -/
theorem dot_exec {r w : ℕ} (g : Fin 80 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m P1 P2 Pz F X K : ℕ} {u v : Fin m → ℤ}
    (hbeta : x.regs (g LLLDotW.beta) = radix w) (hf : x.regs (g LLLDotW.frontier) = F)
    (ha : x.regs (g LLLDotW.pa) = P1) (hb : x.regs (g LLLDotW.pb) = P2)
    (hN : x.regs (g LLLDotW.len) = m) (hacc : x.regs (g LLLDotW.acc) = Pz)
    (hu : PVecAt w x.mem P1 u F) (hv : PVecAt w x.mem P2 v F) (hz : IntAt w x.mem Pz 0 F)
    (huX : u ⬝ᵥ u ≤ (X : ℤ)) (hvX : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K)
    (hfit : Fits w (F + LLLVec.alloc m K)) :
    ∃ y, ExecWithin w (LLLDotW.program.rename g) x y (LLLVec.time m K) ∧
      IntAt w y.mem (y.regs (g LLLDotW.res)) (u ⬝ᵥ v) (y.regs (g LLLDotW.frontier)) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs (g LLLDotW.frontier) ∧
      y.regs (g LLLDotW.frontier) ≤ F + LLLVec.alloc m K ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  have hout : ∀ {P : ℕ} {z : ℤ}, IntAt w x.mem P z F → IntOut w x.mem P z 0 0 F :=
    fun h => Or.inr ⟨Nat.zero_le _, h⟩
  have hKz : ((2 * X : ℕ) : ℤ) < 2 ^ K := by exact_mod_cast hK
  have hent : ∀ (y : Fin m → ℤ), y ⬝ᵥ y ≤ (X : ℤ) → ∀ c < m, (ext y c).natAbs < 2 ^ K := by
    intro y hy c _
    have h1 := natAbs_ext_le y c
    have : ((ext y c).natAbs : ℤ) < 2 ^ K := by push_cast at hKz; linarith
    exact_mod_cast this
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩ := LLLDotW.exec_rename g hg hw x (A := P1) (B := P2)
    (N := m) (K := K) (lo := 0) (hi := 0) (F := F) (a := ext u) (b := ext v) hbeta hf ha hb hN
    hu.1 hv.1 le_rfl (Nat.zero_le _) (fun c hc => hout (hu.entry hc))
    (fun c hc => hout (hv.entry hc)) (by rw [hacc]; exact hout hz) (hent u huX) (hent v hvX)
    (fun t _ => by
      have h1 := natAbs_partial_dot_le u v t
      have : ((∑ c ∈ Finset.range t, ext u c * ext v c).natAbs : ℤ) < 2 ^ K := by
        push_cast at hKz; linarith
      exact_mod_cast this)
    hfit
  refine ⟨y, hy, ?_, h₂, h₃, h₄, hframe⟩
  rw [dot_eq_sum_ext]
  exact h₁.intAt (Nat.zero_le _)

/-! ### Copying cells -/

/-- **Copy** `k` cells from `S` to `D ≥ S + k` (`ArrayCopy` in the bank `0, …, 6` of a register
file of `r ≥ 7` registers): the cells `D + i`, `i < k`, receive those of `S + i`, nothing else
changes in memory, and the registers from `7` on keep their values. -/
theorem copy_exec {r w : ℕ} (hr : 7 ≤ r) (x : Data r) {S D k : ℕ}
    (hs : x.regs (natBank hr ArrayCopy.src) = S) (hd : x.regs (natBank hr ArrayCopy.dst) = D)
    (hk : x.regs (natBank hr ArrayCopy.len) = k) (h1 : Fits w 1) (hfd : Fits w (D + k))
    (hdisj : S + k ≤ D) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank hr)) x y (7 * k + 4) ∧
      (∀ i < k, y.mem (D + i) = x.mem (S + i)) ∧ (∀ a, (a < D ∨ D + k ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin r, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank hr)).regs ArrayCopy.src = S := hs
  have hd' : (x.comap (natBank hr)).regs ArrayCopy.dst = D := hd
  have hk' : (x.comap (natBank hr)).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective hr)
    (ArrayCopy.exec (x.comap (natBank hr)) h1 (by rw [hs', hk']; exact hfd.of_le (by omega))
      (by rw [hd', hk']; exact hfd) (by rw [hs', hd', hk']; exact hdisj))
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  refine ⟨y, by rw [hk'] at hy; exact hy, fun i hi => ?_, fun a ha => ?_, fun q hq =>
    hout q (natBank_ne hr hq)⟩
  · rw [hm]; exact ArrayCopy.copyPrefix_read hi
  · rw [hm]; exact ArrayCopy.copyPrefix_outside (by omega)

/-! ### The fresh vector `u − r v` -/

namespace AxpyW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 96 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 96 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 96 := 2
/-- The radix of `LLLAxpyW` (bank register `LLLAxpyW.beta`). -/
abbrev aBeta : Fin 96 := 57
/-- The frontier of `LLLAxpyW` (bank register `LLLAxpyW.frontier`). -/
abbrev aFrontier : Fin 96 := 59
/-- The targets of `LLLAxpyW` (bank register `LLLAxpyW.tgt`). -/
abbrev aTgt : Fin 96 := 64
/-- The sources of `LLLAxpyW` (bank register `LLLAxpyW.src`). -/
abbrev aSrc : Fin 96 := 65
/-- The length of `LLLAxpyW` (bank register `LLLAxpyW.len`). -/
abbrev aLen : Fin 96 := 66
/-- The multiplier of `LLLAxpyW` (bank register `LLLAxpyW.pr`). -/
abbrev aPr : Fin 96 := 67
/-- Input: the vector `u` (preserved). -/
abbrev pu : Fin 96 := 80
/-- Input: the vector `v` (preserved). -/
abbrev pv : Fin 96 := 81
/-- Input: the integer `r` (preserved). -/
abbrev pr : Fin 96 := 82
/-- Input: the length `m` (preserved). -/
abbrev len : Fin 96 := 83
/-- The radix (preserved). -/
abbrev beta : Fin 96 := 84
/-- The frontier. -/
abbrev frontier : Fin 96 := 85
/-- Output: the vector `u − r v`. -/
abbrev res : Fin 96 := 86

/-- **The vector `u − r v`**: copy the pointers of `u` to the frontier, then replace each entry
`u_c` of the copy by `u_c − r v_c` (`LLLAxpyW`, with the copy as its table region). -/
def program : Code .standard 96 := ram[
  cSrc ← pu; cDst ← frontier; cLen ← len;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  res ← frontier; frontier ← frontier + len;
  aTgt ← res; aSrc ← pv; aLen ← len; aPr ← pr; aBeta ← beta; aFrontier ← frontier;
  ⟪LLLAxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier ]

/-- The instruction bound, for entries and multiplier below `2 ^ K`. -/
def time (m K : ℕ) : ℕ := 7 * m + LLLVec.time m K + 20

/-- The cells allocated. -/
def alloc (m K : ℕ) : ℕ := m + LLLVec.alloc m K

/-- **`u − r v` on the word RAM.** For vectors `u` at `pu` and `v` at `pv` and an integer `r` at
`pr`, below the frontier `F`, with all entries and `r` below `2 ^ K` in absolute value, the
program writes the vector `u − r v` at `F` (`res = F`), within `time m K` instructions and
`alloc m K` cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 96) {m Pu Pv Pr F K : ℕ} {u v : Fin m → ℤ}
    {r : ℤ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpu : x.regs pu = Pu)
    (hpv : x.regs pv = Pv) (hpr : x.regs pr = Pr) (hlen : x.regs len = m)
    (hu : PVecAt w x.mem Pu u F) (hv : PVecAt w x.mem Pv v F) (hr : IntAt w x.mem Pr r F)
    (huK : ∀ c, (u c).natAbs < 2 ^ K) (hvK : ∀ c, (v c).natAbs < 2 ^ K)
    (hrK : r.natAbs < 2 ^ K) (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w program x y (time m K) ∧ y.regs res = F ∧
      PVecAt w y.mem F (fun c => u c - r * v c) (y.regs frontier) ∧
      F + m ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pu = Pu ∧
      y.regs pv = Pv ∧ y.regs pr = Pr ∧ y.regs len = m := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hal : alloc m K = m + LLLVec.alloc m K := rfl
  unfold program
  wram_exec [hpu, hf, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  refine WP.of_spec (copy_exec (r := 96) (by norm_num) x₁ (S := Pu) (D := F) (k := m)
    (by subst hx₁; wram_simp [hpu]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hlen]) h1 (hfit.of_le (by omega)) hu.1) ?_
  rintro y₁ ⟨hc₁, ho₁, hr₁⟩
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : y₁.regs pu = Pu ∧ y₁.regs pv = Pv ∧ y₁.regs pr = Pr ∧ y₁.regs len = m ∧
      y₁.regs beta = radix w ∧ y₁.regs frontier = F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₁ _ (by decide)]; subst hx₁; wram_simp [hpu, hpv, hpr, hlen, hbeta, hf])
  obtain ⟨k₁u, k₁v, k₁r, k₁l, k₁β, k₁f⟩ := k₁
  have hfm : Fits w (F + m) := hfit.of_le (by omega)
  wram_exec [k₁f, k₁l, k₁v, k₁r, k₁β]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [ho₁ a (Or.inl ha), em₁]
  have hout : ∀ {P : ℕ} {z : ℤ}, IntAt w x.mem P z F →
      IntOut w x₂.mem P z F (F + m) (F + m) := fun h =>
    Or.inl (by rw [em₂]; exact h.mono_mem hm₁)
  wram_call (LLLAxpyW.exec_rename (natBank (k := 80) (n := 96) (by norm_num))
    (natBank_injective _) hw x₂ (T := F) (Sr := Pv) (N := m) (K := K) (lo := F) (hi := F + m)
    (F := F + m) (u := ext u) (v := ext v) (r := r)
    (by subst hx₂; wram_simp [k₁β]) (by subst hx₂; wram_simp [k₁f])
    (by subst hx₂; wram_simp [k₁f]) (by subst hx₂; wram_simp [k₁v])
    (by subst hx₂; wram_simp [k₁l]) le_rfl le_rfl (by have := hu.1; have := hv.1; omega)
    (Or.inl hv.1) le_rfl
    (fun i hi => by
      rw [show x₂.mem (F + i) = x.mem (Pu + i) by rw [em₂, hc₁ i hi, em₁]]
      exact hout (hu.entry hi))
    (fun i hi => by
      rw [show x₂.mem (Pv + i) = x.mem (Pv + i) by
        rw [em₂, ho₁ _ (Or.inl (by have := hv.1; omega)), em₁]]
      exact hout (hv.entry hi))
    (by subst hx₂; wram_simp [k₁r]; exact hout hr)
    (fun i hi => by rw [ext_of_lt u hi]; exact huK _)
    (fun i hi => by rw [ext_of_lt v hi]; exact hvK _) hrK
    (by rw [show F + m + LLLVec.alloc m K = F + alloc m K by rw [hal]; ring]; exact hfit))
    with y₂ ⟨hT₂, hM₂, hF₂, hF₂', hr₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
  replace hT₂ : ∀ i < m, IntOut w y₂.mem (y₂.mem (F + i)) (ext u i - r * ext v i) F (F + m) F₂ :=
    hF₂e ▸ hT₂
  replace hF₂ : F + m ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ F + m + LLLVec.alloc m K := hF₂e ▸ hF₂'
  have g₂ : ∀ q : Fin 96, 80 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hr₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pu = Pu ∧ y₂.regs pv = Pv ∧ y₂.regs pr = Pr ∧ y₂.regs len = m ∧
      y₂.regs beta = radix w ∧ y₂.regs res = F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hx₂; wram_simp [k₁u, k₁v, k₁r, k₁l, k₁β, k₁f])
  obtain ⟨k₂u, k₂v, k₂r, k₂l, k₂β, k₂res⟩ := k₂
  wram_exec [hF₂e]
  refine ⟨by unfold time; omega, by wram_simp [k₂res], ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [k₂β], by wram_simp [k₂u],
    by wram_simp [k₂v], by wram_simp [k₂r], by wram_simp [k₂l]⟩
  · wram_simp
    refine ⟨by omega, fun c => ?_⟩
    have h := (hT₂ c c.2).intAt (by omega)
    rw [ext_fin, ext_fin] at h
    exact h
  · wram_simp
    rw [hM₂ a (by omega) (Or.inl ha), em₂, hm₁ a ha]

/-- `AxpyW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 96 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {m Pu Pv Pr F K : ℕ} {u v : Fin m → ℤ} {r : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpu : x.regs (g pu) = Pu) (hpv : x.regs (g pv) = Pv) (hpr : x.regs (g pr) = Pr)
    (hlen : x.regs (g len) = m) (hu : PVecAt w x.mem Pu u F) (hv : PVecAt w x.mem Pv v F)
    (hr : IntAt w x.mem Pr r F) (huK : ∀ c, (u c).natAbs < 2 ^ K)
    (hvK : ∀ c, (v c).natAbs < 2 ^ K) (hrK : r.natAbs < 2 ^ K) (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m K) ∧ y.regs (g res) = F ∧
      PVecAt w y.mem F (fun c => u c - r * v c) (y.regs (g frontier)) ∧
      F + m ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pu) = Pu ∧
      y.regs (g pv) = Pv ∧ y.regs (g pr) = Pr ∧ y.regs (g len) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpu hpv hpr hlen hu hv hr huK hvK
      hrK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end AxpyW

/-! ### A vector with its squared norm -/

namespace NormRecW

/-- The radix of `LLLDotW` (bank register `LLLDotW.beta`). -/
abbrev dBeta : Fin 96 := 57
/-- The frontier of `LLLDotW` (bank register `LLLDotW.frontier`). -/
abbrev dFrontier : Fin 96 := 59
/-- The result of `LLLDotW` (bank register `LLLDotW.res`). -/
abbrev dRes : Fin 96 := 60
/-- The first vector of `LLLDotW` (bank register `LLLDotW.pa`). -/
abbrev dPa : Fin 96 := 64
/-- The second vector of `LLLDotW` (bank register `LLLDotW.pb`). -/
abbrev dPb : Fin 96 := 65
/-- The length of `LLLDotW` (bank register `LLLDotW.len`). -/
abbrev dLen : Fin 96 := 66
/-- The accumulator of `LLLDotW` (bank register `LLLDotW.acc`). -/
abbrev dAcc : Fin 96 := 67
/-- Input: the vector (preserved). -/
abbrev pv : Fin 96 := 80
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 96 := 81
/-- Input: the length `m` (preserved). -/
abbrev len : Fin 96 := 82
/-- The radix (preserved). -/
abbrev beta : Fin 96 := 83
/-- The frontier. -/
abbrev frontier : Fin 96 := 84
/-- Output: the record. -/
abbrev res : Fin 96 := 85
/-- The pointer to the squared norm. -/
abbrev t : Fin 96 := 86
/-- Scratch address. -/
abbrev a : Fin 96 := 87
/-- Constant one. -/
abbrev one : Fin 96 := 88

/-- **The record of a vector**: its squared norm (`LLLDotW`), then the two cells of the record at
the frontier. -/
def program : Code .standard 96 := ram[
  dPa ← pv; dPb ← pv; dLen ← len; dAcc ← pz; dBeta ← beta; dFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier; t ← dRes; one ← #1;
  res ← frontier; *res ← pv; a ← res + one; *a ← t; frontier ← a + one ]

/-- The instruction bound. -/
def time (m K : ℕ) : ℕ := LLLVec.time m K + 20

/-- The cells allocated. -/
def alloc (m K : ℕ) : ℕ := LLLVec.alloc m K + 2

/-- **The record of a vector on the word RAM.** For a vector `v` at `pv` and the integer `0` at
`pz` below the frontier `F`, with `v ⬝ᵥ v ≤ X` and `2 X < 2 ^ K`, the program writes a record
(`VNAt`) of `v` at the frontier and leaves its address in `res`, within `time m K` instructions
and `alloc m K` cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 96) {m Pv Pz F X K : ℕ} {v : Fin m → ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpv : x.regs pv = Pv)
    (hpz : x.regs pz = Pz) (hlen : x.regs len = m) (hv : PVecAt w x.mem Pv v F)
    (hz : IntAt w x.mem Pz 0 F) (hvX : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K)
    (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w program x y (time m K) ∧ F ≤ y.regs res ∧
      VNAt w y.mem (y.regs res) v (y.regs frontier) ∧ y.regs frontier = y.regs res + 2 ∧
      y.regs frontier ≤ F + alloc m K ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pv = Pv ∧ y.regs pz = Pz ∧ y.regs len = m := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hal : alloc m K = LLLVec.alloc m K + 2 := rfl
  unfold program
  wram_exec [hpv, hlen, hpz, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (dot_exec (natBank (k := 80) (n := 96) (by norm_num)) (natBank_injective _) hw x₁
    (P1 := Pv) (P2 := Pv) (Pz := Pz) (F := F) (X := X) (K := K) (u := v) (v := v)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpv]) (by subst hx₁; wram_simp [hpv])
    (by subst hx₁; wram_simp [hlen]) (by subst hx₁; wram_simp [hpz])
    (by rw [em₁]; exact hv) (by rw [em₁]; exact hv) (by rw [em₁]; exact hz) hvX hvX hK
    (hfit.of_le (by omega)))
    with y₁ ⟨hint₁, hm₁, hF₁, hF₁', hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs dFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs dRes = q := ⟨_, rfl⟩
  replace hint₁ : IntAt w y₁.mem Q₁ (v ⬝ᵥ v) F₁ := hF₁e ▸ hQ₁ ▸ hint₁
  replace hF₁ : F ≤ F₁ := hF₁e ▸ hF₁
  replace hF₁' : F₁ ≤ F + LLLVec.alloc m K := hF₁e ▸ hF₁'
  have g₁ : ∀ q : Fin 96, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hr₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs pv = Pv ∧ y₁.regs pz = Pz ∧ y₁.regs len = m ∧ y₁.regs beta = radix w := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₁ _ (by decide)]; subst hx₁; wram_simp [hpv, hpz, hlen, hbeta])
  obtain ⟨k₁v, k₁z, k₁l, k₁β⟩ := k₁
  have hfF : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  wram_exec [hF₁e, hQ₁, k₁v]
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp, by wram_simp; omega,
    fun a ha => ?_, by wram_simp [k₁β], by wram_simp [k₁v], by wram_simp [k₁z],
    by wram_simp [k₁l]⟩
  · wram_simp
    have hmF : ∀ a < F₁, (Function.update (Function.update y₁.mem F₁ Pv) (F₁ + 1) Q₁) a =
        y₁.mem a := fun a ha => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact ((hv.mono_mem hm₁').mono hF₁).mono_mem hmF |>.mono (by omega)
    · rw [Function.update_self]
      exact (hint₁.mono_mem hmF).mono (by omega)
  · wram_simp
    exact hm₁' a ha

/-- `NormRecW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 96 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {m Pv Pz F X K : ℕ} {v : Fin m → ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpv : x.regs (g pv) = Pv) (hpz : x.regs (g pz) = Pz) (hlen : x.regs (g len) = m)
    (hv : PVecAt w x.mem Pv v F) (hz : IntAt w x.mem Pz 0 F) (hvX : v ⬝ᵥ v ≤ (X : ℤ))
    (hK : 2 * X < 2 ^ K) (hfit : Fits w (F + alloc m K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m K) ∧ F ≤ y.regs (g res) ∧
      VNAt w y.mem (y.regs (g res)) v (y.regs (g frontier)) ∧
      y.regs (g frontier) = y.regs (g res) + 2 ∧ y.regs (g frontier) ≤ F + alloc m K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pv) = Pv ∧
      y.regs (g pz) = Pz ∧ y.regs (g len) = m ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpv hpz hlen hv hz hvX hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end NormRecW

/-! ### Appending to a list -/

namespace AppendW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 16 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 16 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 16 := 2
/-- Input: the array (preserved). -/
abbrev pl : Fin 16 := 7
/-- Input: its length `n` (preserved). -/
abbrev n : Fin 16 := 8
/-- Input: the new last cell (preserved). -/
abbrev val : Fin 16 := 9
/-- The frontier. -/
abbrev frontier : Fin 16 := 10
/-- Output: the new array. -/
abbrev res : Fin 16 := 11
/-- Scratch address. -/
abbrev t : Fin 16 := 12
/-- Constant one. -/
abbrev one : Fin 16 := 13

/-- **Append** a cell to an array of `n` cells, as a fresh array of `n + 1` cells at the
frontier. -/
def program : Code .standard 16 := ram[
  cSrc ← pl; cDst ← frontier; cLen ← n;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  res ← frontier; t ← frontier + n; *t ← val; one ← #1; frontier ← t + one ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 7 * n + 15

/-- **Appending on the word RAM.** For `n` cells at `L` with `L + n ≤ F` (the frontier), the
program copies them to `F`, writes `V` into `F + n`, leaves `F` in `res` and moves the frontier to
`F + n + 1`, within `time n` instructions. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {L N V F : ℕ} (hpl : x.regs pl = L) (hn : x.regs n = N)
    (hval : x.regs val = V) (hf : x.regs frontier = F) (hLF : L + N ≤ F)
    (hfit : Fits w (F + N + 1)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = F ∧
      (∀ i < N, y.mem (F + i) = x.mem (L + i)) ∧ y.mem (F + N) = V ∧
      y.regs frontier = F + N + 1 ∧ (∀ a < F, y.mem a = x.mem a) ∧ y.regs pl = L ∧
      y.regs n = N ∧ y.regs val = V := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hpl, hf, hn]
  refine WP.name fun x₁ hx₁ => ?_
  refine WP.of_spec (copy_exec (r := 16) (by norm_num) x₁ (S := L) (D := F) (k := N)
    (by subst hx₁; wram_simp [hpl]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hn]) h1 (hfit.of_le (by omega)) hLF) ?_
  rintro y₁ ⟨hc₁, ho₁, hr₁⟩
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : y₁.regs pl = L ∧ y₁.regs n = N ∧ y₁.regs val = V ∧ y₁.regs frontier = F := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₁ _ (by decide)]; subst hx₁; wram_simp [hpl, hn, hval, hf])
  obtain ⟨k₁l, k₁n, k₁v, k₁f⟩ := k₁
  have hfN : Fits w (F + N) := hfit.of_le (by omega)
  wram_exec [k₁f, k₁n, k₁v]
  refine ⟨by unfold time; omega, by wram_simp, fun i hi => ?_, by wram_simp, by wram_simp,
    fun a ha => ?_, by wram_simp [k₁l], by wram_simp [k₁n], by wram_simp [k₁v]⟩
  · wram_simp
    rw [hc₁ i hi, em₁]
  · wram_simp
    rw [ho₁ a (Or.inl ha), em₁]

/-- `AppendW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {L N V F : ℕ} (hpl : x.regs (g pl) = L) (hn : x.regs (g n) = N) (hval : x.regs (g val) = V)
    (hf : x.regs (g frontier) = F) (hLF : L + N ≤ F) (hfit : Fits w (F + N + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = F ∧
      (∀ i < N, y.mem (F + i) = x.mem (L + i)) ∧ y.mem (F + N) = V ∧
      y.regs (g frontier) = F + N + 1 ∧ (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g pl) = L ∧
      y.regs (g n) = N ∧ y.regs (g val) = V ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpl hn hval hf hLF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end AppendW

/-- **Appending to a list of records**: after `AppendW` on the cells of a list of `vs` at `L`
with the record `R` of `v`, the fresh array at `F` is a list of `vs ++ [v]`. -/
theorem VNListAt.append {w : ℕ} {mem mem' : ℕ → ℕ} {m L R F : ℕ} {vs : List (Fin m → ℤ)}
    {v : Fin m → ℤ} (hL : VNListAt w mem L vs F) (hR : VNAt w mem R v F)
    (hc : ∀ i < vs.length, mem' (F + i) = mem (L + i)) (hlast : mem' (F + vs.length) = R)
    (hm : ∀ a < F, mem' a = mem a) : VNListAt w mem' F (vs ++ [v]) (F + vs.length + 1) := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [List.getElem_append_left hlt, hc i hlt]
    exact ((hL.get hlt).mono_mem hm).mono (by omega)
  · rw [List.getElem_append_right (le_refl _), hlast]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact (hR.mono_mem hm).mono (by omega)

/-! ### Constants -/

namespace ConstsW

/-- The first cell of `LLLFillW` (bank register `LLLFillW.dst`). -/
abbrev fDst : Fin 90 := 64
/-- The number of cells of `LLLFillW` (bank register `LLLFillW.len`). -/
abbrev fLen : Fin 90 := 65
/-- The value of `LLLFillW` (bank register `LLLFillW.val`). -/
abbrev fVal : Fin 90 := 66
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 90 := 80
/-- The frontier. -/
abbrev frontier : Fin 90 := 81
/-- Output: the integer `0`. -/
abbrev pz : Fin 90 := 82
/-- Output: the integer `1`. -/
abbrev p1 : Fin 90 := 83
/-- Output: the integer `−1`. -/
abbrev pm1 : Fin 90 := 84
/-- Output: the zero vector. -/
abbrev pzv : Fin 90 := 85
/-- Output: the record of the zero vector. -/
abbrev pzr : Fin 90 := 86
/-- Constant one. -/
abbrev one : Fin 90 := 87
/-- Constant zero. -/
abbrev zero : Fin 90 := 88
/-- Scratch address. -/
abbrev t : Fin 90 := 89

/-- **The constants**: the integers `0`, `1`, `−1` at `F`, `F + 2`, `F + 5`, the zero vector of
length `m` at `F + 8` (`LLLFillW`, all entries the integer `0`) and its record at `F + 8 + m`. -/
def program : Code .standard 90 := ram[
  one ← #1; zero ← #0; pz ← frontier; *pz ← zero; t ← pz + one; *t ← zero;
  p1 ← t + one; *p1 ← zero; t ← p1 + one; *t ← one; t ← t + one; *t ← one;
  pm1 ← t + one; *pm1 ← one; t ← pm1 + one; *t ← one; t ← t + one; *t ← one;
  pzv ← t + one;
  fDst ← pzv; fLen ← len; fVal ← pz;
  ⟪LLLFillW.program.rename (natBank (by norm_num))⟫;
  pzr ← pzv + len; *pzr ← pzv; t ← pzr + one; *t ← pz; frontier ← t + one ]

/-- The instruction bound. -/
def time (m : ℕ) : ℕ := 5 * m + 40

/-- **The constants on the word RAM**, within `5 m + 40` instructions and `m + 10` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {m F : ℕ} (hf : x.regs frontier = F)
    (hlen : x.regs len = m) (hfit : Fits w (F + m + 10)) :
    ∃ y, ExecWithin w program x y (time m) ∧
      y.regs pz = F ∧ y.regs p1 = F + 2 ∧ y.regs pm1 = F + 5 ∧ y.regs pzv = F + 8 ∧
      y.regs pzr = F + 8 + m ∧ y.regs frontier = F + m + 10 ∧
      IntAt w y.mem F 0 (F + m + 10) ∧ IntAt w y.mem (F + 2) 1 (F + m + 10) ∧
      IntAt w y.mem (F + 5) (-1) (F + m + 10) ∧
      PVecAt w y.mem (F + 8) (0 : Fin m → ℤ) (F + m + 10) ∧
      VNAt w y.mem (F + 8 + m) (0 : Fin m → ℤ) (F + m + 10) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs len = m := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf9 : Fits w (F + 9) := hfit.of_le (by omega)
  have hf8 : Fits w (F + 8 + m) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs fDst = F + 8 ∧ x₁.regs fLen = m ∧ x₁.regs fVal = F ∧ x₁.regs len = m ∧
      x₁.regs one = 1 ∧ x₁.regs pz = F ∧ x₁.regs p1 = F + 2 ∧ x₁.regs pm1 = F + 5 ∧
      x₁.regs pzv = F + 8 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hf, hlen]
  obtain ⟨k₁d, k₁l, k₁v, k₁len, k₁one, k₁z, k₁p1, k₁m1, k₁zv⟩ := k₁
  have hcells : x₁.mem F = 0 ∧ x₁.mem (F + 1) = 0 ∧ x₁.mem (F + 2) = 0 ∧ x₁.mem (F + 3) = 1 ∧
      x₁.mem (F + 4) = 1 ∧ x₁.mem (F + 5) = 1 ∧ x₁.mem (F + 6) = 1 ∧ x₁.mem (F + 7) = 1 ∧
      ∀ a < F, x₁.mem a = x.mem a := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩ <;> wram_simp [hf]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, cm⟩ := hcells
  wram_call (LLLFillW.exec_rename (natBank (k := 80) (n := 90) (by norm_num))
    (natBank_injective _) hw x₁ (D := F + 8) (N := m) (V := F) k₁d k₁l k₁v hf8)
    with y₁ ⟨hc₁, ho₁, hr₁⟩
  have g₁ : ∀ q : Fin 90, 80 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hr₁ q (natBank_ne _ hq)
  have k₂ : y₁.regs len = m ∧ y₁.regs one = 1 ∧ y₁.regs pz = F ∧ y₁.regs p1 = F + 2 ∧
      y₁.regs pm1 = F + 5 ∧ y₁.regs pzv = F + 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rwa [g₁ _ (by decide)]
  obtain ⟨k₂len, k₂one, k₂z, k₂p1, k₂m1, k₂zv⟩ := k₂
  have hmy : ∀ a, (a < F + 8 ∨ F + 8 + m ≤ a) → y₁.mem a = x₁.mem a := fun a ha =>
    ho₁ a (by omega)
  wram_exec [k₂zv, k₂len, k₂z, k₂one]
  have hmem : ∀ a, a ≠ F + 8 + m → a ≠ F + 8 + m + 1 →
      (Function.update (Function.update y₁.mem (F + 8 + m) (F + 8)) (F + 8 + m + 1) F) a =
        y₁.mem a := fun a h₁ h₂ => by
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  refine ⟨by unfold time LLLFillW.time; omega, by wram_simp [k₂z], by wram_simp [k₂p1],
    by wram_simp [k₂m1],
    by wram_simp [k₂zv], by wram_simp [k₂zv, k₂len], by wram_simp [k₂zv, k₂len]; omega,
    ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, by wram_simp [k₂len]⟩
  · wram_simp
    refine intAt_zero_cells ?_ ?_ (by omega)
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c0]
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c1]
  · wram_simp
    refine intAt_one_cells hw ?_ ?_ ?_ (by omega)
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c2]
    · rw [show F + 2 + 1 = F + 3 by ring, hmem _ (by omega) (by omega), hmy _ (by omega), c3]
    · rw [show F + 2 + 2 = F + 4 by ring, hmem _ (by omega) (by omega), hmy _ (by omega), c4]
  · wram_simp
    refine intAt_negOne_cells hw ?_ ?_ ?_ (by omega)
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c5]
    · rw [show F + 5 + 1 = F + 6 by ring, hmem _ (by omega) (by omega), hmy _ (by omega), c6]
    · rw [show F + 5 + 2 = F + 7 by ring, hmem _ (by omega) (by omega), hmy _ (by omega), c7]
  · wram_simp
    refine ⟨by omega, fun c => ?_⟩
    rw [hmem _ (by have := c.2; omega) (by have := c.2; omega), hc₁ c c.2]
    refine intAt_zero_cells ?_ ?_ (by omega)
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c0]
    · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c1]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      refine ⟨by omega, fun c => ?_⟩
      rw [hmem _ (by have := c.2; omega) (by have := c.2; omega), hc₁ c c.2]
      refine intAt_zero_cells ?_ ?_ (by omega)
      · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c0]
      · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c1]
    · rw [Function.update_self]
      have : (0 : Fin m → ℤ) ⬝ᵥ (0 : Fin m → ℤ) = 0 := by simp
      rw [this]
      refine intAt_zero_cells ?_ ?_ (by omega)
      · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c0]
      · rw [hmem _ (by omega) (by omega), hmy _ (by omega), c1]
  · wram_simp
    rw [hmy _ (by omega), cm a ha]

/-- `ConstsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 90 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {m F : ℕ} (hf : x.regs (g frontier) = F) (hlen : x.regs (g len) = m)
    (hfit : Fits w (F + m + 10)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m) ∧
      y.regs (g pz) = F ∧ y.regs (g p1) = F + 2 ∧ y.regs (g pm1) = F + 5 ∧
      y.regs (g pzv) = F + 8 ∧ y.regs (g pzr) = F + 8 + m ∧
      y.regs (g frontier) = F + m + 10 ∧
      IntAt w y.mem F 0 (F + m + 10) ∧ IntAt w y.mem (F + 2) 1 (F + m + 10) ∧
      IntAt w y.mem (F + 5) (-1) (F + m + 10) ∧
      PVecAt w y.mem (F + 8) (0 : Fin m → ℤ) (F + m + 10) ∧
      VNAt w y.mem (F + 8 + m) (0 : Fin m → ℤ) (F + m + 10) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g len) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hlen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

end ConstsW

end ShortestVectorLIP.WordRAM.MV13W
