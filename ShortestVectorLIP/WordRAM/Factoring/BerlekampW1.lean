import ShortestVectorLIP.WordRAM.Factoring.PolyW1
import ShortestVectorLIP.Factoring.Berlekamp

/-!
# Berlekamp's algorithm on the word RAM, I: Level-F facts, tables, the functional `φ_j`

Berlekamp's algorithm `berlekamp p f` of `Factoring/Berlekamp.lean` is the second step of the
factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3]. This file starts its word-RAM
implementation, on the residue lists of `WordRAM/Factoring/PolyW1.lean` (one word per residue,
`p < radix w`).

## Level-F facts

* The elimination step `berlekampKerStep φ B` by index: with the pivot `kerPivot φ B` (the first
  vector with `φ ≠ 0`), the entries before the pivot are kept and every later entry `c` becomes
  `c − (φ c / φ b) b` (`kerStep_getD_of_lt`, `kerStep_getD_of_ge`, `length_kerStep`).
* `kernelLoop_succ`, `unitVecs_getD`, the partial sums `phiAcc` of `berlekampPhi`.
* Residue arithmetic: `val_sub_eq`, `val_neg_eq`.

## Tables

The programs building a list of residue lists (`ResListListAt`) write a table at the frontier
(the length cell, then one pointer cell per entry) and the entries above it, or reuse entries of
their input below it. `TablePrefix m R N L cnt F` says that the first `cnt` pointer cells of a
table at `R` with room for `N` entries point to the residue lists `L[k]`, each lying outside the
table; `TablePrefix.push` adds an entry, `TablePrefix.toResListListAt` closes the table.

## The functional `φ_j`

`BerlekampPhiW.program` computes `berlekampPhi Q j c`, the `j`-th coordinate of
`Σ_i c_i Q_i − c`, for the rows `Q` (a `ResListListAt`), an index `j` and a residue view `c`, in
`26 |Q| + 17` instructions, without writing memory. Entries outside a list are read at a clamped
address and multiplied by the indicator `0` of their absence.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

/-! ### Level-F facts -/

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- The pivot of an elimination step against `φ`: the index of the first vector `b` of `B` with
`φ b ≠ 0`, or `B.length` if there is none. -/
def kerPivot (φ : List K → K) : List (List K) → ℕ
  | [] => 0
  | b :: B => if φ b = 0 then kerPivot φ B + 1 else 0

/-- The pivot is at most the length. -/
theorem kerPivot_le (φ : List K → K) (B : List (List K)) : kerPivot φ B ≤ B.length := by
  induction B with
  | nil => simp [kerPivot]
  | cons b B ih =>
    rw [kerPivot]
    split_ifs
    · simp only [List.length_cons]
      omega
    · exact Nat.zero_le _

/-- The vectors before the pivot are in the kernel of `φ`. -/
theorem phi_eq_zero_of_lt_kerPivot (φ : List K → K) (B : List (List K)) {k : ℕ}
    (hk : k < kerPivot φ B) : φ (B.getD k []) = 0 := by
  induction B generalizing k with
  | nil => simp [kerPivot] at hk
  | cons b B ih =>
    rw [kerPivot] at hk
    split_ifs at hk with hb
    · cases k with
      | zero => exact hb
      | succ k =>
        rw [List.getD_cons_succ]
        exact ih (by omega)
    · omega

/-- The pivot is not in the kernel of `φ`. -/
theorem phi_kerPivot_ne_zero (φ : List K → K) (B : List (List K))
    (h : kerPivot φ B < B.length) : φ (B.getD (kerPivot φ B) []) ≠ 0 := by
  induction B with
  | nil => simp at h
  | cons b B ih =>
    by_cases hb : φ b = 0
    · have e : kerPivot φ (b :: B) = kerPivot φ B + 1 := by rw [kerPivot, ite_eq_left hb]
      rw [e, List.getD_cons_succ]
      rw [e, List.length_cons] at h
      exact ih (by omega)
    · have e : kerPivot φ (b :: B) = 0 := by rw [kerPivot, ite_eq_right hb]
      rw [e, List.getD_cons_zero]
      exact hb

/-- The length of an elimination step: one less if there is a pivot. -/
theorem length_kerStep (φ : List K → K) (B : List (List K)) :
    (berlekampKerStep φ B).length =
      if kerPivot φ B < B.length then B.length - 1 else B.length := by
  induction B with
  | nil => simp [berlekampKerStep, kerPivot]
  | cons b B ih =>
    by_cases hb : φ b = 0
    · rw [berlekampKerStep, ite_eq_left hb, kerPivot, ite_eq_left hb, List.length_cons,
        List.length_cons, ih]
      split_ifs with h1 h2 h2 <;> omega
    · rw [berlekampKerStep, ite_eq_right hb, kerPivot, ite_eq_right hb, List.length_map,
        List.length_cons, ite_eq_left (Nat.succ_pos _)]
      rfl

/-- **The entries before the pivot are kept.** -/
theorem kerStep_getD_of_lt (φ : List K → K) (B : List (List K)) {k : ℕ}
    (hk : k < kerPivot φ B) : (berlekampKerStep φ B).getD k [] = B.getD k [] := by
  induction B generalizing k with
  | nil => simp [kerPivot] at hk
  | cons b B ih =>
    by_cases hb : φ b = 0
    · rw [kerPivot, ite_eq_left hb] at hk
      rw [berlekampKerStep, ite_eq_left hb]
      cases k with
      | zero => rfl
      | succ k =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih (by omega)
    · rw [kerPivot, ite_eq_right hb] at hk
      omega

/-- **The entries after the pivot `b`**: the entry `k ≥ kerPivot φ B` of the step is
`c − (φ c / φ b) b` for `c = B[k + 1]`. -/
theorem kerStep_getD_of_ge (φ : List K → K) (B : List (List K)) {k : ℕ}
    (hk : kerPivot φ B ≤ k) (hkB : k + 1 < B.length) :
    (berlekampKerStep φ B).getD k [] =
      sub (B.getD (k + 1) []) (smul (φ (B.getD (k + 1) []) / φ (B.getD (kerPivot φ B) []))
        (B.getD (kerPivot φ B) [])) := by
  induction B generalizing k with
  | nil => simp at hkB
  | cons b B ih =>
    by_cases hb : φ b = 0
    · have e : kerPivot φ (b :: B) = kerPivot φ B + 1 := by rw [kerPivot, ite_eq_left hb]
      rw [e] at hk ⊢
      rw [berlekampKerStep, ite_eq_left hb]
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      rw [List.length_cons] at hkB
      exact ih (by omega) (by omega)
    · have e : kerPivot φ (b :: B) = 0 := by rw [kerPivot, ite_eq_right hb]
      rw [e, List.getD_cons_zero, List.getD_cons_succ, berlekampKerStep, ite_eq_right hb]
      rw [List.length_cons] at hkB
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]

/-- An elimination step after `m` steps of the loop. -/
theorem kernelLoop_succ (Φ : ℕ → List K → K) (m : ℕ) (B : List (List K)) :
    berlekampKernelLoop Φ (m + 1) B = berlekampKerStep (Φ m) (berlekampKernelLoop Φ m B) := by
  unfold berlekampKernelLoop
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- No elimination step. -/
theorem kernelLoop_zero (Φ : ℕ → List K → K) (B : List (List K)) :
    berlekampKernelLoop Φ 0 B = B := rfl

omit [DecidableEq K] in
/-- The number of unit vectors. -/
theorem length_unitVecs (n : ℕ) : (berlekampUnitVecs n : List (List K)).length = n := by
  simp [berlekampUnitVecs]

omit [DecidableEq K] in
/-- The unit vectors by index: `X^i`. -/
theorem unitVecs_getD {n i : ℕ} (hi : i < n) :
    (berlekampUnitVecs n : List (List K)).getD i [] = shift i [1] := by
  have h : i < ((List.range n).map fun i => (shift i [1] : List K)).length := by
    rw [List.length_map, List.length_range]
    exact hi
  rw [berlekampUnitVecs, List.getD_eq_getElem _ _ h, List.getElem_map, List.getElem_range]

/-- The partial sums `Σ_{i < n} c_i (Q_i)_j` of the functional `berlekampPhi Q j`. -/
def phiAcc (Q : List (List K)) (j : ℕ) (c : List K) (n : ℕ) : K :=
  ((List.range n).map fun i => c.getD i 0 * (Q.getD i []).getD j 0).sum

omit [DecidableEq K] in
/-- The empty partial sum. -/
theorem phiAcc_zero (Q : List (List K)) (j : ℕ) (c : List K) : phiAcc Q j c 0 = 0 := rfl

omit [DecidableEq K] in
/-- One more term of the partial sum. -/
theorem phiAcc_succ (Q : List (List K)) (j : ℕ) (c : List K) (n : ℕ) :
    phiAcc Q j c (n + 1) = phiAcc Q j c n + c.getD n 0 * (Q.getD n []).getD j 0 := by
  rw [phiAcc, phiAcc, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

omit [DecidableEq K] in
/-- The functional is the full partial sum minus `c_j`. -/
theorem phi_eq_phiAcc (Q : List (List K)) (j : ℕ) (c : List K) :
    berlekampPhi Q j c = phiAcc Q j c Q.length - c.getD j 0 := rfl

end Field

/-! ### Residue arithmetic -/

/-- The representative of a difference: `(x − y).val = (x.val + (p − y.val)) mod p`. -/
theorem val_sub_eq {p : ℕ} [NeZero p] (x y : ZMod p) :
    (x - y).val = (x.val + (p - y.val)) % p := by
  have hy := (ZMod.val_lt y).le
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]
  ring

/-- For a prime `p < radix w`, twice `p` fits a word. -/
theorem fits_two_mul_of_lt_radix {w p : ℕ} [Fact p.Prime] (hp : p < radix w) : Fits w (2 * p) := by
  have h2 := (Fact.out : p.Prime).two_le
  have h3 := radix_sq_le w
  have h4 : p * p < radix w * radix w := Nat.mul_self_lt_mul_self hp
  unfold Fits
  nlinarith

/-- The representative of a negation: `(−x).val = (p − x.val) mod p`. -/
theorem val_neg_eq {p : ℕ} [NeZero p] (x : ZMod p) : (-x).val = (p - x.val) % p := by
  have := val_sub_eq (0 : ZMod p) x
  rwa [zero_sub, ZMod.val_zero, zero_add] at this

/-! ### Residue lists and tables in memory -/

section Tables

variable {p : ℕ}

/-- A prefix of a residue view is a residue view. -/
theorem resView_take {m : ℕ → ℕ} {q f : ℕ} {l : List (ZMod p)} (h : ResView m q l f) (n : ℕ) :
    ResView m q (l.take n) f := by
  refine ⟨by rw [List.length_take]; have := h.1; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  rw [h.2 i (by omega), PolyW.getD_take, ite_eq_left (by omega)]

/-- The empty list is a residue view at any address below the bound. -/
theorem resView_nil {m : ℕ → ℕ} {q f : ℕ} (h : q < f) : ResView m q ([] : List (ZMod p)) f :=
  ⟨by simpa using h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A write outside the cells of a residue list keeps it. -/
theorem resListAt_update {m : ℕ → ℕ} {q f a v : ℕ} {l : List (ZMod p)} (h : ResListAt m q l f)
    (ha : a < q ∨ q + l.length < a) : ResListAt (Function.update m a v) q l f := by
  refine ⟨h.1, ?_, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega), h.2.1]
  · rw [Function.update_of_ne (by omega), h.2.2 i hi]

/-- The first `cnt` pointer cells of a table at `R` with room for `N` entries: the cell
`R + 1 + k` points to the residue list `L[k]` (below `F`), which lies outside the table cells
`R, …, R + N`; the table itself lies below `F`. -/
def TablePrefix (m : ℕ → ℕ) (R N : ℕ) (L : List (List (ZMod p))) (cnt F : ℕ) : Prop :=
  cnt ≤ L.length ∧ cnt ≤ N ∧ R + N < F ∧
    ∀ k < cnt, (m (R + 1 + k) + (L.getD k []).length < R ∨ R + N + 1 ≤ m (R + 1 + k)) ∧
      ResListAt m (m (R + 1 + k)) (L.getD k []) F

/-- An empty table. -/
theorem TablePrefix.empty {m : ℕ → ℕ} {R N F : ℕ} (L : List (List (ZMod p))) (h : R + N < F) :
    TablePrefix m R N L 0 F :=
  ⟨Nat.zero_le _, Nat.zero_le _, h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- **Frame.** A table below `F` stays valid when memory below `F` is unchanged. -/
theorem TablePrefix.mono_mem {m m' : ℕ → ℕ} {R N cnt F : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) (hm : ∀ a < F, m' a = m a) : TablePrefix m' R N L cnt F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun k hk => ?_⟩
  rw [hm (R + 1 + k) (by omega)]
  exact ⟨(h4 k hk).1, (h4 k hk).2.mono_mem hm⟩

/-- Raising the bound keeps a table valid. -/
theorem TablePrefix.mono {m : ℕ → ℕ} {R N cnt F F' : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) (hF : F ≤ F') : TablePrefix m R N L cnt F' :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, fun k hk => ⟨(h.2.2.2 k hk).1, (h.2.2.2 k hk).2.mono hF⟩⟩

/-- **Adding an entry**: writing a pointer `P` to the residue list `L[cnt]`, lying outside the
table, into the next pointer cell. -/
theorem TablePrefix.push {m : ℕ → ℕ} {R N cnt F P : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) (hcnt : cnt < L.length) (hN : cnt < N)
    (hout : P + (L.getD cnt []).length < R ∨ R + N + 1 ≤ P)
    (hl : ResListAt m P (L.getD cnt []) F) :
    TablePrefix (Function.update m (R + 1 + cnt) P) R N L (cnt + 1) F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, by omega, h3, fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [Function.update_of_ne (by omega)]
    refine ⟨(h4 k hk).1, resListAt_update (h4 k hk).2 ?_⟩
    rcases (h4 k hk).1 with h5 | h5 <;> omega
  · rw [Function.update_self]
    exact ⟨hout, resListAt_update hl (by omega)⟩

/-- Writing the length cell keeps a table. -/
theorem TablePrefix.update_len {m : ℕ → ℕ} {R N cnt F v : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L cnt F) : TablePrefix (Function.update m R v) R N L cnt F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun k hk => ?_⟩
  rw [Function.update_of_ne (by omega)]
  refine ⟨(h4 k hk).1, resListAt_update (h4 k hk).2 ?_⟩
  rcases (h4 k hk).1 with h5 | h5 <;> omega

/-- **Closing a table**: all entries written and the length in the length cell. -/
theorem TablePrefix.toResListListAt {m : ℕ → ℕ} {R N F : ℕ} {L : List (List (ZMod p))}
    (h : TablePrefix m R N L L.length F) (hlen : m R = L.length) : ResListListAt m R L F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by omega, hlen, fun i hi => ?_⟩
  have := (h4 i hi).2
  rwa [List.getD_eq_getElem _ _ hi] at this

/-- The entries of a list of residue lists, by `getD`. -/
theorem resListListAt_getD {m : ℕ → ℕ} {q f : ℕ} {L : List (List (ZMod p))}
    (h : ResListListAt m q L f) {i : ℕ} (hi : i < L.length) :
    ResListAt m (m (q + 1 + i)) (L.getD i []) f := by
  rw [List.getD_eq_getElem _ _ hi]
  exact h.2.2 i hi

end Tables

end BerlekampW

/-! ### The functional `φ_j` -/

namespace BerlekampPhiW

/-- Input: the rows `Q` (a list of residue lists; preserved). -/
abbrev pq : Fin 16 := 0
/-- Input: the index `j` (preserved). -/
abbrev jj : Fin 16 := 1
/-- Input: the vector `c` (a view; preserved). -/
abbrev pc : Fin 16 := 2
/-- Input: the length of `c` (preserved). -/
abbrev lc : Fin 16 := 3
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 16 := 4
/-- Output: the representative of `berlekampPhi Q j c`. -/
abbrev out : Fin 16 := 5
/-- Constant one. -/
abbrev one : Fin 16 := 6
/-- The number of rows. -/
abbrev nq : Fin 16 := 7
/-- The loop index `i`. -/
abbrev ii : Fin 16 := 8
/-- The entry `c_i`. -/
abbrev u : Fin 16 := 9
/-- The entry `(Q_i)_j`, then the product. -/
abbrev v : Fin 16 := 10
/-- Scratch: indicators. -/
abbrev s : Fin 16 := 11
/-- Scratch: clamped offsets. -/
abbrev t : Fin 16 := 12
/-- Address scratch. -/
abbrev addr : Fin 16 := 13
/-- The pointer to the row `Q_i`. -/
abbrev ptr : Fin 16 := 14
/-- The length of the row `Q_i`. -/
abbrev lr : Fin 16 := 15

/-- One term: `out ← (out + c_i (Q_i)_j) mod p`, with entries outside a list read at a clamped
address and multiplied by the indicator `0`. -/
def body : Code .standard 16 := ram[
  s ← lc - ii; s ← one - s; s ← one - s;
  t ← ii * s; addr ← pc + t; addr ← addr + one; u ← *addr; u ← u * s;
  addr ← pq + ii; addr ← addr + one; ptr ← *addr; lr ← *ptr;
  s ← lr - jj; s ← one - s; s ← one - s;
  t ← jj * s; addr ← ptr + t; addr ← addr + one; v ← *addr; v ← v * s;
  v ← u * v; out ← out + v; out ← out % pp;
  ii ← ii + one ]

/-- **The functional** `φ_j(c) = Σ_i c_i (Q_i)_j − c_j` modulo `p`. -/
def program : Code .standard 16 := ram[
  one ← #1; out ← #0; nq ← *pq; ii ← #0;
  while ii < nq do [ ⟪body⟫ ];
  s ← lc - jj; s ← one - s; s ← one - s;
  t ← jj * s; addr ← pc + t; addr ← addr + one; u ← *addr; u ← u * s;
  u ← pp - u; out ← out + u; out ← out % pp ]

/-- The instruction bound for `N` rows. -/
def time (N : ℕ) : ℕ := 26 * N + 17

/-- Reading entry `i` of a view at the clamped address `A + i [i < |l|] + 1`, times the indicator
`[i < |l|]`. -/
theorem read_clamped {p : ℕ} [NeZero p] {m : ℕ → ℕ} {A f : ℕ} {l : List (ZMod p)}
    (hl : ResView m A l f) (i : ℕ) :
    m (A + i * (1 - (1 - (l.length - i))) + 1) * (1 - (1 - (l.length - i))) =
      (l.getD i 0).val := by
  by_cases hi : i < l.length
  · rw [show 1 - (1 - (l.length - i)) = 1 by omega, mul_one, mul_one,
      show A + i + 1 = A + 1 + i by omega, hl.2 i hi]
  · rw [show 1 - (1 - (l.length - i)) = 0 by omega, mul_zero, List.getD_eq_default _ _ (by omega)]
    simp

/-- The clamped offset stays within the list. -/
theorem clamp_le (L i : ℕ) : i * (1 - (1 - (L - i))) ≤ L := by
  by_cases hi : i < L
  · rw [show 1 - (1 - (L - i)) = 1 by omega, mul_one]
    omega
  · rw [show 1 - (1 - (L - i)) = 0 by omega, mul_zero]
    exact Nat.zero_le _

/-- The loop invariant after `n` terms. -/
def Inv {p : ℕ} [Fact p.Prime] (A C : ℕ) (M : ℕ → ℕ) (Q : List (List (ZMod p))) (j : ℕ) (c : List (ZMod p))
    (n : ℕ) (y : Data 16) : Prop :=
  y.regs pq = A ∧ y.regs jj = j ∧ y.regs pc = C ∧ y.regs lc = c.length ∧ y.regs pp = p ∧
    y.regs one = 1 ∧ y.regs nq = Q.length ∧ y.regs out = (BerlekampW.phiAcc Q j c n).val ∧
    y.mem = M

/-- **One term** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {A C f j : ℕ} {M : ℕ → ℕ}
    {Q : List (List (ZMod p))} {c : List (ZMod p)} (hQ : ResListListAt M A Q f)
    (hc : ResView M C c f) (hfit : Fits w f) (y : Data 16)
    (hy : Inv A C M Q j c (y.regs ii) y) (hn : y.regs ii < Q.length) :
    ∃ z, ExecWithin w body y z 24 ∧ Inv A C M Q j c (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hpq, hjj, hpc, hlc, hpp, hone, hnq, hout, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hout ⊢
  have hpv : 0 < p := NeZero.pos p
  have hQf := hQ.1
  have hCf := hc.1
  obtain ⟨P, hP⟩ : ∃ P, M (A + n + 1) = P := ⟨_, rfl⟩
  have hrow : ResListAt M P (Q.getD n []) f := by
    have := BerlekampW.resListListAt_getD hQ hn
    rwa [show A + 1 + n = A + n + 1 by omega, hP] at this
  have hPf := hrow.1
  have hlr : M P = (Q.getD n []).length := hrow.2.1
  have hu := read_clamped hc n
  have hv := read_clamped hrow.toView j
  have hc1 := clamp_le c.length n
  have hc2 := clamp_le (Q.getD n []).length j
  rw [← hM] at hP hlr hu hv
  have hfu : Fits w ((c.getD n 0).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfv : Fits w (((Q.getD n []).getD j 0).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfuv : Fits w ((c.getD n 0).val * ((Q.getD n []).getD j 0).val) :=
    fits_mul_of_lt_radix hp (ZMod.val_lt _) (ZMod.val_lt _)
  have hfsum : Fits w ((BerlekampW.phiAcc Q j c n).val +
      (c.getD n 0).val * ((Q.getD n []).getD j 0).val) :=
    fits_add_mul_of_lt_radix hp (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)
  have hstep : ((BerlekampW.phiAcc Q j c n).val +
      (c.getD n 0).val * ((Q.getD n []).getD j 0).val) % p =
      (BerlekampW.phiAcc Q j c (n + 1)).val := by
    rw [BerlekampW.phiAcc_succ, val_add_mul]
  have hfmod : Fits w ((BerlekampW.phiAcc Q j c (n + 1)).val) :=
    fits_of_lt_radix hp (ZMod.val_lt _)
  unfold body
  wram_exec [hpq, hjj, hpc, hlc, hpp, hone, hout, hnv, hP, hlr, hu, hv, hstep]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpq, hjj, hpc, hlc, hpp, hone, hnq, hstep, hM]

/-- **The functional `φ_j` on the word RAM.** For rows `Q` at `pq` (a `ResListListAt`), a view
of `c` at `pc` with its length in `lc`, all below `f` (`f` fitting a word), an index `j` in `jj`
and the modulus `p < radix w` in `pp`, the program leaves the representative of
`berlekampPhi Q j c` in `out`, within `time |Q| = 26 |Q| + 17` instructions, without writing
memory. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 16)
    {Q : List (List (ZMod p))} {c : List (ZMod p)} {j f : ℕ}
    (hQ : ResListListAt x.mem (x.regs pq) Q f) (hj : x.regs jj = j)
    (hc : ResView x.mem (x.regs pc) c f) (hlc : x.regs lc = c.length) (hpp : x.regs pp = p)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time Q.length) ∧
      y.regs out = (berlekampPhi Q j c).val ∧ y.mem = x.mem ∧ y.regs pq = x.regs pq ∧
      y.regs jj = j ∧ y.regs pc = x.regs pc ∧ y.regs lc = c.length ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨A, hA⟩ : ∃ A, x.regs pq = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, x.regs pc = C := ⟨_, rfl⟩
  rw [hA] at hQ ⊢
  rw [hC] at hc ⊢
  have hpv : 0 < p := NeZero.pos p
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hQf := hQ.1
  have hCf := hc.1
  have hnq : x.mem A = Q.length := hQ.2.1
  have hval0 : (0 : ZMod p).val = 0 := ZMod.val_zero
  unfold program
  wram_exec [hA, hC, hnq]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A C x.mem Q j c (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hC, hj, hlc, hpp, hnq]
    rw [BerlekampW.phiAcc_zero, ZMod.val_zero]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nq) (N := Q.length)
    (T := 24) (body := body) (fun n y => Inv A C x.mem Q j c n y)
    (fun y hy => hy.2.2.2.2.2.2.1) (fun y hy hn => body_step hp hQ hc hfit y hy hn)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpq', hjj', hpc', hlc', hpp', hone', -, hout', hM'⟩ := hyI
  have hu := read_clamped hc j
  have hc1 := clamp_le c.length j
  rw [← hM'] at hu
  have hfu : Fits w ((c.getD j 0).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfin : ((BerlekampW.phiAcc Q j c Q.length).val + (p - (c.getD j 0).val)) % p =
      (berlekampPhi Q j c).val := by
    rw [BerlekampW.phi_eq_phiAcc, BerlekampW.val_sub_eq]
  have hfs : Fits w ((BerlekampW.phiAcc Q j c Q.length).val + (p - (c.getD j 0).val)) :=
    (BerlekampW.fits_two_mul_of_lt_radix hp).of_le
      (by have := ZMod.val_lt (BerlekampW.phiAcc Q j c Q.length); omega)
  have hfr : Fits w ((berlekampPhi Q j c).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  wram_exec [hpq', hjj', hpc', hlc', hpp', hone', hout', hu, hfin]
  refine ⟨by unfold time; omega, by wram_simp [hfin], by wram_simp [hM'], by wram_simp [hpq'],
    by wram_simp [hjj'], by wram_simp [hpc'], by wram_simp [hlc'], by wram_simp [hpp']⟩

/-- `BerlekampPhiW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 16 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {Q : List (List (ZMod p))} {c : List (ZMod p)} {j f : ℕ}
    (hQ : ResListListAt x.mem (x.regs (g pq)) Q f) (hj : x.regs (g jj) = j)
    (hc : ResView x.mem (x.regs (g pc)) c f) (hlc : x.regs (g lc) = c.length)
    (hpp : x.regs (g pp) = p) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time Q.length) ∧
      y.regs (g out) = (berlekampPhi Q j c).val ∧ y.mem = x.mem ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g jj) = j ∧ y.regs (g pc) = x.regs (g pc) ∧
      y.regs (g lc) = c.length ∧ y.regs (g pp) = p ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hQ hj hc hlc hpp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BerlekampPhiW

/-! ### The monic associate -/

namespace BerlekampMonicW

/-- `TrimRes` input: the list (bank register `TrimRes.pa`). -/
abbrev tPa : Fin 26 := 0
/-- `TrimRes` input: the length (bank register `TrimRes.la`). -/
abbrev tLa : Fin 26 := 1
/-- `TrimRes` output: the trimmed length (bank register `TrimRes.tl`). -/
abbrev tTl : Fin 26 := 2
/-- `TrimRes` output: the leading coefficient (bank register `TrimRes.ld`). -/
abbrev tLd : Fin 26 := 3
/-- `InvRes` input: the residue (bank register `InvRes.cc`). -/
abbrev iCc : Fin 26 := 0
/-- `InvRes` input: the prime (bank register `InvRes.pp`). -/
abbrev iPp : Fin 26 := 1
/-- `InvRes` output: the inverse (bank register `InvRes.ri`). -/
abbrev iRi : Fin 26 := 2
/-- `AxpyRes` input `a` (bank register `AxpyRes.pa`). -/
abbrev aPa : Fin 26 := 0
/-- `AxpyRes` input `b` (bank register `AxpyRes.pb`). -/
abbrev aPb : Fin 26 := 1
/-- `AxpyRes` input `c` (bank register `AxpyRes.cc`). -/
abbrev aCc : Fin 26 := 2
/-- `AxpyRes` input `k` (bank register `AxpyRes.kk`). -/
abbrev aKk : Fin 26 := 3
/-- `AxpyRes` input `p` (bank register `AxpyRes.pp`). -/
abbrev aPp : Fin 26 := 4
/-- `AxpyRes` frontier (bank register `AxpyRes.frontier`). -/
abbrev aFrontier : Fin 26 := 5
/-- `AxpyRes` output (bank register `AxpyRes.res`). -/
abbrev aRes : Fin 26 := 6
/-- `AxpyRes` input `|a|` (bank register `AxpyRes.la`). -/
abbrev aLa : Fin 26 := 8
/-- `AxpyRes` input `|b|` (bank register `AxpyRes.lb`). -/
abbrev aLb : Fin 26 := 9
/-- Input: the list `f` (a view; preserved). -/
abbrev pf : Fin 26 := 18
/-- Input: the length of `f` (preserved). -/
abbrev lf : Fin 26 := 19
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 26 := 20
/-- The frontier. -/
abbrev frontier : Fin 26 := 21
/-- Output: the address of the monic associate. -/
abbrev res : Fin 26 := 22
/-- Constant zero. -/
abbrev zero : Fin 26 := 23
/-- The trimmed length of `f`. -/
abbrev tl : Fin 26 := 24
/-- The leading coefficient of `f`, then its inverse. -/
abbrev ri : Fin 26 := 25

/-- **The monic associate** `(lead f)⁻¹ · trim f`: the trimmed length and the leading coefficient
(`TrimRes`), the inverse (`InvRes`), and the scalar multiple of the prefix `f.take tl` written at
the frontier (`AxpyRes` with `a = []`, `k = 0`). -/
def program : Code .standard 26 := ram[
  zero ← #0;
  tPa ← pf; tLa ← lf; ⟪TrimRes.program.rename (natBank (by norm_num))⟫;
  tl ← tTl; ri ← tLd;
  iCc ← ri; iPp ← pp; ⟪InvRes.program.rename (natBank (by norm_num))⟫;
  ri ← iRi;
  aPa ← pf; aLa ← zero; aPb ← pf; aLb ← tl; aCc ← ri; aKk ← zero; aPp ← pp;
  aFrontier ← frontier;
  ⟪AxpyRes.program.rename (natBank (by norm_num))⟫;
  res ← aRes; frontier ← aFrontier ]

/-- The instruction bound for a list of length `L` and the prime `p`. -/
def time (L p : ℕ) : ℕ := 41 * L + 5 * p + 52

/-- The monic associate as a linear operation: `axpyL [] (lead f)⁻¹ (f.take |trim f|) 0`. -/
theorem berlekampMonic_eq_axpyL {p : ℕ} [Fact p.Prime] (l : List (ZMod p)) :
    berlekampMonic l = PolyW.axpyL [] (lead l)⁻¹ (l.take (trim l).length) 0 := by
  rw [berlekampMonic, ← PolyW.trim_eq_take, PolyW.smul_eq_axpyL]

/-- The length of the monic associate is the trimmed length. -/
theorem length_berlekampMonic' {p : ℕ} [Fact p.Prime] (l : List (ZMod p)) :
    (berlekampMonic l).length = (trim l).length := by
  rw [berlekampMonic, length_smul]

/-- **The monic associate on the word RAM.** For a view of `f` at `pf` below the frontier `f₀`,
with its length in `lf`, and a prime `p < radix w` in `pp`, the program writes
`berlekampMonic f = (lead f)⁻¹ · trim f` at `f₀`, leaves `f₀` in `res` and sets the frontier to
`f₀ + |berlekampMonic f| + 1 ≤ f₀ + |f| + 1`, within `time |f| p = 41 |f| + 5 p + 52`
instructions. Memory below `f₀` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 26) {l : List (ZMod p)}
    {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hl : ResView x.mem (x.regs pf) l f) (hlf : x.regs lf = l.length)
    (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w program x y (time l.length p) ∧ y.regs res = f ∧
      ResListAt y.mem f (berlekampMonic l) (y.regs frontier) ∧
      y.regs frontier = f + (berlekampMonic l).length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs lf = l.length ∧
      y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨P, hP⟩ : ∃ P, x.regs pf = P := ⟨_, rfl⟩
  rw [hP] at hl ⊢
  have hPf := hl.1
  have hTle : (trim l).length ≤ l.length := length_trim_le l
  have hML : (berlekampMonic l).length = (trim l).length := length_berlekampMonic' l
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  unfold program
  wram_exec [hP, hlf]
  refine WP.name fun y₁ hy₁ => ?_
  wram_call (TrimRes.exec hp (y₁.comap (natBank (k := 11) (n := 26) (by norm_num))) (l := l)
    (f := f)
    (by show ResView y₁.mem (y₁.regs tPa) l f; subst hy₁; wram_simp; exact hl)
    (by show y₁.regs tLa = l.length; subst hy₁; wram_simp [hlf])
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨htl₂, hld₂, -, hmem₂, -, -⟩, hout₂⟩
  replace htl₂ : y₂.regs tTl = (trim l).length := htl₂
  replace hld₂ : y₂.regs tLd = (lead l).val := hld₂
  have g₂ : ∀ q : Fin 26, 11 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pp = p ∧ y₂.regs pf = P ∧ y₂.regs lf = l.length ∧ y₂.regs frontier = f := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hpp, hP, hlf, hf])
  obtain ⟨k₂pp, k₂pf, k₂lf, k₂fr⟩ := k₂
  wram_exec [htl₂, hld₂, k₂pp]
  refine WP.name fun y₃ hy₃ => ?_
  wram_call (InvRes.exec hp (y₃.comap (natBank (k := 8) (n := 26) (by norm_num))) (c := lead l)
    (by show y₃.regs iCc = (lead l).val; subst hy₃; wram_simp [hld₂])
    (by show y₃.regs iPp = p; subst hy₃; wram_simp [k₂pp]))
    renamed (natBank_injective _) with y₄ ⟨⟨hri₄, hmem₄, -, -⟩, hout₄⟩
  replace hri₄ : y₄.regs iRi = ((lead l)⁻¹).val := hri₄
  have g₄ : ∀ q : Fin 26, 8 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : y₄.regs pp = p ∧ y₄.regs pf = P ∧ y₄.regs lf = l.length ∧ y₄.regs frontier = f ∧
      y₄.regs zero = 0 ∧ y₄.regs tl = (trim l).length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂pp, k₂pf, k₂lf, k₂fr, htl₂])
    rw [g₂ _ (by decide)]
    subst hy₁
    wram_simp
  obtain ⟨k₄pp, k₄pf, k₄lf, k₄fr, k₄zero, k₄tl⟩ := k₄
  have em₄ : y₄.mem = x.mem := by
    rw [hmem₄]; subst hy₃; simp only [Data.set_mem]; rw [hmem₂]; subst hy₁; rfl
  wram_exec [hri₄, k₄pp, k₄pf, k₄zero, k₄tl, k₄fr]
  refine WP.name fun y₅ hy₅ => ?_
  have hAx := AxpyRes.exec hp (y₅.comap (natBank (k := 18) (n := 26) (by norm_num)))
    (a := []) (b := l.take (trim l).length) (c := (lead l)⁻¹) (k := 0) (f := f)
    (by show y₅.regs aFrontier = f; subst hy₅; wram_simp [k₄fr])
    (by show y₅.regs aPp = p; subst hy₅; wram_simp [k₄pp])
    (by show y₅.regs aCc = ((lead l)⁻¹).val; subst hy₅; wram_simp [hri₄])
    (by show y₅.regs aKk = 0; subst hy₅; wram_simp [k₄zero])
    (by show ResView y₅.mem (y₅.regs aPa) [] f; subst hy₅; wram_simp
        exact BerlekampW.resView_nil (by omega))
    (by show y₅.regs aLa = ([] : List (ZMod p)).length; subst hy₅; wram_simp [k₄zero]; rfl)
    (by show ResView y₅.mem (y₅.regs aPb) (l.take (trim l).length) f; subst hy₅; wram_simp
        rw [em₄]; exact BerlekampW.resView_take hl _)
    (by show y₅.regs aLb = (l.take (trim l).length).length; subst hy₅; wram_simp [k₄tl]
        rw [List.length_take, min_eq_left hTle])
    (by rw [← berlekampMonic_eq_axpyL, hML]; exact hfit.of_le (by omega))
  rw [← berlekampMonic_eq_axpyL] at hAx
  wram_call hAx renamed (natBank_injective _)
    with y₆ ⟨⟨hres₆, hlist₆, hfr₆, hmem₆, -, -, -, -, -, -, -⟩, hout₆⟩
  replace hres₆ : y₆.regs aRes = f := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs aFrontier = F := ⟨_, rfl⟩
  replace hlist₆ : ResListAt y₆.mem f (berlekampMonic l) F₆ := hF₆ ▸ hlist₆
  replace hfr₆ : F₆ = f + (berlekampMonic l).length + 1 := hF₆ ▸ hfr₆
  have g₆ : ∀ q : Fin 26, 18 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have k₆ : y₆.regs pp = p ∧ y₆.regs pf = P ∧ y₆.regs lf = l.length := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [g₆ _ (by decide)]; subst hy₅; wram_simp [k₄pp, k₄pf, k₄lf])
  obtain ⟨k₆pp, k₆pf, k₆lf⟩ := k₆
  have hm₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
    rw [hmem₆ a ha]; subst hy₅; simp only [Data.set_mem]; rw [em₄]
  wram_exec [hres₆, hF₆]
  refine ⟨?_, by wram_simp, by wram_simp; exact hlist₆, by wram_simp; exact hfr₆,
    fun a ha => by wram_simp; exact hm₆ a ha, by wram_simp [k₆pf], by wram_simp [k₆lf],
    by wram_simp [k₆pp]⟩
  have h1 : AxpyRes.time (berlekampMonic l).length ≤ 29 * l.length + 13 := by
    unfold AxpyRes.time; omega
  unfold TrimRes.time InvRes.time at *
  unfold time
  omega

/-- `BerlekampMonicW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 26 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpp : x.regs (g pp) = p) (hl : ResView x.mem (x.regs (g pf)) l f)
    (hlf : x.regs (g lf) = l.length) (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length p) ∧ y.regs (g res) = f ∧
      ResListAt y.mem f (berlekampMonic l) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + (berlekampMonic l).length + 1 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pf) = x.regs (g pf) ∧
      y.regs (g lf) = l.length ∧ y.regs (g pp) = p ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hpp hl hlf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BerlekampMonicW

end ShortestVectorLIP.WordRAM
