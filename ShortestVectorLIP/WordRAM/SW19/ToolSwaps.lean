import ShortestVectorLIP.WordRAM.SW19.ToolBasic

/-!
# [SW19] on the word RAM: transpositions with equal keys (M9, W1)

`Algorithm.SW19.swapsBy key` (`Algorithm/SW19/Toolkit.lean`) lists the transpositions `(a b)` of
`Fin N` with `key a = key b`, for `a` and then `b` in increasing order. They generate the
permutations preserving `key` (`mem_closureList_swapsBy_iff`); the toolkit uses them for
`liftLabel` (`Stab(S)`) and `liftRestr` (the pointwise stabilizer `Sym_{(B)}`). This file refines
`swapsBy` on the word RAM. It proves no numbered statement of [SW19] or of the paper.

## Level F

`SwapsW.row key a l` (the transpositions `(a b)` for the entries `b` of `l` with equal keys) and
`SwapsW.rows key a₀` (the rows of the points below `a₀`); `swapsBy_eq_rows`, `rows_succ`,
`row_take_succ`, and the counts `length_rows_le`, `length_row_le`.

## The program

`SwapsW` (16 registers; the registers `n, one, i, j, t, P, v, a` are those of `SymGensW` in
`WordRAM/Groups/CanonTransporter2.lean`, whose entry loop writes the transposition `swap i j`):
the keys are words in memory (`key a` at `pk + a`, compared as words; `hk`). The program reserves
the list node with `N²` pointer cells at the frontier, runs `i` and then `j` over `0, …, N - 1`, and
for equal keys writes `swap i j` (`N + 1` cells) and its pointer; at the end it writes the length.
`time N = N (N (11 N + 24) + 6) + 12`, `alloc N = 1 + N² + N² (N + 1)`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-- The first `a + 1` vertices: the first `a` vertices and then `a`. -/
theorem take_finRange_succ {N a : ℕ} (h : a < N) :
    (List.finRange N).take (a + 1) = (List.finRange N).take a ++ [⟨a, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact h),
    List.getElem_finRange]
  rfl

/-- All `N` vertices. -/
theorem take_finRange_self (N : ℕ) : (List.finRange N).take N = List.finRange N :=
  List.take_of_length_le (by rw [List.length_finRange])

namespace SwapsW

open Equiv

/-! ### Level F -/

section LevelF

variable {N : ℕ} {κ : Type*} [DecidableEq κ]

/-- The transpositions `(a b)` for the entries `b` of `l` with `key a = key b`. -/
def row (key : Fin N → κ) (a : Fin N) (l : List (Fin N)) : List (Perm (Fin N)) :=
  (l.filter fun b => decide (key a = key b)).map fun b => swap a b

/-- The rows of the vertices below `a₀`. -/
def rows (key : Fin N → κ) (a₀ : ℕ) : List (Perm (Fin N)) :=
  ((List.finRange N).take a₀).flatMap fun a => row key a (List.finRange N)

/-- `swapsBy` is the list of all rows. -/
theorem swapsBy_eq_rows (key : Fin N → κ) : swapsBy key = rows key N := by
  rw [rows, take_finRange_self]
  rfl

/-- No rows below `0`. -/
theorem rows_zero (key : Fin N → κ) : rows key 0 = [] := by
  simp [rows]

/-- One more row. -/
theorem rows_succ (key : Fin N → κ) {a₀ : ℕ} (h : a₀ < N) :
    rows key (a₀ + 1) = rows key a₀ ++ row key ⟨a₀, h⟩ (List.finRange N) := by
  rw [rows, rows, take_finRange_succ h, List.flatMap_append, List.flatMap_singleton]

/-- The row along the first `b₀ + 1` vertices. -/
theorem row_take_succ (key : Fin N → κ) (a : Fin N) {b₀ : ℕ} (h : b₀ < N) :
    row key a ((List.finRange N).take (b₀ + 1)) =
      row key a ((List.finRange N).take b₀) ++
        (if key a = key ⟨b₀, h⟩ then [swap a ⟨b₀, h⟩] else []) := by
  rw [row, row, take_finRange_succ h, List.filter_append, List.map_append]
  congr 1
  by_cases hk : key a = key ⟨b₀, h⟩
  · rw [ite_eq_left hk]
    simp [hk]
  · rw [ite_eq_right hk]
    simp [hk]

/-- The row along no vertex. -/
theorem row_take_zero (key : Fin N → κ) (a : Fin N) :
    row key a ((List.finRange N).take 0) = [] := by
  simp [row]

/-- A row has at most as many entries as the vertices it runs over. -/
theorem length_row_le (key : Fin N → κ) (a : Fin N) (l : List (Fin N)) :
    (row key a l).length ≤ l.length := by
  rw [row, List.length_map]
  exact List.length_filter_le _ _

/-- The rows below `a₀` have at most `a₀ N` entries. -/
theorem length_rows_le (key : Fin N → κ) (a₀ : ℕ) : (rows key a₀).length ≤ a₀ * N := by
  induction a₀ with
  | zero => simp [rows_zero]
  | succ a ih =>
    by_cases h : a < N
    · rw [rows_succ key h, List.length_append]
      have := length_row_le key ⟨a, h⟩ (List.finRange N)
      rw [List.length_finRange] at this
      rw [Nat.succ_mul]
      omega
    · have e : (List.finRange N).take (a + 1) = (List.finRange N).take a := by
        rw [List.take_of_length_le (by rw [List.length_finRange]; omega),
          List.take_of_length_le (by rw [List.length_finRange]; omega)]
      have : rows key (a + 1) = rows key a := by rw [rows, rows, e]
      rw [this, Nat.succ_mul]
      omega

end LevelF

/-! ### The program -/

/-- The degree `N` (preserved; `SymGensW.n`). -/
abbrev n : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- Output: the address of the list (the initial frontier). -/
abbrev res : Fin 16 := 2
/-- Constant one (`SymGensW.one`). -/
abbrev one : Fin 16 := 3
/-- The number of transpositions written so far. -/
abbrev cnt : Fin 16 := 4
/-- The first point `a` (`SymGensW.i`). -/
abbrev i : Fin 16 := 5
/-- The second point `b` (`SymGensW.j`). -/
abbrev j : Fin 16 := 6
/-- The entry index of the entry loop (`SymGensW.t`). -/
abbrev t : Fin 16 := 7
/-- The address of the next transposition (`SymGensW.P`). -/
abbrev P : Fin 16 := 8
/-- Scratch (`SymGensW.v`). -/
abbrev v : Fin 16 := 9
/-- Address scratch (`SymGensW.a`). -/
abbrev a : Fin 16 := 10
/-- Input: the address of the keys (preserved). -/
abbrev pk : Fin 16 := 11
/-- `N + 1` (`SymGensW.sz`). -/
abbrev sz : Fin 16 := 12
/-- The key of `i`. -/
abbrev kv : Fin 16 := 13

/-- The point `b = j`: compare the keys of `i` and `j`; if they are equal, write the pointer and
the transposition `swap i j` (`SymGensW.entryLoop`). -/
def innerBody : Code .standard 16 := ram[
  a ← pk + i; kv ← *a; a ← pk + j; a ← *a;
  if kv = a then [
    a ← res + one; a ← a + cnt; *a ← P; *P ← n; t ← #0; ⟪SymGensW.entryLoop⟫;
    P ← P + sz; cnt ← cnt + one ] else [ kv ← kv ];
  j ← j + one ]

/-- All points `b`. -/
def innerLoop : Code .standard 16 := .loop (.lt j n) innerBody

/-- The point `a = i`. -/
def outerBody : Code .standard 16 := ram[ j ← #0; ⟪innerLoop⟫; i ← i + one ]

/-- All points `a`. -/
def outerLoop : Code .standard 16 := .loop (.lt i n) outerBody

/-- **`swapsBy key`**: the list node with `N²` reserved pointer cells at the frontier, then the
transpositions, each of `N + 1` cells; the length is written last. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; kv ← n * n; P ← res + one; P ← P + kv; sz ← n + one;
  cnt ← #0; i ← #0; ⟪outerLoop⟫; *res ← cnt; frontier ← P ]

/-- The instruction bound of one point `b`. -/
def innerTime (N : ℕ) : ℕ := 11 * N + 22

/-- The instruction bound of one point `a`. -/
def outerTime (N : ℕ) : ℕ := N * (innerTime N + 2) + 4

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := N * (outerTime N + 2) + 12

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := 1 + N * N + N * N * (N + 1)

/-- The address of the transposition with index `k`. -/
def addr (f N k : ℕ) : ℕ := f + 1 + N * N + k * (N + 1)

/-- **The written list** `W`: its pointers at `f + 1 + k` and its transpositions at `addr f N k`,
the last one ending at `addr f N |W|`; at most `N²` entries. -/
def Written (w : ℕ) (m : ℕ → ℕ) (f N : ℕ) (W : List (Perm (Fin N))) : Prop :=
  W.length ≤ N * N ∧ ∀ k (hk : k < W.length), m (f + 1 + k) = addr f N k ∧
    PermAt w m (addr f N k) W[k] (addr f N W.length)

/-- **The invariant** for the written list `W`, from the memory `x₀` at the start. -/
def Inv (w : ℕ) (x₀ : ℕ → ℕ) (N f PK : ℕ) (W : List (Perm (Fin N))) (y : Data 16) : Prop :=
  y.regs n = N ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs sz = N + 1 ∧ y.regs pk = PK ∧
    y.regs cnt = W.length ∧ y.regs P = addr f N W.length ∧ (∀ c < f, y.mem c = x₀ c) ∧
    Written w y.mem f N W

theorem addr_succ (f N k : ℕ) : addr f N (k + 1) = addr f N k + 1 + N := by
  unfold addr
  rw [Nat.succ_mul]
  omega

theorem addr_le_addr {f N k k' : ℕ} (h : k ≤ k') : addr f N k ≤ addr f N k' := by
  unfold addr
  have := Nat.mul_le_mul_right (N + 1) h
  omega

/-- The written list after one more transposition. -/
theorem written_snoc {w : ℕ} {m m' : ℕ → ℕ} {f N : ℕ} {W : List (Perm (Fin N))}
    {σ : Perm (Fin N)} (hW : Written w m f N W) (hlen : W.length + 1 ≤ N * N)
    (hptr : m' (f + 1 + W.length) = addr f N W.length)
    (hσ : PermAt w m' (addr f N W.length) σ (addr f N (W.length + 1)))
    (hkeep : ∀ c, c < addr f N W.length → c ≠ f + 1 + W.length → m' c = m c) :
    Written w m' f N (W ++ [σ]) := by
  obtain ⟨-, hW⟩ := hW
  refine ⟨by rw [List.length_append, List.length_singleton]; exact hlen, fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk ⊢
  have hB : f + 1 + N * N ≤ addr f N 0 := by unfold addr; omega
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · obtain ⟨c1, c2⟩ := hW k hk
    have hk1 := addr_le_addr (f := f) (N := N) (show k + 1 ≤ W.length by omega)
    have hk2 := addr_le_addr (f := f) (N := N) (Nat.zero_le k)
    rw [addr_succ] at hk1
    refine ⟨?_, ?_⟩
    · rw [hkeep _ (by have := addr_le_addr (f := f) (N := N) (Nat.zero_le W.length); omega)
        (by omega)]
      exact c1
    · rw [List.getElem_append_left hk]
      refine (c2.frame fun c hc₁ hc₂ => hkeep c (by omega) (by omega)).mono ?_
      exact addr_le_addr (by omega)
  · refine ⟨hptr, ?_⟩
    rw [List.getElem_append_right (by omega)]
    simpa using hσ

/-- The written list stays valid when the cells at and above `addr f N |W|` change. -/
theorem written_frame {w : ℕ} {m m' : ℕ → ℕ} {f N : ℕ} {W : List (Perm (Fin N))}
    (hW : Written w m f N W) (hkeep : ∀ c, c < addr f N W.length → c ≠ f → m' c = m c) :
    Written w m' f N W := by
  obtain ⟨hlen, hW⟩ := hW
  refine ⟨hlen, fun k hk => ?_⟩
  obtain ⟨c1, c2⟩ := hW k hk
  have hk1 := addr_le_addr (f := f) (N := N) (show k + 1 ≤ W.length by omega)
  have hk2 := addr_le_addr (f := f) (N := N) (Nat.zero_le k)
  rw [addr_succ] at hk1
  have hB : f + 1 + N * N ≤ addr f N 0 := by unfold addr; omega
  refine ⟨by rw [hkeep _ (by omega) (by omega)]; exact c1, ?_⟩
  exact c2.frame fun c hc₁ hc₂ => hkeep c (by omega) (by unfold addr at hc₁; omega)

set_option maxHeartbeats 1000000 in
/-- **One point `b`**: the transposition `(a b)` is written iff the keys are equal. -/
theorem inner_step {w : ℕ} {κ : Type*} [DecidableEq κ] {x₀ : ℕ → ℕ} {N f PK i₀ : ℕ}
    (key : Fin N → κ) (hk : ∀ a b : Fin N, x₀ (PK + a) = x₀ (PK + b) ↔ key a = key b)
    (hPK : PK + N ≤ f) (hi₀ : i₀ < N) (hfit : Fits w (f + alloc N)) (y : Data 16)
    (hy : Inv w x₀ N f PK
        (rows key i₀ ++ row key ⟨i₀, hi₀⟩ ((List.finRange N).take (y.regs j))) y ∧
      y.regs i = i₀)
    (hlt : y.regs j < N) :
    ∃ z, ExecWithin w innerBody y z (innerTime N) ∧
      (Inv w x₀ N f PK
        (rows key i₀ ++ row key ⟨i₀, hi₀⟩ ((List.finRange N).take (y.regs j + 1))) z ∧
        z.regs i = i₀) ∧ z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj₀] at hy hlt ⊢
  obtain ⟨⟨yn, yres, yone, ysz, ypk, ycnt, yP, ylow, yW⟩, yi⟩ := hy
  obtain ⟨W, hWdef⟩ : ∃ W, rows key i₀ ++ row key ⟨i₀, hi₀⟩ ((List.finRange N).take j₀) = W :=
    ⟨_, rfl⟩
  rw [hWdef] at ycnt yP yW
  have hWlen : W.length ≤ i₀ * N + j₀ := by
    rw [← hWdef, List.length_append]
    have h1 := length_rows_le key i₀
    have h2 := length_row_le key ⟨i₀, hi₀⟩ ((List.finRange N).take j₀)
    rw [List.length_take, List.length_finRange] at h2
    omega
  have hiN : (i₀ + 1) * N ≤ N * N := Nat.mul_le_mul_right _ hi₀
  rw [Nat.succ_mul] at hiN
  have hW1 : W.length + 1 ≤ N * N := by omega
  have hal : alloc N = 1 + N * N + N * N * (N + 1) := rfl
  have hA1 : addr f N (W.length + 1) ≤ f + alloc N := by
    have := Nat.mul_le_mul_right (N + 1) hW1
    unfold addr; omega
  rw [addr_succ] at hA1
  have hrI : y.mem (PK + i₀) = x₀ (PK + i₀) := ylow _ (by omega)
  have hrJ : y.mem (PK + j₀) = x₀ (PK + j₀) := ylow _ (by omega)
  have f1 : Fits w (PK + i₀) := hfit.of_le (by omega)
  have f2 : Fits w (PK + j₀) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + W.length) := hfit.of_le (by omega)
  have f5 : Fits w (addr f N W.length + (N + 1)) := hfit.of_le (by omega)
  have f6 : Fits w (W.length + 1) := hfit.of_le (by omega)
  have f7 : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have fA : Fits w (addr f N W.length + 1 + N) := hfit.of_le (by omega)
  have hrow := row_take_succ key ⟨i₀, hi₀⟩ hlt
  unfold innerBody
  wram_exec [ypk, yi, hj₀, hrI, hrJ, yres, yone, ycnt, yP, yn, ysz]
  · -- equal keys: write the pointer and the transposition
    have hkey : key ⟨i₀, hi₀⟩ = key ⟨j₀, hlt⟩ := (hk ⟨i₀, hi₀⟩ ⟨j₀, hlt⟩).1 hc
    rw [ite_eq_left hkey] at hrow
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁t : y₁.regs SymGensW.t = 0 := by subst hy₁; wram_simp
    have hE₁ : SymGensW.EInv N i₀ j₀ (addr f N W.length) y₁.mem (y₁.regs SymGensW.t) y₁ := by
      rw [hy₁t]
      subst hy₁
      refine ⟨by wram_simp [yn], by wram_simp [yi], by wram_simp [hj₀], by wram_simp [yP],
        by wram_simp [yone], fun s' hs' => absurd hs' (Nat.not_lt_zero _), fun c _ => rfl⟩
    obtain ⟨y₂, hy₂, ⟨y₂n, y₂i, y₂j, y₂P, y₂one, hdone, hrest⟩, -⟩ :=
      ExecWithin.loop_count (index := SymGensW.t) (limit := SymGensW.n)
        (body := SymGensW.entryBody) (N := N) (T := 9)
        (SymGensW.EInv N i₀ j₀ (addr f N W.length) y₁.mem) (fun z hz => hz.1)
        (SymGensW.entry_step hi₀ hlt fA) (by omega) hE₁
    rw [hy₁t, Nat.sub_zero] at hy₂
    have y₂sz : y₂.regs sz = N + 1 := by
      rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ysz]
    have y₂cnt : y₂.regs cnt = W.length := by
      rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ycnt]
    have y₂res : y₂.regs res = f := by
      rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [yres]
    have y₂pk : y₂.regs pk = PK := by
      rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ypk]
    have hm₁ : ∀ c, y₁.mem c = Function.update (Function.update y.mem (f + 1 + W.length)
        (addr f N W.length)) (addr f N W.length) N c := by
      intro c; subst hy₁; rfl
    refine WP.of_execWithin hy₂ ?_
    wram_exec [y₂P, y₂sz, y₂cnt, y₂one, y₂j]
    have hread : ∀ c, ¬(addr f N W.length + 1 ≤ c ∧ c < addr f N W.length + 1 + N) →
        y₂.mem c = Function.update (Function.update y.mem (f + 1 + W.length)
          (addr f N W.length)) (addr f N W.length) N c := by
      intro c hc
      rw [hrest c hc, hm₁ c]
    have hB : f + 1 + N * N ≤ addr f N W.length := by unfold addr; omega
    have hlenW : (rows key i₀ ++ row key ⟨i₀, hi₀⟩ ((List.finRange N).take (j₀ + 1))).length =
        W.length + 1 := by
      rw [hrow, ← List.append_assoc, hWdef, List.length_append, List.length_singleton]
    refine ⟨by unfold innerTime; omega, ⟨⟨by wram_simp [y₂n], by wram_simp [y₂res],
      by wram_simp [y₂one], by wram_simp [y₂sz], by wram_simp [y₂pk], ?_, ?_, fun c hc => ?_,
      ?_⟩, by wram_simp [y₂i]⟩, by wram_simp [y₂j]⟩
    · wram_simp
      rw [hlenW]
    · wram_simp
      rw [hlenW, addr_succ]
      omega
    · wram_simp
      rw [hread c (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ylow c hc
    · rw [hrow, ← List.append_assoc, hWdef]
      refine written_snoc yW hW1 ?_ ?_ ?_
      · wram_simp
        rw [hread (f + 1 + W.length) (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [addr_succ]
        refine ⟨le_refl _, ?_, fun s => ?_⟩
        · wram_simp
          rw [hread (addr f N W.length) (by omega), Function.update_self]
        · wram_simp
          rw [SymGensF.swap_apply_val]
          exact hdone s s.2
      · intro c hc₁ hc₂
        wram_simp
        rw [hread c (by omega), Function.update_of_ne (by omega), Function.update_of_ne hc₂]
  · -- different keys: nothing is written
    have hkey : ¬key ⟨i₀, hi₀⟩ = key ⟨j₀, hlt⟩ := fun h => hc ((hk ⟨i₀, hi₀⟩ ⟨j₀, hlt⟩).2 h)
    rw [ite_eq_right hkey, List.append_nil] at hrow
    refine ⟨by unfold innerTime; omega, ⟨⟨by wram_simp [yn], by wram_simp [yres],
      by wram_simp [yone], by wram_simp [ysz], by wram_simp [ypk], ?_, ?_, fun c hc => ?_, ?_⟩,
      by wram_simp [yi]⟩, by wram_simp⟩
    · wram_simp
      rw [hrow, hWdef, ycnt]
    · wram_simp
      rw [hrow, hWdef, yP]
    · wram_simp
      exact ylow c hc
    · rw [hrow, hWdef]
      wram_simp
      exact yW

/-- **One point `a`**: all points `b`, then the next `a`. -/
theorem outer_step {w : ℕ} {κ : Type*} [DecidableEq κ] {x₀ : ℕ → ℕ} {N f PK : ℕ}
    (key : Fin N → κ) (hk : ∀ a b : Fin N, x₀ (PK + a) = x₀ (PK + b) ↔ key a = key b)
    (hPK : PK + N ≤ f) (hfit : Fits w (f + alloc N)) (y : Data 16)
    (hy : Inv w x₀ N f PK (rows key (y.regs i)) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w outerBody y z (outerTime N) ∧
      Inv w x₀ N f PK (rows key (y.regs i + 1)) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi₀] at hy hlt ⊢
  have hal : alloc N = 1 + N * N + N * N * (N + 1) := rfl
  have f1 : Fits w (i₀ + 1) := hfit.of_le (by
    have : N ≤ N * N + 1 := by nlinarith
    omega)
  unfold outerBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x₀ N f PK
      (rows key i₀ ++ row key ⟨i₀, hlt⟩ ((List.finRange N).take (y₁.regs j))) y₁ ∧
      y₁.regs i = i₀ := by
    rw [hy₁j, row_take_zero, List.append_nil]
    subst hy₁
    obtain ⟨yn, yres, yone, ysz, ypk, ycnt, yP, ylow, yW⟩ := hy
    exact ⟨⟨by wram_simp [yn], by wram_simp [yres], by wram_simp [yone], by wram_simp [ysz],
      by wram_simp [ypk], by wram_simp [ycnt], by wram_simp [yP], fun c hc => ylow c hc, yW⟩,
      by wram_simp [hi₀]⟩
  obtain ⟨y₂, hy₂, ⟨hI₂, y₂i⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := n) (body := innerBody) (N := N)
      (T := innerTime N)
      (fun j₀ z => Inv w x₀ N f PK (rows key i₀ ++ row key ⟨i₀, hlt⟩
        ((List.finRange N).take j₀)) z ∧ z.regs i = i₀)
      (fun z hz => hz.1.1) (inner_step key hk hPK hlt hfit) (by omega) hI₁
  rw [hy₁j, Nat.sub_zero] at hy₂
  rw [take_finRange_self, ← rows_succ key hlt] at hI₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨y₂n, y₂res, y₂one, y₂sz, y₂pk, y₂cnt, y₂P, y₂low, y₂W⟩ := hI₂
  wram_exec [y₂i, y₂one]
  refine ⟨by unfold outerTime; omega, ⟨by wram_simp [y₂n], by wram_simp [y₂res],
    by wram_simp [y₂one], by wram_simp [y₂sz], by wram_simp [y₂pk], by wram_simp [y₂cnt],
    by wram_simp [y₂P], fun c hc => by wram_simp; exact y₂low c hc, by wram_simp; exact y₂W⟩,
    by wram_simp⟩

set_option maxHeartbeats 1000000 in
/-- **The transpositions with equal keys on the word RAM** (refines `swapsBy`). With the degree
`N` in `n`, keys at `pk + a` (`a < N`) below the frontier `f` such that equal words are equal keys
(`hk`), and `f + alloc N` fitting a word, the program writes `swapsBy key` (`PermListAt`) at `f`,
within `time N` instructions. The frontier ends in `[f, f + alloc N]`; memory below `f` and the
registers `n`, `pk` are unchanged. -/
theorem exec {w : ℕ} {κ : Type*} [DecidableEq κ] (x : Data 16) {N f PK : ℕ} (key : Fin N → κ)
    (hf : x.regs frontier = f) (hn : x.regs n = N) (hpk : x.regs pk = PK) (hPK : PK + N ≤ f)
    (hk : ∀ a b : Fin N, x.mem (PK + a) = x.mem (PK + b) ↔ key a = key b)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      PermListAt w y.mem f (swapsBy key) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs n = N ∧
      y.regs pk = PK := by
  have hal : alloc N = 1 + N * N + N * N * (N + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (N * N) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + N * N) := hfit.of_le (by omega)
  have f4 : Fits w (N + 1) := by
    refine hfit.of_le ?_
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; omega
    · have : N ≤ N * N := Nat.le_mul_of_pos_left N h0
      omega
  unfold program
  wram_exec [hf, hn, hpk]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x.mem N f PK (rows key (y₁.regs i)) y₁ := by
    rw [hy₁i, rows_zero]
    subst hy₁
    refine ⟨by wram_simp [hn], by wram_simp [hf], by wram_simp, by wram_simp [hn],
      by wram_simp [hpk], by wram_simp; rfl, by wram_simp [hf, hn]; unfold addr; simp,
      fun c hc => by wram_simp, ⟨by simp, fun k hk => absurd hk (by simp)⟩⟩
  obtain ⟨y₂, hy₂, ⟨y₂n, y₂res, -, -, y₂pk, y₂cnt, y₂P, y₂low, y₂W⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := outerBody) (N := N)
      (T := outerTime N) (Inv w x.mem N f PK ∘ rows key)
      (fun z hz => hz.1) (outer_step key hk hPK hfit) (by omega) hI₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  rw [← swapsBy_eq_rows] at y₂cnt y₂P y₂W
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hWlen, hWc⟩ := y₂W
  have hA : addr f N (swapsBy key).length ≤ f + alloc N := by
    have := Nat.mul_le_mul_right (N + 1) hWlen
    unfold addr; omega
  have hB : f + 1 + N * N ≤ addr f N (swapsBy key).length := by unfold addr; omega
  wram_exec [y₂res, y₂cnt, y₂P]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], ⟨by wram_simp; omega, by wram_simp,
    fun k hk => ?_⟩,
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, by wram_simp [y₂n],
    by wram_simp [y₂pk]⟩
  · obtain ⟨c1, c2⟩ := hWc k hk
    have hk1 := addr_le_addr (f := f) (N := N) (show k + 1 ≤ (swapsBy key).length by omega)
    rw [addr_succ] at hk1
    wram_simp
    rw [c1]
    refine c2.frame fun c hc₁ hc₂ => ?_
    rw [Function.update_of_ne (by unfold addr at hc₁; omega)]
  · wram_simp
    exact y₂low c hc

/-- `SwapsW.exec` for the program run on the registers chosen by an injective `g`; the registers
outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} {κ : Type*} [DecidableEq κ] (g : Fin 16 → Fin r')
    (hg : g.Injective) (x : Data r') {N f PK : ℕ} (key : Fin N → κ)
    (hf : x.regs (g frontier) = f) (hn : x.regs (g n) = N) (hpk : x.regs (g pk) = PK)
    (hPK : PK + N ≤ f) (hk : ∀ a b : Fin N, x.mem (PK + a) = x.mem (PK + b) ↔ key a = key b)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (swapsBy key) (y.regs (g frontier)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g n) = N ∧
      y.regs (g pk) = PK ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) key hf hn hpk hPK hk hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `time` is monotone. -/
theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time outerTime innerTime
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  gcongr

end SwapsW

end ShortestVectorLIP.WordRAM.SW19W
