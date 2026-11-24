import SingleExponentialLIP.WordRAM.Groups.TupleTransporter
import SingleExponentialLIP.WordRAM.Groups.Cosets
import SingleExponentialLIP.WordRAM.Groups.Order

/-!
# Lemma 11 on the word RAM, part 2: matrices with inverses and the next stabilizer

Continuation of `WordRAM/Groups/TupleTransporter.lean` (the lift index, `perm`, `comb`, the
combined generators and the orbit search of a 2-adic lifting step of Lemma 11). This file provides
the word-RAM (Level W) arithmetic of `GL_d(ℤ)` needed by the rest of `TwoAdic.step`: products of
integer matrices, products of group elements stored with their inverses, the identity, the
evaluation of straight-line programs on such elements (refining `SLP.eval` and `SLP.values`,
including `inv` instructions, as needed for Schreier generators), the new representative
`a · SLP.eval H e.2` of a lifting step, and the generators `TwoAdic.stabGens O i x H` of the next
stabilizer (`StabGensW`, following `StabGensF.stabGens_eq`). Every routine computes the Level-F
value exactly. No numbered lemma of the paper is proved here.

## Representation

* `TupleTransporterW.matTable M`: the table of a square integer matrix (`intMatTableAt_of` builds
  an `IntMatTableAt` from its cells).
* `TupleTransporterW.GLPairListAt w m q l f`: a list of elements of `GL_d(ℤ)` with their inverses:
  the length at `q`, then pointers to records `GLPairAt` (pointers to the matrices of `g` and
  `g⁻¹`).
* `TupleTransporterW.GLRobust w m V A p g F`: a record `GLPairAt` whose record cells lie outside
  the array `[V, A)` and which depends only on the cells outside `[V, A)` below `F`; writes into the
  values array of an evaluation keep it (`GLRobust.of_eqOn`, `of_below`, `of_lt`, `of_fresh`).
* Footprints (`IntAt.congr_sent`, `IntMatTableAt.congr_sent`, `GLPairAt.congr_sent`,
  `GLPairListAt.congr_sent`): every cell of these structures below a frontier that fits a word
  holds a value below the sentinel `2^w - 1`, so overwriting a cell holding the sentinel keeps
  them. Output arrays reserved before calls are filled with the sentinel first.

## Programs

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md` and have `exec` and
`exec_rename`. Costs for dimension `d`, digit bound `L` and programs of `n` instructions:

* `MatMulW` (65 registers): `A B` (`IntMatTableAt` at `f`, entries by `IntDotW` over a row and a
  column); `time d L₁ L₂ = d² (IntDotW.time d L₁ L₂ + 18) + 15`,
  `alloc d L₁ L₂ = 2 + d² + d² IntDotW.alloc d L₁ L₂`. The result depends only on `[f, frontier)`.
* `GLMulW` (74 registers): `g h` with `(g h)⁻¹ = h⁻¹ g⁻¹` (two `MatMulW`);
  `time d L = 2 MatMulW.time d L L + 21`, `alloc d L = 2 + 2 MatMulW.alloc d L L`.
* `GLOneW` (16 registers): the identity (one table, shared integers `0` and `1`);
  `time d = 9 d² + 30`, `alloc d = 9 + d²`.
* `SLPEvalGLW` (98 registers): `SLP.eval S P` and `SLP.values S P` for generators with inverses
  (`gen` shares, `mul` by `GLMulW`, `inv` swaps the two pointers of a record);
  `time d L n = n (GLMulW.time d L + 27) + GLOneW.time d + 21`,
  `alloc d L n = GLOneW.alloc d + 1 + n + n GLMulW.alloc d L`, for a digit bound `L` on the entries
  of all elements of `⟨S⟩` (for `Q`-isometries, `LiftW.digitLen_entry_le_of_isQIsometry`).
* `NewRepW` (106 registers): `a · SLP.eval H P` (`SLPEvalGLW`, `GLMulW`);
  `time d L n = SLPEvalGLW.time d L n + GLMulW.time d L + 13`.
* `StabGensW` (`64 + (C.r + 114)` registers: own registers `0, …, 63`, then one bank for the
  routines it calls, `PruneW` with the membership code `C : MembershipCode O` included):
  `pruneBy O permOf3 ((pruneBy O Prod.fst (schreier (prune O S) β)).map
  fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2)` for permutations `S` of degree
  `N` and as many elements `H` with inverses, in three phases: `phA` (`PruneW`, `SchreierW`,
  `PermProgToListW`, `PruneW`), `phB` (the selection of `H'`, then `SLPEvalGLW` on each kept
  program, its pointers stored in a sentinel-filled array), `phC` (the matrices of the values,
  `PermOf3ListW`, `PruneW`, the selection of the kept values, allocated after the last oracle
  call). `exec_stabGens` states the result as `TwoAdic.stabGens O i x H` for
  `S = H.map (comb i x)`, `N = 3^d + 2^d`, `β = 3^d`. With `s = |S|` and the bounds `N s` on the
  number of Schreier generators and `4 N + 4` on their program lengths:
  `time C N d L s = timeA C N s (N s) + timeB N d L s (N s) + timeC C d L (N s) + 10`,
  `alloc C N d L s = allocA C N s (N s) + allocB N d L s (N s) + allocC C d (N s)`.

## Not yet at Level W

The assembly of `TwoAdic.step` (`SearchW`, then `NewRepW` and `StabGensW.exec_stabGens`),
`TwoAdic.iter`, `vecTransporter` (whose step count `steps (intBound Q x y)` is computable with
integer arithmetic) and `tupleTransporter`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Tables of square integer matrices -/

namespace TupleTransporterW

/-- The table of a square integer matrix. -/
def matTable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : Cslib.LinearAlgebra.IntTable :=
  ⟨d, d, Cslib.tabulateTable d d fun i j => if h : i < d ∧ j < d then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0⟩

/-- The entries of `matTable M`. -/
theorem matTable_entry {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) {i j : ℕ} (hi : i < d)
    (hj : j < d) : (matTable M).entry i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  show Cslib.rowEntry (Cslib.tabulateTable d d _) i j = _
  rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
  simp [hi, hj]

/-- **Writing a square matrix.** A header `d, d` at `p` and, at `p + 2 + (i d + j)`, pointers to
the entries `M i j` (`IntAt`) represent `M` (`IntMatTableAt`). -/
theorem intMatTableAt_of {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hpf : p + 2 + d * d ≤ f) (h0 : m p = d) (h1 : m (p + 1) = d)
    (he : ∀ i (hi : i < d) j (hj : j < d),
      IntAt w m (m (p + 2 + (i * d + j))) (M ⟨i, hi⟩ ⟨j, hj⟩) f) :
    IntMatTableAt w m p M f := by
  refine ⟨matTable M, ⟨Cslib.isTableShape_tabulateTable _ _ _, hpf, h0, h1, fun i hi j hj => ?_⟩,
    rfl, rfl, fun i j => matTable_entry M i.2 j.2⟩
  rw [matTable_entry M hi hj]
  exact he i hi j hj

end TupleTransporterW

/-! ### Products of integer matrices -/

/-- A matrix product entry as a sum over a range, through tables of the factors. -/
theorem mul_apply_eq_sum_range {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)
    (TA TB : Cslib.LinearAlgebra.IntTable) (hA : ∀ i j : Fin d, TA.entry i j = A i j)
    (hB : ∀ i j : Fin d, TB.entry i j = B i j) (i j : Fin d) :
    (A * B) i j = ∑ k ∈ Finset.range d, TA.entry i k * TB.entry k j := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun k => TA.entry i k * TB.entry k j) d]
  exact Finset.sum_congr rfl fun k _ => by rw [hA, hB]

namespace MatMulW

/-- Bank register: `IntDotW.p1`. -/
abbrev dP1 : Fin 65 := 36
/-- Bank register: `IntDotW.s1`. -/
abbrev dS1 : Fin 65 := 37
/-- Bank register: `IntDotW.p2`. -/
abbrev dP2 : Fin 65 := 38
/-- Bank register: `IntDotW.s2`. -/
abbrev dS2 : Fin 65 := 39
/-- Bank register: `IntDotW.nn`. -/
abbrev dNn : Fin 65 := 40
/-- Bank register: `IntDotW.beta`. -/
abbrev dBeta : Fin 65 := 41
/-- Bank register: `IntDotW.frontier`. -/
abbrev dFr : Fin 65 := 42
/-- Bank register: `IntDotW.res`. -/
abbrev dRes : Fin 65 := 43
/-- The address of `A` (`IntMatTableAt`; preserved). -/
abbrev pa : Fin 65 := 48
/-- The address of `B` (`IntMatTableAt`; preserved). -/
abbrev pb : Fin 65 := 49
/-- The radix (preserved). -/
abbrev beta : Fin 65 := 50
/-- The frontier. -/
abbrev frontier : Fin 65 := 51
/-- The result: the address of `A B`, the initial frontier. -/
abbrev res : Fin 65 := 52
/-- The dimension `d`. -/
abbrev dd : Fin 65 := 53
/-- `d²`. -/
abbrev nsq : Fin 65 := 54
/-- The address of the first entry pointer of `A`. -/
abbrev basea : Fin 65 := 55
/-- The address of the first entry pointer of `B`. -/
abbrev baseb : Fin 65 := 56
/-- The address of the first entry pointer of the result. -/
abbrev vals : Fin 65 := 57
/-- The entry index `e = i d + j`. -/
abbrev e : Fin 65 := 58
/-- The row index. -/
abbrev i : Fin 65 := 59
/-- The column index. -/
abbrev j : Fin 65 := 60
/-- Scratch. -/
abbrev t : Fin 65 := 61
/-- Address scratch. -/
abbrev a : Fin 65 := 62
/-- Constant one. -/
abbrev one : Fin 65 := 63
/-- Constant two. -/
abbrev two : Fin 65 := 64

/-- The entry `e = i d + j`: the dot product of row `i` of `A` with column `j` of `B`. -/
def body : Code .standard 65 := ram[
  i ← e / dd; j ← e % dd; t ← i * dd; dP1 ← basea + t; dS1 ← one; dP2 ← baseb + j; dS2 ← dd;
  dNn ← dd; dBeta ← beta; dFr ← frontier;
  ⟪IntDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFr; t ← dRes; a ← vals + e; *a ← t; e ← e + one ]

/-- All entries. -/
def loop : Code .standard 65 := .loop (.lt e nsq) body

/-- Reserve the header and the entry pointers of the result, and compute the entries. -/
def program : Code .standard 65 := ram[
  one ← #1; two ← #2; dd ← *pa; res ← frontier; *res ← dd; t ← res + one; *t ← dd;
  vals ← res + two; nsq ← dd * dd; frontier ← vals + nsq; basea ← pa + two; baseb ← pb + two;
  e ← #0; ⟪loop⟫ ]

/-- The instruction bound for dimension `d` and entries of at most `L₁`, `L₂` digits. -/
def time (d L₁ L₂ : ℕ) : ℕ := d * d * (IntDotW.time d L₁ L₂ + 18) + 15

/-- The cells allocated at the frontier. -/
def alloc (d L₁ L₂ : ℕ) : ℕ := 2 + d * d + d * d * IntDotW.alloc d L₁ L₂

/-- The entry `(i, j)` of the product, through tables of the factors. -/
def prodEntry (TA TB : Cslib.LinearAlgebra.IntTable) (dim i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range dim, TA.entry i k * TB.entry k j

/-- The invariant after `k` entries. -/
def Inv (w : ℕ) (x : Data 65) (f dim L₁ L₂ : ℕ) (TA TB : Cslib.LinearAlgebra.IntTable) (k : ℕ)
    (y : Data 65) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs beta = radix w ∧ y.regs res = f ∧
    y.regs dd = dim ∧ y.regs nsq = dim * dim ∧ y.regs basea = x.regs pa + 2 ∧
    y.regs baseb = x.regs pb + 2 ∧ y.regs vals = f + 2 ∧ y.regs one = 1 ∧
    f + 2 + dim * dim ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + dim * dim + k * IntDotW.alloc dim L₁ L₂ ∧
    y.mem f = dim ∧ y.mem (f + 1) = dim ∧
    (∀ e' < k, f + 2 + dim * dim ≤ y.mem (f + 2 + e') ∧
      IntAt w y.mem (y.mem (f + 2 + e')) (prodEntry TA TB dim (e' / dim) (e' % dim))
        (y.regs frontier)) ∧
    (∀ c < f, y.mem c = x.mem c)

/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 65) {dim L₁ L₂ f : ℕ}
    {TA TB : Cslib.LinearAlgebra.IntTable} (hTA : IntTableAt w x.mem (x.regs pa) TA f)
    (hra : TA.numRows = dim) (hca : TA.numCols = dim) (hTB : IntTableAt w x.mem (x.regs pb) TB f)
    (hrb : TB.numRows = dim) (hcb : TB.numCols = dim)
    (hLA : ∀ r < dim, ∀ c < dim, digitLen w (TA.entry r c).natAbs ≤ L₁)
    (hLB : ∀ r < dim, ∀ c < dim, digitLen w (TB.entry r c).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) (y : Data 65)
    (hy : Inv w x f dim L₁ L₂ TA TB (y.regs e) y) (hlt : y.regs e < dim * dim) :
    ∃ z, ExecWithin w body y z (IntDotW.time dim L₁ L₂ + 16) ∧
      Inv w x f dim L₁ L₂ TA TB (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs e = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpa, hpb, hbeta, hres, hdd, hnsq, hba, hbb, hvals, hone, hlo, hhi, hc0, hc1, hdone,
    hmem⟩ := hy
  obtain ⟨-, hTAf, -, -, hTAe⟩ := hTA
  obtain ⟨-, hTBf, -, -, hTBe⟩ := hTB
  rw [hra, hca] at hTAf
  rw [hra] at hTAe
  rw [hca] at hTAe
  rw [hrb, hcb] at hTBf
  rw [hrb] at hTBe
  rw [hcb] at hTBe
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hdone
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hpa hba hTAf hTAe
  rw [hPB] at hpb hbb hTBf hTBe
  have hd : 0 < dim := by
    rcases Nat.eq_zero_or_pos dim with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  have hal : alloc dim L₁ L₂ = 2 + dim * dim + dim * dim * IntDotW.alloc dim L₁ L₂ := rfl
  have hkd : (k + 1) * IntDotW.alloc dim L₁ L₂ ≤ dim * dim * IntDotW.alloc dim L₁ L₂ :=
    Nat.mul_le_mul_right _ hlt
  have hsucc : (k + 1) * IntDotW.alloc dim L₁ L₂ =
      k * IntDotW.alloc dim L₁ L₂ + IntDotW.alloc dim L₁ L₂ := Nat.succ_mul _ _
  set ri := k / dim with hri
  set cj := k % dim with hcj
  have hri_lt : ri < dim := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
  have hcj_lt : cj < dim := Nat.mod_lt _ hd
  have hdecomp : ri * dim + cj = k := Nat.div_add_mod' k dim
  have hrow : (ri + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hri_lt
  have hrow' : (ri + 1) * dim = ri * dim + dim := Nat.succ_mul _ _
  have hf1 : Fits w (ri * dim) := hfit.of_le (by omega)
  have hf2 : Fits w (PA + 2 + ri * dim) := hfit.of_le (by omega)
  have hf3 : Fits w (PB + 2 + cj) := hfit.of_le (by omega)
  have hf4 : Fits w (f + 2 + k) := hfit.of_le (by omega)
  have hf5 : Fits w (k + 1) := hfit.of_le (by omega)
  have hf6 : Fits w ri := hfit.of_le (by omega)
  have hf7 : Fits w cj := hfit.of_le (by omega)
  unfold body
  wram_exec [hk, hdd, hba, hone, hbb, hbeta, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs dP1 = PA + 2 + ri * dim := by subst hy₁; wram_simp; rfl
  have e₂ : y₁.regs dS1 = 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs dP2 = PB + 2 + cj := by subst hy₁; wram_simp; rfl
  have e₄ : y₁.regs dS2 = dim := by subst hy₁; wram_simp
  have e₅ : y₁.regs dNn = dim := by subst hy₁; wram_simp
  have e₆ : y₁.regs dBeta = radix w := by subst hy₁; wram_simp
  have e₇ : y₁.regs dFr = F := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hU : ∀ q < dim, y₁.regs dP1 + y₁.regs dS1 * q < F ∧
      IntAt w y₁.mem (y₁.mem (y₁.regs dP1 + y₁.regs dS1 * q)) (TA.entry ri q) F ∧
      digitLen w (TA.entry ri q).natAbs ≤ L₁ := by
    intro q hq
    rw [e₁, e₂, em₁]
    have e : PA + 2 + ri * dim + 1 * q = PA + 2 + (ri * dim + q) := by omega
    rw [e, hmem _ (by omega)]
    exact ⟨by omega, ((hTAe ri hri_lt q hq).mono_mem hmem).mono (by omega), hLA ri hri_lt q hq⟩
  have hV : ∀ q < dim, y₁.regs dP2 + y₁.regs dS2 * q < F ∧
      IntAt w y₁.mem (y₁.mem (y₁.regs dP2 + y₁.regs dS2 * q)) (TB.entry q cj) F ∧
      digitLen w (TB.entry q cj).natAbs ≤ L₂ := by
    intro q hq
    rw [e₃, e₄, em₁]
    have hqr : (q + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hq
    have hqr' : (q + 1) * dim = q * dim + dim := Nat.succ_mul _ _
    have e : PB + 2 + cj + dim * q = PB + 2 + (q * dim + cj) := by rw [Nat.mul_comm dim q]; omega
    rw [e, hmem _ (by omega)]
    exact ⟨by omega, ((hTBe q hq cj hcj_lt).mono_mem hmem).mono (by omega), hLB q hq cj hcj_lt⟩
  wram_call (IntDotW.exec hw (y₁.comap (natBank (k := 48) (n := 65) (by norm_num)))
      (n := dim) (L₁ := L₁) (L₂ := L₂) (f := F) (u := fun q => TA.entry ri q)
      (v := fun q => TB.entry q cj) e₆ e₇ e₅ hU hV (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs dFr = F' := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ q, y₂.regs dRes = q := ⟨_, rfl⟩
  have hres₂' : F ≤ R := by rw [← hR]; exact hres₂
  have hP₂' : IntAt w y₂.mem R (prodEntry TA TB dim ri cj) F₁ := by
    rw [← hF₁, ← hR]; exact hP₂
  have hhi₂' : F₁ ≤ F + IntDotW.alloc dim L₁ L₂ := by rw [← hF₁]; exact hhi₂
  have hRF₁ : R < F₁ := hP₂'.lt
  have k₂ : ∀ q : Fin 65, 48 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂vals : y₂.regs vals = f + 2 := by
    rw [k₂ vals (by decide)]; subst hy₁; wram_simp [hvals]
  have y₂e : y₂.regs e = k := by rw [k₂ e (by decide)]; subst hy₁; wram_simp [hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  wram_exec [hF₁, hR, y₂vals, y₂e, y₂one]
  have reg : ∀ q : Fin 65, 48 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ a → q ≠ e → q ≠ i → q ≠ j →
      y₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : q ≠ dP1 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dP1.val < 48) hq)
    have n₂ : q ≠ dS1 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dS1.val < 48) hq)
    have n₃ : q ≠ dP2 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dP2.val < 48) hq)
    have n₄ : q ≠ dS2 := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dS2.val < 48) hq)
    have n₅ : q ≠ dNn := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dNn.val < 48) hq)
    have n₆ : q ≠ dBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dBeta.val < 48) hq)
    have n₇ : q ≠ dFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : dFr.val < 48) hq)
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [reg pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpa, hPA]
  · wram_simp
    rw [reg pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpb, hPB]
  · wram_simp
    rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  · wram_simp
    rw [reg res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hres]
  · wram_simp
    rw [reg dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdd]
  · wram_simp
    rw [reg nsq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hnsq]
  · wram_simp
    rw [reg basea (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hba, hPA]
  · wram_simp
    rw [reg baseb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbb, hPB]
  · wram_simp [y₂vals]
  · wram_simp [y₂one]
  · wram_simp; omega
  · wram_simp
    show F₁ ≤ f + 2 + dim * dim + (k + 1) * IntDotW.alloc dim L₁ L₂
    omega
  · wram_simp
    rw [hm₂ f (by omega), hc0]
  · wram_simp
    rw [hm₂ (f + 1) (by omega), hc1]
  · intro e' he'
    by_cases hek : e' = k
    · subst hek
      wram_simp
      exact ⟨by omega, hP₂'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _⟩
    · have hek' : e' < k := by omega
      obtain ⟨h1, h2⟩ := hdone e' hek'
      wram_simp
      rw [hm₂ _ (by omega)]
      refine ⟨h1, ?_⟩
      have h2' := (h2.mono_mem fun c hc => hm₂ c hc).mono (show F ≤ F₁ by omega)
      exact h2'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _
  · intro c hc
    wram_simp
    rw [hm₂ c (by omega), hmem c hc]

/-- **Product of integer matrices** (refines `A * B`). For `w ≥ 2`, the radix in `beta`, square
integer matrices `A` at `pa` and `B` at `pb` (`IntMatTableAt`) of dimension `d` below the frontier
`f`, with entries of at most `L₁` and `L₂` digits, and `f + alloc d L₁ L₂` fitting a word, the
program writes `A B` at `f` (`IntMatTableAt`; each entry by `IntDotW`), leaves `f` in `res`, within
`time d L₁ L₂ = d² (IntDotW.time d L₁ L₂ + 18) + 15` instructions. All new cells lie in
`[f, f + alloc d L₁ L₂)`. Memory below `f` and the registers `beta`, `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 65) {dim L₁ L₂ f : ℕ}
    {A B : Matrix (Fin dim) (Fin dim) ℤ} (hbeta : x.regs beta = radix w)
    (hf : x.regs frontier = f) (hA : IntMatTableAt w x.mem (x.regs pa) A f)
    (hB : IntMatTableAt w x.mem (x.regs pb) B f)
    (hLA : ∀ r c, digitLen w (A r c).natAbs ≤ L₁) (hLB : ∀ r c, digitLen w (B r c).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) :
    ∃ y, ExecWithin w program x y (time dim L₁ L₂) ∧ y.regs res = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < y.regs frontier → m' c = y.mem c) →
        IntMatTableAt w m' f (A * B) (y.regs frontier)) ∧
      y.regs frontier ≤ f + alloc dim L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨TA, hTA, hra, hca, heA⟩ := hA
  obtain ⟨TB, hTB, hrb, hcb, heB⟩ := hB
  have hLA' : ∀ r < dim, ∀ c < dim, digitLen w (TA.entry r c).natAbs ≤ L₁ := by
    intro r hr c hc
    have e := heA ⟨r, hr⟩ ⟨c, hc⟩
    simp only at e
    rw [e]; exact hLA _ _
  have hLB' : ∀ r < dim, ∀ c < dim, digitLen w (TB.entry r c).natAbs ≤ L₂ := by
    intro r hr c hc
    have e := heB ⟨r, hr⟩ ⟨c, hc⟩
    simp only at e
    rw [e]; exact hLB _ _
  have hal : alloc dim L₁ L₂ = 2 + dim * dim + dim * dim * IntDotW.alloc dim L₁ L₂ := rfl
  have hTA' := hTA
  have hTB' := hTB
  obtain ⟨-, hTAf, hTAr, -, -⟩ := hTA'
  obtain ⟨-, hTBf, -, -, -⟩ := hTB'
  rw [hra, hca] at hTAf
  rw [hrb, hcb] at hTBf
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfd : Fits w (dim * dim) := hfit.of_le (by omega)
  have hfn : Fits w (f + 2 + dim * dim) := hfit.of_le (by omega)
  have hfa : Fits w (x.regs pa + 2) := hfit.of_le (by omega)
  have hfb : Fits w (x.regs pb + 2) := hfit.of_le (by omega)
  have hTAr' : x.mem (x.regs pa) = dim := by rw [hTAr, hra]
  unfold program
  wram_exec [hf, hTAr']
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x f dim L₁ L₂ TA TB (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hf],
      by wram_simp [hTAr'], by wram_simp [hTAr'], by wram_simp, by wram_simp, by wram_simp [hf],
      by wram_simp, by wram_simp [hf, hTAr']; exact le_rfl, by wram_simp [hf, hTAr']; omega,
      by wram_simp [hf, hTAr'], by wram_simp [hf, hTAr'],
      fun e' he' => absurd he' (Nat.not_lt_zero e'), fun c hc => by wram_simp [hf]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := e) (limit := nsq) (body := body)
    (Inv w x f dim L₁ L₂ TA TB) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hw x hTA hra hca hTB hrb hcb hLA' hLB' hfit) (by omega) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hpa, hpb, hbeta₂, hres₂, -, -, -, -, -, -, hlo, hhi, hc0, hc1, hdone, hmem⟩ := hI₂
  have et : dim * dim * (IntDotW.time dim L₁ L₂ + 16 + 2) =
      dim * dim * (IntDotW.time dim L₁ L₂ + 18) := rfl
  refine ⟨by unfold time; omega, hres₂, fun m' hm' => TupleTransporterW.intMatTableAt_of hlo
    (by rw [hm' f le_rfl (by omega)]; exact hc0) (by rw [hm' (f + 1) (by omega) (by omega)]; exact hc1)
    fun r hr c hc => ?_, by omega, hmem, hbeta₂, hpa, hpb⟩
  have hidx : r * dim + c < dim * dim := by
    have : (r + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hr
    rw [Nat.succ_mul] at this
    omega
  have hdiv : (r * dim + c) / dim = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < dim), Nat.div_eq_of_lt hc,
      Nat.zero_add]
  have hmod : (r * dim + c) % dim = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  obtain ⟨hlo', h⟩ := hdone (r * dim + c) hidx
  rw [hdiv, hmod] at h
  rw [mul_apply_eq_sum_range A B TA TB heA heB ⟨r, hr⟩ ⟨c, hc⟩,
    hm' (f + 2 + (r * dim + c)) (by omega) (by omega)]
  exact h.frame fun c' hc₁ hc₂ => hm' c' (by omega) hc₂

/-- **Product of integer matrices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 65 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {dim L₁ L₂ f : ℕ} {A B : Matrix (Fin dim) (Fin dim) ℤ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hA : IntMatTableAt w x.mem (x.regs (g pa)) A f)
    (hB : IntMatTableAt w x.mem (x.regs (g pb)) B f)
    (hLA : ∀ r c, digitLen w (A r c).natAbs ≤ L₁) (hLB : ∀ r c, digitLen w (B r c).natAbs ≤ L₂)
    (hfit : Fits w (f + alloc dim L₁ L₂)) :
    ∃ y, ExecWithin w (program.rename g) x y (time dim L₁ L₂) ∧ y.regs (g res) = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < y.regs (g frontier) → m' c = y.mem c) →
        IntMatTableAt w m' f (A * B) (y.regs (g frontier))) ∧
      y.regs (g frontier) ≤ f + alloc dim L₁ L₂ ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hA hB hLA hLB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MatMulW

/-! ### Products in `GL_d(ℤ)` with inverses -/

namespace GLMulW

open TupleTransporterW

/-- Bank register: `MatMulW.pa`. -/
abbrev mPa : Fin 74 := 48
/-- Bank register: `MatMulW.pb`. -/
abbrev mPb : Fin 74 := 49
/-- Bank register: `MatMulW.beta`. -/
abbrev mBeta : Fin 74 := 50
/-- Bank register: `MatMulW.frontier`. -/
abbrev mFr : Fin 74 := 51
/-- Bank register: `MatMulW.res`. -/
abbrev mRes : Fin 74 := 52
/-- The address of `g` (`GLPairAt`; preserved). -/
abbrev pa : Fin 74 := 65
/-- The address of `h` (`GLPairAt`; preserved). -/
abbrev pb : Fin 74 := 66
/-- The radix (preserved). -/
abbrev beta : Fin 74 := 67
/-- The frontier. -/
abbrev frontier : Fin 74 := 68
/-- The result: the address of `g h`, the initial frontier. -/
abbrev res : Fin 74 := 69
/-- Scratch. -/
abbrev t : Fin 74 := 70
/-- The address of the matrix of `g h`. -/
abbrev u : Fin 74 := 71
/-- Address scratch. -/
abbrev a : Fin 74 := 72
/-- Constant one. -/
abbrev one : Fin 74 := 73

/-- The matrices `g h` and `h⁻¹ g⁻¹` (`MatMulW`) above two reserved cells, then their pointers. -/
def program : Code .standard 74 := ram[
  one ← #1; res ← frontier; t ← res + one; t ← t + one;
  mPa ← *pa; mPb ← *pb; mBeta ← beta; mFr ← t;
  ⟪MatMulW.program.rename (natBank (by norm_num))⟫;
  t ← mFr; u ← mRes;
  a ← pb + one; mPa ← *a; a ← pa + one; mPb ← *a; mBeta ← beta; mFr ← t;
  ⟪MatMulW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFr; t ← mRes; *res ← u; a ← res + one; *a ← t ]

/-- The instruction bound for dimension `d` and entries of at most `L` digits. -/
def time (d L : ℕ) : ℕ := 2 * MatMulW.time d L L + 21

/-- The cells allocated at the frontier. -/
def alloc (d L : ℕ) : ℕ := 2 + 2 * MatMulW.alloc d L L

/-- **Product in `GL_d(ℤ)`** (refines `g * h`, with `(g h)⁻¹ = h⁻¹ g⁻¹`). For `w ≥ 2`, the radix in
`beta`, elements `g` at `pa` and `h` at `pb` with their inverses (`GLPairAt`) below the frontier
`f`, all four matrices with entries of at most `L` digits, and `f + alloc d L` fitting a word, the
program writes `g h` with its inverse at `f` (`GLPairAt`, two cells, then the tables of `g h` and
`h⁻¹ g⁻¹` by `MatMulW`), leaves `f` in `res`, within `time d L` instructions. The result depends
only on the cells in `[f, frontier)`. Memory below `f` and the registers `beta`, `pa`, `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 74) {dim L f : ℕ} {g h : GL (Fin dim) ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hg : GLPairAt w x.mem (x.regs pa) g f) (hh : GLPairAt w x.mem (x.regs pb) h f)
    (hLg : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLg' : ∀ r c, digitLen w (g⁻¹.1 r c).natAbs ≤ L)
    (hLh : ∀ r c, digitLen w (h.1 r c).natAbs ≤ L)
    (hLh' : ∀ r c, digitLen w (h⁻¹.1 r c).natAbs ≤ L) (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w program x y (time dim L) ∧ y.regs res = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < y.regs frontier → m' c = y.mem c) →
        GLPairAt w m' f (g * h) (y.regs frontier)) ∧
      f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc dim L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hg
  rw [hPB] at hh
  obtain ⟨hgp, hg1, hg2⟩ := hg
  obtain ⟨hhp, hh1, hh2⟩ := hh
  have hal : alloc dim L = 2 + 2 * MatMulW.alloc dim L L := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hfa : Fits w (PA + 1) := hfit.of_le (by omega)
  have hfb : Fits w (PB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hPB, hbeta]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have e₁ : y₁.regs mBeta = radix w := by subst hy₁; wram_simp
  have e₂ : y₁.regs mFr = f + 1 + 1 := by subst hy₁; wram_simp
  have e₃ : IntMatTableAt w y₁.mem (y₁.regs mPa) g.1 (f + 1 + 1) := by
    rw [em₁, show y₁.regs mPa = x.mem PA by subst hy₁; wram_simp]; exact hg1.mono (by omega)
  have e₄ : IntMatTableAt w y₁.mem (y₁.regs mPb) h.1 (f + 1 + 1) := by
    rw [em₁, show y₁.regs mPb = x.mem PB by subst hy₁; wram_simp]; exact hh1.mono (by omega)
  wram_call (MatMulW.exec hw (y₁.comap (natBank (k := 65) (n := 74) (by norm_num)))
      (dim := dim) (L₁ := L) (L₂ := L) (f := f + 1 + 1) (A := g.1) (B := h.1) e₁ e₂ e₃ e₄ hLg hLh
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs mFr = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs mRes = f + 1 + 1 := hres₂
  have hR₂' : ∀ m' : ℕ → ℕ, (∀ c, f + 1 + 1 ≤ c → c < F₁ → m' c = y₂.mem c) →
      IntMatTableAt w m' (f + 1 + 1) (g.1 * h.1) F₁ := by rw [← hF₁]; exact hR₂
  have hhi₂' : F₁ ≤ f + 1 + 1 + MatMulW.alloc dim L L := by rw [← hF₁]; exact hhi₂
  have hlo₂ : f + 1 + 1 + 2 ≤ F₁ := by
    have := (hR₂' y₂.mem fun _ _ _ => rfl).choose_spec.1.2.1
    omega
  have k₂ : ∀ q : Fin 74, 65 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have em₂ : ∀ c < f + 1 + 1, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂pa : y₂.regs pa = PA := by rw [k₂ pa (by decide)]; subst hy₁; wram_simp [hPA]
  have y₂pb : y₂.regs pb = PB := by rw [k₂ pb (by decide)]; subst hy₁; wram_simp [hPB]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have hmPA : y₂.mem (PA + 1) = x.mem (PA + 1) := em₂ _ (by omega)
  have hmPB : y₂.mem (PB + 1) = x.mem (PB + 1) := em₂ _ (by omega)
  wram_exec [hF₁, hres₂', y₂pa, y₂pb, y₂one, hmPA, hmPB, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₁ : y₃.regs mBeta = radix w := by subst hy₃; wram_simp
  have g₂ : y₃.regs mFr = F₁ := by subst hy₃; wram_simp
  have g₃ : IntMatTableAt w y₃.mem (y₃.regs mPa) h⁻¹.1 F₁ := by
    rw [em₃, show y₃.regs mPa = x.mem (PB + 1) by subst hy₃; wram_simp]
    exact (hh2.mono_mem fun c hc => em₂ c (by omega)).mono (by omega)
  have g₄ : IntMatTableAt w y₃.mem (y₃.regs mPb) g⁻¹.1 F₁ := by
    rw [em₃, show y₃.regs mPb = x.mem (PA + 1) by subst hy₃; wram_simp]
    exact (hg2.mono_mem fun c hc => em₂ c (by omega)).mono (by omega)
  wram_call (MatMulW.exec hw (y₃.comap (natBank (k := 65) (n := 74) (by norm_num)))
      (dim := dim) (L₁ := L) (L₂ := L) (f := F₁) (A := h⁻¹.1) (B := g⁻¹.1) g₁ g₂ g₃ g₄ hLh' hLg'
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₄.regs mFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs mRes = F₁ := hres₄
  have hR₄' : ∀ m' : ℕ → ℕ, (∀ c, F₁ ≤ c → c < F₂ → m' c = y₄.mem c) →
      IntMatTableAt w m' F₁ (h⁻¹.1 * g⁻¹.1) F₂ := by rw [← hF₂]; exact hR₄
  have hhi₄' : F₂ ≤ F₁ + MatMulW.alloc dim L L := by rw [← hF₂]; exact hhi₄
  have hlo₄ : F₁ + 2 ≤ F₂ := by
    have := (hR₄' y₄.mem fun _ _ _ => rfl).choose_spec.1.2.1
    omega
  have k₄ : ∀ q : Fin 74, 65 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have em₄ : ∀ c < F₁, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have y₄res : y₄.regs res = f := by
    rw [k₄ res (by decide)]; subst hy₃; wram_simp; rw [k₂ res (by decide)]; subst hy₁; wram_simp [hf]
  have y₄u : y₄.regs u = f + 1 + 1 := by rw [k₄ u (by decide)]; subst hy₃; wram_simp
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by decide)]; subst hy₃; wram_simp [y₂one]
  wram_exec [hF₂, hres₄', y₄res, y₄u, y₄one]
  have reg : ∀ q : Fin 74, 65 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ u → q ≠ a → q ≠ res →
      q ≠ one → y₄.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : q ≠ mPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mPa.val < 65) hq)
    have n₂ : q ≠ mPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mPb.val < 65) hq)
    have n₃ : q ≠ mBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mBeta.val < 65) hq)
    have n₄ : q ≠ mFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : mFr.val < 65) hq)
    rw [k₄ q hq]
    subst hy₃
    wram_simp
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  refine ⟨by unfold time; omega, by wram_simp [y₄res], fun m' hm' => ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_⟩
  · have hm0 : m' f = f + 1 + 1 := by
      rw [hm' f le_rfl (by wram_simp; omega)]
      wram_simp
    have hm1 : m' (f + 1) = F₁ := by
      rw [hm' (f + 1) (by omega) (by wram_simp; omega)]
      wram_simp
    have hmc : ∀ c, f + 1 + 1 ≤ c → c < F₂ → m' c = y₄.mem c := by
      intro c hc₁ hc₂
      rw [hm' c (by omega) (by wram_simp; omega)]
      wram_simp
    refine ⟨by wram_simp; omega, ?_, ?_⟩
    · rw [hm0, Units.val_mul]
      refine (hR₂' m' fun c hc₁ hc₂ => ?_).mono (by wram_simp; omega)
      rw [hmc c hc₁ (by omega), em₄ c (by omega)]
    · rw [hm1, mul_inv_rev, Units.val_mul]
      refine (hR₄' m' fun c hc₁ hc₂ => ?_).mono (by wram_simp; exact le_rfl)
      exact hmc c (by omega) hc₂
  · wram_simp
    rw [hmem₄ c (by omega), em₃, em₂ c (by omega)]
  · wram_simp
    rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  · wram_simp
    rw [reg pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
  · wram_simp
    rw [reg pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]

/-- **Product in `GL_d(ℤ)` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 74 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim L f : ℕ} {g h : GL (Fin dim) ℤ}
    (hbeta : x.regs (gr beta) = radix w) (hf : x.regs (gr frontier) = f)
    (hg : GLPairAt w x.mem (x.regs (gr pa)) g f) (hh : GLPairAt w x.mem (x.regs (gr pb)) h f)
    (hLg : ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hLg' : ∀ r c, digitLen w (g⁻¹.1 r c).natAbs ≤ L)
    (hLh : ∀ r c, digitLen w (h.1 r c).natAbs ≤ L)
    (hLh' : ∀ r c, digitLen w (h⁻¹.1 r c).natAbs ≤ L) (hfit : Fits w (f + alloc dim L)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L) ∧ y.regs (gr res) = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < y.regs (gr frontier) → m' c = y.mem c) →
        GLPairAt w m' f (g * h) (y.regs (gr frontier))) ∧
      f + 2 ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc dim L ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr pb) = x.regs (gr pb) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hbeta hf hg hh hLg hLg' hLh hLh' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GLMulW

/-! ### The identity of `GL_d(ℤ)` -/

namespace GLOneW

open TupleTransporterW

/-- The dimension `d` (preserved). -/
abbrev dd : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- The result: the address of the identity record, the initial frontier. -/
abbrev res : Fin 16 := 2
/-- The address of the integer `0`. -/
abbrev z : Fin 16 := 3
/-- The address of the integer `1`. -/
abbrev o : Fin 16 := 4
/-- The address of the table. -/
abbrev tb : Fin 16 := 5
/-- The address of the first entry pointer. -/
abbrev vals : Fin 16 := 6
/-- `d²`. -/
abbrev nsq : Fin 16 := 7
/-- The entry index. -/
abbrev e : Fin 16 := 8
/-- The row index. -/
abbrev i : Fin 16 := 9
/-- The column index. -/
abbrev j : Fin 16 := 10
/-- Address scratch. -/
abbrev a : Fin 16 := 11
/-- Scratch. -/
abbrev t : Fin 16 := 12
/-- Constant one. -/
abbrev one : Fin 16 := 13
/-- Constant zero. -/
abbrev zero : Fin 16 := 14

/-- The pointer of the entry `e`: to `1` on the diagonal and to `0` elsewhere. -/
def body : Code .standard 16 := ram[
  i ← e / dd; j ← e % dd; a ← vals + e;
  if i = j then [ *a ← o ] else [ *a ← z ]; e ← e + one ]

/-- All entries. -/
def loop : Code .standard 16 := .loop (.lt e nsq) body

/-- The record (two cells), the integers `0` and `1`, and the table of the identity matrix, shared
by `1` and `1⁻¹`. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; res ← frontier; z ← res + one; z ← z + one;
  *z ← zero; t ← z + one; *t ← zero; o ← z + one; o ← o + one;
  *o ← zero; t ← o + one; *t ← one; t ← t + one; *t ← one; tb ← t + one;
  *tb ← dd; t ← tb + one; *t ← dd; vals ← t + one; nsq ← dd * dd; e ← #0; ⟪loop⟫;
  *res ← tb; t ← res + one; *t ← tb; frontier ← vals + nsq ]

/-- The instruction bound for dimension `d`. -/
def time (d : ℕ) : ℕ := d * d * 9 + 30

/-- The cells allocated at the frontier. -/
def alloc (d : ℕ) : ℕ := 9 + d * d

/-- The entry pointers of the identity table. -/
def ptr (d Z O k : ℕ) : ℕ := if k / d = k % d then O else Z

/-- The invariant after `k` entries. -/
def Inv (D V Z O : ℕ) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 16) : Prop :=
  y.regs dd = D ∧ y.regs vals = V ∧ y.regs z = Z ∧ y.regs o = O ∧ y.regs nsq = D * D ∧
    y.regs one = 1 ∧ (∀ k' < k, y.mem (V + k') = ptr D Z O k') ∧
    ∀ c, ¬(V ≤ c ∧ c < V + k) → y.mem c = m₀ c

/-- One entry. -/
theorem body_step {w D V Z O : ℕ} {m₀ : ℕ → ℕ} (hfit : Fits w (V + D * D)) (y : Data 16)
    (hy : Inv D V Z O m₀ (y.regs e) y) (hlt : y.regs e < D * D) :
    ∃ z', ExecWithin w body y z' 7 ∧ Inv D V Z O m₀ (y.regs e + 1) z' ∧
      z'.regs e = y.regs e + 1 := by
  obtain ⟨hd, hv, hz, ho, hn, hone, hdone, hrest⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs e = k := ⟨_, rfl⟩
  rw [hk] at hdone hrest hlt ⊢
  have hd0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0; simp at hlt
    · exact h0
  have hf1 : Fits w (k / D) := hfit.of_le (by have := Nat.div_le_self k D; omega)
  have hf2 : Fits w (k % D) := hfit.of_le (by have := Nat.mod_le k D; omega)
  have hf3 : Fits w (V + k) := hfit.of_le (by omega)
  have hf4 : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := ptr D Z O) hdone hrest rfl
  by_cases hij : k / D = k % D
  · have hp : ptr D Z O k = O := by rw [ptr, ite_eq_left hij]
    rw [hp] at hc' hr'
    unfold body
    wram_exec [hk, hd, hv, hij, ho, hone]
    exact ⟨⟨by wram_simp [hd], by wram_simp [hv], by wram_simp [hz], by wram_simp [ho],
      by wram_simp [hn], by wram_simp [hone], hc', hr'⟩, by wram_simp⟩
  · have hp : ptr D Z O k = Z := by rw [ptr, ite_eq_right hij]
    rw [hp] at hc' hr'
    unfold body
    wram_exec [hk, hd, hv, hz, hone]
    exact ⟨⟨by wram_simp [hd], by wram_simp [hv], by wram_simp [hz], by wram_simp [ho],
      by wram_simp [hn], by wram_simp [hone], hc', hr'⟩, by wram_simp⟩

/-- **The identity of `GL_d(ℤ)`.** For `w ≥ 2`, `d` in `dd` and `f + alloc d` fitting a word, the
program writes the identity with its inverse at `f` (`GLPairAt`; one table, the integers `0` and
`1` shared by its entries), leaves `f` in `res` and advances the frontier to `f + alloc d`, within
`time d` instructions. The result depends only on the cells in `[f, f + alloc d)`. Memory below `f`
and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {dim f : ℕ} (hd : x.regs dd = dim)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w program x y (time dim) ∧ y.regs res = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < f + alloc dim → m' c = y.mem c) →
        GLPairAt w m' f (1 : GL (Fin dim) ℤ) (f + alloc dim)) ∧
      y.regs frontier = f + alloc dim ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs dd = dim := by
  have hal : alloc dim = 9 + dim * dim := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfs : ∀ k ≤ 9, Fits w (f + k) := fun k hk => hfit.of_le (by omega)
  have h₁ := hfs 1 (by omega)
  have h₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have h₃ : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₅ : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₆ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₇ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₈ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₉ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hdd : Fits w (dim * dim) := hfit.of_le (by omega)
  have hend : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + dim * dim) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hd]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  set V := f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 with hV
  have hI₁ : Inv dim V (f + 1 + 1) (f + 1 + 1 + 1 + 1) y₁.mem (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    exact ⟨by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp, by wram_simp [hd],
      by wram_simp, fun k hk => absurd hk (Nat.not_lt_zero k), fun c _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, -, -, ho₂, hdone₂, hrest₂⟩, -⟩ := ExecWithin.loop_count (index := e)
    (limit := nsq) (body := body) (Inv dim V (f + 1 + 1) (f + 1 + 1 + 1 + 1) y₁.mem)
    (fun y hy => hy.2.2.2.2.1) (body_step (hfit.of_le (by omega))) (by omega) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have y₂res : y₂.regs res = f := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have y₂tb : y₂.regs tb = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have y₂vals : y₂.regs vals = V := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have y₂nsq : y₂.regs nsq = dim * dim := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hd]
  have y₂dd : y₂.regs dd = dim := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hd]
  have em₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by subst hy₁; wram_simp
  have hc₁ : y₁.mem (f + 2) = 0 ∧ y₁.mem (f + 3) = 0 ∧ y₁.mem (f + 4) = 0 ∧
      y₁.mem (f + 5) = 1 ∧ y₁.mem (f + 6) = 1 ∧ y₁.mem (f + 7) = dim ∧ y₁.mem (f + 8) = dim := by
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  obtain ⟨c2, c3, c4, c5, c6, c7, c8⟩ := hc₁
  wram_exec [y₂res, ho₂, y₂tb, y₂vals, y₂nsq]
  refine ⟨by unfold time; omega, by wram_simp [y₂res], fun m' hm' => ?_, by wram_simp; omega,
    fun c hc => ?_, by wram_simp [y₂dd]⟩
  · have hm : ∀ c, f + 2 ≤ c → c < f + alloc dim → m' c = y₂.mem c := by
      intro c hc₁ hc₂
      rw [hm' c (by omega) hc₂]
      wram_simp
    have hm0 : m' f = f + 7 := by rw [hm' f le_rfl (by omega)]; wram_simp
    have hm1 : m' (f + 1) = f + 7 := by rw [hm' (f + 1) (by omega) (by omega)]; wram_simp
    have hmy : ∀ c, f + 2 ≤ c → c < V → m' c = y₁.mem c := fun c h₁ h₂ => by
      rw [hm c h₁ (by omega), hrest₂ c (by omega)]
    have hZ : IntAt w m' (f + 2) 0 (f + alloc dim) :=
      intAt_zero_of (by rw [hmy _ le_rfl (by omega), c2]) (by rw [hmy _ (by omega) (by omega), c3])
        (by omega)
    have hO : IntAt w m' (f + 4) 1 (f + alloc dim) := by
      refine ⟨by rw [hmy _ (by omega) (by omega), c4]; rfl,
        ⟨holds_one_of hw (by rw [hmy _ (by omega) (by omega), c5])
          (by rw [hmy _ (by omega) (by omega), c6]), ?_⟩⟩
      unfold blockEnd
      rw [Int.natAbs_one, digitLen_one_of_two_le hw]
      omega
    have hT : IntMatTableAt w m' (f + 7) (1 : GL (Fin dim) ℤ).1 (f + alloc dim) := by
      refine TupleTransporterW.intMatTableAt_of (by omega)
        (by rw [hmy _ (by omega) (by omega), c7]) (by rw [hmy _ (by omega) (by omega), c8])
        fun r hr c hc => ?_
      have hidx : r * dim + c < dim * dim := by
        have : (r + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hr
        rw [Nat.succ_mul] at this
        omega
      have hdiv : (r * dim + c) / dim = r := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < dim), Nat.div_eq_of_lt hc,
          Nat.zero_add]
      have hmod : (r * dim + c) % dim = c := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      have hcell : m' (f + 7 + 2 + (r * dim + c)) = ptr dim (f + 1 + 1) (f + 1 + 1 + 1 + 1)
          (r * dim + c) := by
        rw [hm _ (by omega) (by omega), show f + 7 + 2 + (r * dim + c) = V + (r * dim + c) by omega]
        exact hdone₂ _ hidx
      rw [hcell, ptr, hdiv, hmod, Units.val_one, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact hO
      · rw [ite_eq_right hrc, ite_eq_right fun h => hrc (Fin.ext_iff.1 h)]
        exact hZ
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm0]; exact hT
    · rw [hm1, inv_one]; exact hT
  · wram_simp
    rw [hrest₂ c (by omega), em₁ c hc]

/-- **The identity on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim f : ℕ} (hd : x.regs (gr dd) = dim) (hf : x.regs (gr frontier) = f)
    (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim) ∧ y.regs (gr res) = f ∧
      (∀ m' : ℕ → ℕ, (∀ c, f ≤ c → c < f + alloc dim → m' c = y.mem c) →
        GLPairAt w m' f (1 : GL (Fin dim) ℤ) (f + alloc dim)) ∧
      y.regs (gr frontier) = f + alloc dim ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr dd) = dim ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hd hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end GLOneW

/-! ### Lists of elements with inverses, and records that avoid an array -/

namespace TupleTransporterW

/-- A list of elements of `GL_d(ℤ)` with their inverses at `q`: the length at `q`, then pointers to
the elements (`GLPairAt`), all below `f`. -/
def GLPairListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {d : ℕ} (l : List (GL (Fin d) ℤ)) (f : ℕ) :
    Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), GLPairAt w m (m (q + 1 + k)) l[k] f

/-- **Frame.** A list below `f` stays valid when memory below `f` is unchanged. -/
theorem GLPairListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {q f d : ℕ} {l : List (GL (Fin d) ℤ)}
    (h : GLPairListAt w m q l f) (hm : ∀ a < f, m' a = m a) : GLPairListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list valid. -/
theorem GLPairListAt.mono {w : ℕ} {m : ℕ → ℕ} {q f d : ℕ} {l : List (GL (Fin d) ℤ)}
    (h : GLPairListAt w m q l f) {f' : ℕ} (hf : f ≤ f') : GLPairListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- An element with its inverse at `p` whose record lies outside the array `[V, A)` and which
depends only on the cells outside `[V, A)` below `F`: it stays valid when the array is written. -/
def GLRobust (w : ℕ) (m : ℕ → ℕ) (V A p : ℕ) {d : ℕ} (g : GL (Fin d) ℤ) (F : ℕ) : Prop :=
  (p + 1 < V ∨ A ≤ p) ∧ p + 1 < F ∧
    ∀ m' : ℕ → ℕ, (∀ c, (c < V ∨ A ≤ c) → c < F → m' c = m c) → GLPairAt w m' p g F

section Robust

variable {w : ℕ} {m m' : ℕ → ℕ} {V A p F : ℕ} {d : ℕ} {g : GL (Fin d) ℤ}

/-- A robust record is a record. -/
theorem GLRobust.toGLPairAt (h : GLRobust w m V A p g F) : GLPairAt w m p g F :=
  h.2.2 m fun _ _ _ => rfl

/-- Writing in the array keeps a robust record. -/
theorem GLRobust.of_eqOn (h : GLRobust w m V A p g F)
    (hm : ∀ c, (c < V ∨ A ≤ c) → c < F → m' c = m c) : GLRobust w m' V A p g F :=
  ⟨h.1, h.2.1, fun m'' hm'' => h.2.2 m'' fun c hc₁ hc₂ => (hm'' c hc₁ hc₂).trans (hm c hc₁ hc₂)⟩

/-- Writing above `F` and raising the bound keeps a robust record. -/
theorem GLRobust.of_below (h : GLRobust w m V A p g F) (hm : ∀ c < F, m' c = m c) {F' : ℕ}
    (hF : F ≤ F') : GLRobust w m' V A p g F' :=
  ⟨h.1, by have := h.2.1; omega, fun m'' hm'' => (h.2.2 m'' fun c hc₁ hc₂ =>
    (hm'' c hc₁ (by omega)).trans (hm c hc₂)).mono hF⟩

/-- A record below `f ≤ V` is robust. -/
theorem GLRobust.of_lt {f : ℕ} (h : GLPairAt w m p g f) (hfV : f ≤ V) (hfF : f ≤ F) :
    GLRobust w m V A p g F :=
  ⟨Or.inl (by have := h.1; omega), by have := h.1; omega, fun m'' hm'' =>
    (h.mono_mem fun c hc => hm'' c (Or.inl (by omega)) (by omega)).mono hfF⟩

/-- A record built in `[F₀, F)` with `A ≤ F₀` is robust. -/
theorem GLRobust.of_fresh {F₀ : ℕ} (hA : A ≤ F₀) (hp : F₀ = p) (hpF : p + 1 < F)
    (h : ∀ m' : ℕ → ℕ, (∀ c, F₀ ≤ c → c < F → m' c = m c) → GLPairAt w m' p g F) :
    GLRobust w m V A p g F :=
  ⟨Or.inr (by omega), hpF, fun m'' hm'' => h m'' fun c hc₁ hc₂ => hm'' c (Or.inr (by omega)) hc₂⟩

end Robust

end TupleTransporterW

/-! ### Evaluating straight-line programs on elements with inverses -/

namespace SLPEvalGLW

open Algorithm TupleTransporterW

/-- Bank register: `GLMulW.pa`. -/
abbrev gPa : Fin 98 := 65
/-- Bank register: `GLMulW.pb`. -/
abbrev gPb : Fin 98 := 66
/-- Bank register: `GLMulW.beta`. -/
abbrev gBeta : Fin 98 := 67
/-- Bank register: `GLMulW.frontier`. -/
abbrev gFr : Fin 98 := 68
/-- Bank register: `GLMulW.res`. -/
abbrev gRes : Fin 98 := 69
/-- Bank register: `GLOneW.dd`. -/
abbrev oDd : Fin 98 := 0
/-- Bank register: `GLOneW.frontier`. -/
abbrev oFr : Fin 98 := 1
/-- Bank register: `GLOneW.res`. -/
abbrev oRes : Fin 98 := 2
/-- The address of the generators (`GLPairListAt`; preserved). -/
abbrev pg : Fin 98 := 74
/-- The address of the program (`SLPAt`; preserved). -/
abbrev pp : Fin 98 := 75
/-- The dimension (preserved). -/
abbrev dd : Fin 98 := 76
/-- The radix (preserved). -/
abbrev beta : Fin 98 := 77
/-- The frontier. -/
abbrev frontier : Fin 98 := 78
/-- The result: the address of the value of the program. -/
abbrev res : Fin 98 := 79
/-- The address of the values array. -/
abbrev resv : Fin 98 := 80
/-- The number of generators. -/
abbrev ns : Fin 98 := 81
/-- The number of instructions. -/
abbrev len : Fin 98 := 82
/-- The address of the words of the current instruction. -/
abbrev q : Fin 98 := 83
/-- The index of the current instruction. -/
abbrev kk : Fin 98 := 84
/-- The address of the identity. -/
abbrev idp : Fin 98 := 85
/-- The address of the first pointer of the values array. -/
abbrev vals1 : Fin 98 := 86
/-- The address of the first pointer of the generators. -/
abbrev pg1 : Fin 98 := 87
/-- The tag of the current instruction. -/
abbrev tag : Fin 98 := 88
/-- First argument, then operand pointer. -/
abbrev a : Fin 98 := 89
/-- Second argument, then operand pointer. -/
abbrev b : Fin 98 := 90
/-- The address of the value of the current instruction. -/
abbrev v : Fin 98 := 91
/-- Constant zero. -/
abbrev zero : Fin 98 := 92
/-- Constant one. -/
abbrev one : Fin 98 := 93
/-- Constant two. -/
abbrev two : Fin 98 := 94
/-- Constant three. -/
abbrev three : Fin 98 := 95
/-- The address of the last value computed (the identity before the first instruction). -/
abbrev last : Fin 98 := 96
/-- Scratch. -/
abbrev t : Fin 98 := 97

/-- The address of the value `j` held in `r`: the pointer at `vals1 + j` for `j < kk`, and the
identity otherwise. -/
def fetch (r : Fin 98) : Code .standard 98 := ram[
  if r < kk then [ r ← vals1 + r; r ← *r ] else [ r ← idp ] ]

/-- `gen i`: the record of the generator `i` (shared), or the identity. -/
def genCase : Code .standard 98 := ram[
  a ← q + one; a ← *a; if a < ns then [ a ← pg1 + a; v ← *a ] else [ v ← idp ]; q ← q + two ]

/-- `mul j k`: the product of the values `j` and `k` (`GLMulW`) at the frontier. -/
def mulCase : Code .standard 98 := ram[
  a ← q + one; a ← *a; b ← q + two; b ← *b; ⟪fetch a⟫; gPa ← a; ⟪fetch b⟫; gPb ← b;
  gBeta ← beta; gFr ← frontier; ⟪GLMulW.program.rename (natBank (by norm_num))⟫;
  v ← gRes; frontier ← gFr; q ← q + three ]

/-- `inv j`: a new record at the frontier with the two pointers of the value `j` swapped. -/
def invCase : Code .standard 98 := ram[
  a ← q + one; a ← *a; ⟪fetch a⟫; v ← frontier; b ← a + one; b ← *b; *v ← b; b ← *a;
  t ← v + one; *t ← b; frontier ← v + two; q ← q + two ]

/-- Run the case of the tag of the current instruction. -/
def dispatch : Code .standard 98 := ram[
  tag ← *q;
  if tag = zero then [ ⟪genCase⟫ ] else [ if tag = one then [ ⟪mulCase⟫ ] else [ ⟪invCase⟫ ] ] ]

/-- One instruction: its value, stored in the values array and in `last`. -/
def body : Code .standard 98 := ram[ ⟪dispatch⟫; a ← vals1 + kk; *a ← v; last ← v; kk ← kk + one ]

/-- All instructions. -/
def loop : Code .standard 98 := .loop (.lt kk len) body

/-- The identity (`GLOneW`), the values array after it, the instructions, and the last value. -/
def program : Code .standard 98 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; oDd ← dd; oFr ← frontier;
  ⟪GLOneW.program.rename (natBank (by norm_num))⟫;
  idp ← oRes; frontier ← oFr; ns ← *pg; pg1 ← pg + one; len ← *pp; q ← pp + one;
  resv ← frontier; *resv ← len; vals1 ← resv + one; frontier ← vals1 + len; kk ← #0;
  last ← idp; ⟪loop⟫; res ← last ]

/-- The instruction bound of one case dispatch. -/
def dispatchTime (d L : ℕ) : ℕ := GLMulW.time d L + 21

/-- The instruction bound of one instruction. -/
def bodyTime (d L : ℕ) : ℕ := dispatchTime d L + 4

/-- The instruction bound of the evaluation of `n` instructions. -/
def time (d L n : ℕ) : ℕ := n * (bodyTime d L + 2) + GLOneW.time d + 21

/-- The cells allocated at the frontier. -/
def alloc (d L n : ℕ) : ℕ := GLOneW.alloc d + 1 + n + n * GLMulW.alloc d L

/-- **Operand.** -/
theorem fetch_exec {w : ℕ} (r : Fin 98) (_h₁ : kk ≠ r) (_h₂ : vals1 ≠ r) (_h₃ : idp ≠ r)
    (y : Data 98) {dim : ℕ} {acc : List (GL (Fin dim) ℤ)} {F V I j Vs As : ℕ}
    (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1) (hI : y.regs idp = I)
    (hj : y.regs r = j)
    (hacc : ∀ i (hi : i < acc.length), GLRobust w y.mem Vs As (y.mem (V + 1 + i)) acc[i] F)
    (hid : GLRobust w y.mem Vs As I (1 : GL (Fin dim) ℤ) F)
    (hfit : Fits w (V + 1 + acc.length)) :
    ∃ p, GLRobust w y.mem Vs As p (acc.getD j 1) F ∧ ExecWithin w (fetch r) y (y.set r p) 3 := by
  by_cases hjl : j < acc.length
  · refine ⟨y.mem (V + 1 + j), by rw [List.getD_eq_getElem _ _ hjl]; exact hacc j hjl, ?_⟩
    have hf : Fits w (V + 1 + j) := hfit.of_le (by omega)
    unfold fetch
    wram_exec [hkk, hV, hj]
    exact Data.set_set _ _ _ _
  · refine ⟨I, by rw [List.getD_eq_default _ _ (by omega)]; exact hid, ?_⟩
    unfold fetch
    wram_exec [hkk, hj, hI]

/-- **`gen i`.** -/
theorem genCase_exec {w : ℕ} (y : Data 98) {dim : ℕ} {S : List (GL (Fin dim) ℤ)}
    {F I Q G i Vs As : ℕ} (hq : y.regs q = Q) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hns : y.regs ns = S.length) (hpg1 : y.regs pg1 = G + 1)
    (hI : y.regs idp = I) (harg : y.mem (Q + 1) = i)
    (hS : ∀ k (hk : k < S.length), GLRobust w y.mem Vs As (y.mem (G + 1 + k)) S[k] F)
    (hid : GLRobust w y.mem Vs As I (1 : GL (Fin dim) ℤ) F) (hfQ : Fits w (Q + 2))
    (hfG : Fits w (G + 1 + S.length)) :
    ∃ z, ExecWithin w genCase y z 6 ∧ z.mem = y.mem ∧ z.regs q = Q + 2 ∧
      GLRobust w y.mem Vs As (z.regs v) (S.getD i 1) F ∧
      ∀ r : Fin 98, r ≠ a → r ≠ v → r ≠ q → z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  have hfi : i < S.length → Fits w (G + 1 + i) := fun h => hfG.of_le (by omega)
  unfold genCase
  wram_exec [hq, hone, harg, hns, hpg1, hI, htwo]
  · refine ⟨rfl, by wram_simp, ?_, fun r h₁ h₂ h₃ => by wram_simp⟩
    wram_simp
    rw [List.getD_eq_getElem _ _ hc]
    exact hS i hc
  · refine ⟨rfl, by wram_simp, ?_, fun r h₁ h₂ h₃ => by wram_simp⟩
    wram_simp
    rw [List.getD_eq_default _ _ (by omega)]
    exact hid

/-- An entry read with a default is the default or a member. -/
theorem getD_eq_or_mem {α : Type*} (l : List α) (j : ℕ) (d : α) :
    l.getD j d = d ∨ l.getD j d ∈ l := by
  by_cases h : j < l.length
  · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · left; exact List.getD_eq_default _ _ (by omega)

/-- **`mul j k`.** -/
theorem mulCase_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 98) {dim L : ℕ}
    {acc : List (GL (Fin dim) ℤ)} {F V I Q j l Vs As : ℕ} (hAs : As ≤ F) (hq : y.regs q = Q)
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hthree : y.regs three = 3)
    (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1) (hI : y.regs idp = I)
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (harg₁ : y.mem (Q + 1) = j) (harg₂ : y.mem (Q + 2) = l)
    (hacc : ∀ i (hi : i < acc.length), GLRobust w y.mem Vs As (y.mem (V + 1 + i)) acc[i] F)
    (hid : GLRobust w y.mem Vs As I (1 : GL (Fin dim) ℤ) F)
    (hL : ∀ g : GL (Fin dim) ℤ, (g = 1 ∨ g ∈ acc) →
      ∀ r c, digitLen w (g.1 r c).natAbs ≤ L ∧ digitLen w (g⁻¹.1 r c).natAbs ≤ L)
    (hfQ : Fits w (Q + 3)) (hfV : Fits w (V + 1 + acc.length))
    (hfF : Fits w (F + GLMulW.alloc dim L)) :
    ∃ z, ExecWithin w mulCase y z (GLMulW.time dim L + 17) ∧ z.regs q = Q + 3 ∧ z.regs v = F ∧
      F + 2 ≤ z.regs frontier ∧ z.regs frontier ≤ F + GLMulW.alloc dim L ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      GLRobust w z.mem Vs As F (acc.getD j 1 * acc.getD l 1) (z.regs frontier) ∧
      ∀ r : Fin 98, 74 ≤ r.val → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier →
        z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  have hf2 : Fits w (Q + 2) := hfQ.of_le (by omega)
  unfold mulCase
  wram_exec [hq, hone, htwo, harg₁, harg₂]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs kk = acc.length := by subst hy₁; wram_simp [hkk]
  have e₂ : y₁.regs vals1 = V + 1 := by subst hy₁; wram_simp [hV]
  have e₃ : y₁.regs idp = I := by subst hy₁; wram_simp [hI]
  have e₄ : y₁.regs a = j := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨p₁, hp₁, hrun₁⟩ := fetch_exec a (by decide) (by decide) (by decide) y₁ e₁ e₂ e₃ e₄
    (by rw [em₁]; exact hacc) (by rw [em₁]; exact hid) hfV
  rw [em₁] at hp₁
  subst hy₁
  refine WP.of_execWithin hrun₁ ?_
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have e₅ : y₂.regs kk = acc.length := by subst hy₂; wram_simp [hkk]
  have e₆ : y₂.regs vals1 = V + 1 := by subst hy₂; wram_simp [hV]
  have e₇ : y₂.regs idp = I := by subst hy₂; wram_simp [hI]
  have e₈ : y₂.regs b = l := by subst hy₂; wram_simp
  have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
  obtain ⟨p₂, hp₂, hrun₂⟩ := fetch_exec b (by decide) (by decide) (by decide) y₂ e₅ e₆ e₇ e₈
    (by rw [em₂]; exact hacc) (by rw [em₂]; exact hid) hfV
  rw [em₂] at hp₂
  subst hy₂
  refine WP.of_execWithin hrun₂ ?_
  wram_exec [hF, hbeta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rfl
  have e₉ : x₃.regs gPa = p₁ := by subst hx₃; wram_simp
  have e₁₀ : x₃.regs gPb = p₂ := by subst hx₃; wram_simp
  have e₁₁ : x₃.regs gFr = F := by subst hx₃; wram_simp
  have e₁₂ : x₃.regs gBeta = radix w := by subst hx₃; wram_simp
  have g₃ : ∀ r : Fin 98, 74 ≤ r.val → r ≠ a → r ≠ b → x₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ gPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gPa.val < 74) hr)
    have n₂ : r ≠ gPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gPb.val < 74) hr)
    have n₃ : r ≠ gFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gFr.val < 74) hr)
    have n₄ : r ≠ gBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gBeta.val < 74) hr)
    subst hx₃
    wram_simp
  have hLj := hL _ (getD_eq_or_mem acc j 1)
  have hLl := hL _ (getD_eq_or_mem acc l 1)
  wram_call (GLMulW.exec hw (x₃.comap (natBank (k := 74) (n := 98) (by norm_num)))
      (dim := dim) (L := L) (f := F) (g := acc.getD j 1) (h := acc.getD l 1) e₁₂ e₁₁
      (by show GLPairAt w x₃.mem (x₃.regs gPa) _ F; rw [e₉, em₃]; exact hp₁.toGLPairAt)
      (by show GLPairAt w x₃.mem (x₃.regs gPb) _ F; rw [e₁₀, em₃]; exact hp₂.toGLPairAt)
      (fun r c => (hLj r c).1) (fun r c => (hLj r c).2) (fun r c => (hLl r c).1)
      (fun r c => (hLl r c).2) hfF)
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hP₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  have hres₃' : y₃.regs gRes = F := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs gFr = F' := ⟨_, rfl⟩
  have hP₃' : ∀ m' : ℕ → ℕ, (∀ c, F ≤ c → c < F₃ → m' c = y₃.mem c) →
      GLPairAt w m' F (acc.getD j 1 * acc.getD l 1) F₃ := by rw [← hF₃]; exact hP₃
  have hlo₃' : F + 2 ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F + GLMulW.alloc dim L := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin 98, 74 ≤ r.val → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r (natBank_ne _ hr)
  have y₃q : y₃.regs q = Q := by
    rw [k₃ q (by decide), g₃ q (by decide) (by decide) (by decide), hq]
  have y₃three : y₃.regs three = 3 := by
    rw [k₃ three (by decide), g₃ three (by decide) (by decide) (by decide), hthree]
  wram_exec [hres₃', hF₃, y₃q, y₃three]
  refine ⟨by wram_simp, by wram_simp, by wram_simp; exact hlo₃', by wram_simp; exact hhi₃',
    fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · show y₃.mem c = y.mem c
    rw [hmem₃ c hc, em₃]
  · wram_simp
    exact GLRobust.of_fresh hAs rfl (by omega) hP₃'
  · wram_simp
    rw [k₃ r hr, g₃ r hr h₁ h₂]

/-- **`inv j`.** -/
theorem invCase_exec {w : ℕ} (y : Data 98) {dim : ℕ} {acc : List (GL (Fin dim) ℤ)}
    {F V I Q j Vs As : ℕ} (hAs : As ≤ F) (hq : y.regs q = Q) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1)
    (hI : y.regs idp = I) (hF : y.regs frontier = F) (harg : y.mem (Q + 1) = j)
    (hacc : ∀ i (hi : i < acc.length), GLRobust w y.mem Vs As (y.mem (V + 1 + i)) acc[i] F)
    (hid : GLRobust w y.mem Vs As I (1 : GL (Fin dim) ℤ) F) (hfQ : Fits w (Q + 2))
    (hfV : Fits w (V + 1 + acc.length)) (hfF : Fits w (F + 2)) :
    ∃ z, ExecWithin w invCase y z 14 ∧ z.regs q = Q + 2 ∧ z.regs v = F ∧
      z.regs frontier = F + 2 ∧ (∀ c < F, z.mem c = y.mem c) ∧
      GLRobust w z.mem Vs As F (acc.getD j 1)⁻¹ (F + 2) ∧
      ∀ r : Fin 98, 74 ≤ r.val → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier → r ≠ t →
        z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  unfold invCase
  wram_exec [hq, hone, harg]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs kk = acc.length := by subst hy₁; wram_simp [hkk]
  have e₂ : y₁.regs vals1 = V + 1 := by subst hy₁; wram_simp [hV]
  have e₃ : y₁.regs idp = I := by subst hy₁; wram_simp [hI]
  have e₄ : y₁.regs a = j := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨p₁, hp₁, hrun₁⟩ := fetch_exec a (by decide) (by decide) (by decide) y₁ e₁ e₂ e₃ e₄
    (by rw [em₁]; exact hacc) (by rw [em₁]; exact hid) hfV
  rw [em₁] at hp₁
  subst hy₁
  refine WP.of_execWithin hrun₁ ?_
  obtain ⟨hpos, hpF, hrob⟩ := hp₁
  have hfp : Fits w (p₁ + 1) := hfF.of_le (by omega)
  have hfF1 : Fits w (F + 1) := hfF.of_le (by omega)
  wram_exec [hF, hone, htwo, hq]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, fun c hc => by wram_simp, ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp⟩
  · refine ⟨Or.inr hAs, by omega, fun m' hm' => ?_⟩
    wram_simp at hm'
    have hm0 : m' F = y.mem (p₁ + 1) := by
      rw [hm' F (Or.inr hAs) (by omega)]
      wram_simp
    have hm1 : m' (F + 1) = y.mem p₁ := by
      rw [hm' (F + 1) (Or.inr (by omega)) (by omega)]
      wram_simp
    have hG := hrob m' fun c hc₁ hc₂ => by
      rw [hm' c hc₁ (by omega)]
      wram_simp
    obtain ⟨-, hG1, hG2⟩ := hG
    have hp0 : m' p₁ = y.mem p₁ := by
      rw [hm' p₁ (by omega) (by omega)]
      wram_simp
    have hp1 : m' (p₁ + 1) = y.mem (p₁ + 1) := by
      rw [hm' (p₁ + 1) (by omega) (by omega)]
      wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm0, ← hp1]; exact hG2.mono (by omega)
    · rw [hm1, inv_inv, ← hp0]; exact hG1.mono (by omega)

/-- **One instruction.** -/
theorem dispatch_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 98) {dim L : ℕ}
    {S acc : List (GL (Fin dim) ℤ)} {F V I Q G Vs As : ℕ} (ins : SLPInstr) (hAs : As ≤ F)
    (hq : y.regs q = Q) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hthree : y.regs three = 3) (hns : y.regs ns = S.length)
    (hpg1 : y.regs pg1 = G + 1) (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1)
    (hI : y.regs idp = I) (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hwords : ∀ ℓ < (slpInstrWords ins).length, y.mem (Q + ℓ) = (slpInstrWords ins).getD ℓ 0)
    (hS : ∀ k (hk : k < S.length), GLRobust w y.mem Vs As (y.mem (G + 1 + k)) S[k] F)
    (hacc : ∀ i (hi : i < acc.length), GLRobust w y.mem Vs As (y.mem (V + 1 + i)) acc[i] F)
    (hid : GLRobust w y.mem Vs As I (1 : GL (Fin dim) ℤ) F)
    (hL : ∀ g : GL (Fin dim) ℤ, (g = 1 ∨ g ∈ acc) →
      ∀ r c, digitLen w (g.1 r c).natAbs ≤ L ∧ digitLen w (g⁻¹.1 r c).natAbs ≤ L)
    (hfQ : Fits w (Q + (slpInstrWords ins).length)) (hfG : Fits w (G + 1 + S.length))
    (hfV : Fits w (V + 1 + acc.length)) (hfF : Fits w (F + GLMulW.alloc dim L)) :
    ∃ z, ExecWithin w dispatch y z (dispatchTime dim L) ∧
      z.regs q = Q + (slpInstrWords ins).length ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + GLMulW.alloc dim L ∧ (∀ c < F, z.mem c = y.mem c) ∧
      GLRobust w z.mem Vs As (z.regs v) (SLP.step S acc ins) (z.regs frontier) ∧
      ∀ r : Fin 98, 74 ≤ r.val → r ≠ tag → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier →
        r ≠ t → z.regs r = y.regs r := by
  have hal2 : 2 ≤ GLMulW.alloc dim L := by unfold GLMulW.alloc; omega
  cases ins with
  | gen i =>
    have htag : y.mem Q = 0 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg : y.mem (Q + 1) = i := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 2) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero]
    refine WP.name fun y₁ hy₁ => ?_
    obtain ⟨z, hz, hzm, hzq, hzv, hzr⟩ := genCase_exec (F := F) (I := I) (Q := Q) (G := G)
      (i := i) y₁
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hns])
      (by subst hy₁; wram_simp [hpg1]) (by subst hy₁; wram_simp [hI])
      (by subst hy₁; exact harg) (by subst hy₁; exact hS) (by subst hy₁; exact hid) hfQ' hfG
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hzF : z.regs frontier = F := by
      rw [hzr frontier (by decide) (by decide) (by decide)]
      subst hy₁
      wram_simp [hF]
    refine WP.of_execWithin hz ⟨by unfold dispatchTime GLMulW.time; omega, ?_, ?_, ?_,
      fun c _ => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
    · rw [hzq]
      rfl
    · omega
    · omega
    · rw [hzm, em₁]
    · rw [hzm, em₁, hzF]
      rw [em₁] at hzv
      exact hzv
    · rw [hzr r h₂ h₄ h₅]
      subst hy₁
      wram_simp
  | mul j l =>
    have htag : y.mem Q = 1 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg₁ : y.mem (Q + 1) = j := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have harg₂ : y.mem (Q + 2) = l := by
      simpa [slpInstrWords] using hwords 2 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 3) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨z, hz, hzq, hzv, hzF₁, hzF₂, hzm, hzP, hzr⟩ := mulCase_exec hw (acc := acc) (F := F)
      (V := V) (I := I) (Q := Q) (j := j) (l := l) y₁ hAs
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hthree])
      (by subst hy₁; wram_simp [hkk]) (by subst hy₁; wram_simp [hV])
      (by subst hy₁; wram_simp [hI]) (by subst hy₁; wram_simp [hF])
      (by subst hy₁; wram_simp [hbeta])
      (by rw [em₁]; exact harg₁) (by rw [em₁]; exact harg₂) (by rw [em₁]; exact hacc)
      (by rw [em₁]; exact hid) hL hfQ' hfV hfF
    refine WP.of_execWithin hz ⟨by unfold dispatchTime; omega, ?_, by omega,
      hzF₂, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
    · rw [hzq]
      rfl
    · rw [hzm c hc, em₁]
    · rw [hzv]
      exact hzP
    · rw [hzr r hr h₂ h₃ h₄ h₅ h₆]
      subst hy₁
      wram_simp
  | inv j =>
    have htag : y.mem Q = 2 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg : y.mem (Q + 1) = j := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 2) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨z, hz, hzq, hzv, hzF, hzm, hzP, hzr⟩ := invCase_exec (acc := acc) (F := F)
      (V := V) (I := I) (Q := Q) (j := j) y₁ hAs
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hkk])
      (by subst hy₁; wram_simp [hV]) (by subst hy₁; wram_simp [hI])
      (by subst hy₁; wram_simp [hF]) (by rw [em₁]; exact harg) (by rw [em₁]; exact hacc)
      (by rw [em₁]; exact hid) hfQ' hfV (hfF.of_le (by omega))
    refine WP.of_execWithin hz ⟨by unfold dispatchTime GLMulW.time; omega, ?_, by omega,
      by omega, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
    · rw [hzq]
      rfl
    · rw [hzm c hc, em₁]
    · rw [hzv, hzF]
      exact hzP
    · rw [hzr r hr h₂ h₃ h₄ h₅ h₆ h₇]
      subst hy₁
      wram_simp

/-- The invariant of the main loop after `k` instructions: the identity at `f`, the values array
at `V` (its cells `[V, A)`, `A = V + 1 + |P|`), the values computed so far and the last value as
robust records, the registers, the frontier, and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 98) {dim : ℕ} (S : List (GL (Fin dim) ℤ)) (P : SLP) (f V L k : ℕ)
    (y : Data 98) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pp = x.regs pp ∧ y.regs dd = dim ∧ y.regs beta = radix w ∧
    y.regs ns = S.length ∧ y.regs len = P.length ∧ y.regs idp = f ∧ y.regs resv = V ∧
    y.regs vals1 = V + 1 ∧ y.regs pg1 = x.regs pg + 1 ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs three = 3 ∧
    y.regs q = x.regs pp + 1 + (slpWords (P.take k)).length ∧
    V + 1 + P.length ≤ y.regs frontier ∧
    y.regs frontier ≤ V + 1 + P.length + k * GLMulW.alloc dim L ∧
    (∀ c < f, y.mem c = x.mem c) ∧
    GLRobust w y.mem V (V + 1 + P.length) f (1 : GL (Fin dim) ℤ) (y.regs frontier) ∧
    y.mem V = P.length ∧
    (∀ i (hi : i < (SLP.values S (P.take k)).length),
      GLRobust w y.mem V (V + 1 + P.length) (y.mem (V + 1 + i)) (SLP.values S (P.take k))[i]
        (y.regs frontier)) ∧
    GLRobust w y.mem V (V + 1 + P.length) (y.regs last) ((SLP.values S (P.take k)).getLastD 1)
      (y.regs frontier)

/-- The invariant after `k + 1` instructions, from the invariant after `k` and the effect of one
instruction. -/
theorem inv_succ {w : ℕ} {x : Data 98} {dim : ℕ} {S : List (GL (Fin dim) ℤ)} {P : SLP}
    {f V L k F F₁ pv : ℕ} {y z₁ z : Data 98} (hlt : k < P.length) (hfV' : f ≤ V)
    (hy : Inv w x S P f V L k y) (hF : y.regs frontier = F) (fr₁ : F ≤ F₁)
    (fr₂ : F₁ ≤ F + GLMulW.alloc dim L) (mem₁ : ∀ c < F, z₁.mem c = y.mem c)
    (hv₁ : GLRobust w z₁.mem V (V + 1 + P.length) pv (SLP.step S (SLP.values S (P.take k)) P[k])
      F₁)
    (zmem : z.mem = Function.update z₁.mem (V + 1 + k) pv)
    (zlast : z.regs last = pv) (zfr : z.regs frontier = F₁)
    (zq : z.regs q = x.regs pp + 1 + (slpWords (P.take k)).length + (slpInstrWords P[k]).length)
    (zkeep : ∀ r : Fin 98, 74 ≤ r.val → r ≠ tag → r ≠ a → r ≠ b → r ≠ v → r ≠ q →
      r ≠ frontier → r ≠ last → r ≠ kk → r ≠ t → z.regs r = y.regs r) :
    Inv w x S P f V L (k + 1) z := by
  obtain ⟨g_pg, g_pp, g_dd, g_beta, g_ns, g_len, g_idp, g_resv, g_vals1, g_pg1, g_zero, g_one,
    g_two, g_three, g_q, hF₁, hF₂, hmem, hid, hcell, hvals, hlast⟩ := hy
  rw [hF] at hF₁ hF₂ hid hvals hlast
  have hacclen : (SLP.values S (P.take k)).length = k :=
    slpValues_take_length S P (Nat.le_of_lt hlt)
  have hsN : (k + 1) * GLMulW.alloc dim L = k * GLMulW.alloc dim L + GLMulW.alloc dim L :=
    Nat.succ_mul _ _
  have hfV : V ≤ F := by omega
  have hkeep : ∀ c, (c < V ∨ V + 1 + P.length ≤ c) → c < F₁ → z.mem c = z₁.mem c := by
    intro c hc₁ _
    rw [zmem, Function.update_of_ne (by omega)]
  have hkeep' : ∀ c, (c < V ∨ V + 1 + P.length ≤ c) → c < F₁ →
      z.mem c = z₁.mem c := hkeep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [zkeep pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_pg]
  · rw [zkeep pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_pp]
  · rw [zkeep dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_dd]
  · rw [zkeep beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [zkeep ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_ns]
  · rw [zkeep len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_len]
  · rw [zkeep idp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_idp]
  · rw [zkeep resv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_resv]
  · rw [zkeep vals1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_vals1]
  · rw [zkeep pg1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_pg1]
  · rw [zkeep zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_zero]
  · rw [zkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [zkeep two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [zkeep three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_three]
  · rw [zq, slpWords_take_succ hlt, List.length_append]
    omega
  · rw [zfr]; omega
  · rw [zfr]; omega
  · rw [zmem, Function.update_of_ne (by omega), mem₁ c (by omega), hmem c hc]
  · rw [zfr]
    exact ((hid.of_below mem₁ fr₁).of_eqOn hkeep')
  · rw [zmem, Function.update_of_ne (by omega), mem₁ _ (by omega), hcell]
  · rw [slpValues_take_succ S P hlt]
    intro i hi
    rw [List.length_append, List.length_singleton, hacclen] at hi
    rw [zfr]
    by_cases hik : i < k
    · have hi' : i < (SLP.values S (P.take k)).length := by rw [hacclen]; exact hik
      rw [List.getElem_append_left hi', zmem, Function.update_of_ne (by omega),
        mem₁ _ (by omega)]
      have h := ((hvals i hi').of_below mem₁ fr₁).of_eqOn hkeep'
      rw [zmem] at h
      exact h
    · have hik' : i = k := by omega
      subst hik'
      rw [List.getElem_concat_length (by rw [hacclen]), zmem, Function.update_self]
      have h := hv₁.of_eqOn hkeep'
      rw [zmem] at h
      exact h
  · rw [zlast, zfr, slpValues_take_succ S P hlt, List.getLastD_concat]
    have h := hv₁.of_eqOn hkeep'
    exact h

/-- **One instruction of the main loop.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 98) {dim L : ℕ} {S : List (GL (Fin dim) ℤ)}
    {P : SLP} {f V : ℕ} (hV : V = f + GLOneW.alloc dim)
    (hS : GLPairListAt w x.mem (x.regs pg) S f) (hP : SLPAt x.mem (x.regs pp) P f)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L P.length)) (y : Data 98)
    (hy : Inv w x S P f V L (y.regs kk) y) (hlt : y.regs kk < P.length) :
    ∃ z, ExecWithin w body y z (bodyTime dim L) ∧ Inv w x S P f V L (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy₀ := hy
  obtain ⟨-, -, -, g_beta, g_ns, -, g_idp, -, g_vals1, g_pg1, g_zero, g_one, g_two,
    g_three, g_q, hF₁, hF₂, hmem, hid, -, hvals, -⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₁ hF₂ hid hvals
  have hacclen : (SLP.values S (P.take k)).length = k :=
    slpValues_take_length S P (Nat.le_of_lt hlt)
  have hal : alloc dim L P.length = GLOneW.alloc dim + 1 + P.length +
      P.length * GLMulW.alloc dim L := rfl
  have hkN : (k + 1) * GLMulW.alloc dim L ≤ P.length * GLMulW.alloc dim L :=
    Nat.mul_le_mul_right _ hlt
  have hsN : (k + 1) * GLMulW.alloc dim L = k * GLMulW.alloc dim L + GLMulW.alloc dim L :=
    Nat.succ_mul _ _
  obtain ⟨hSf, -, hSp⟩ := hS
  have hPf := hP.2.1
  have hwl := slpWords_take_add_le P hlt
  have hfV : f + GLOneW.alloc dim ≤ V := by omega
  have hSy : ∀ i (hi : i < S.length),
      GLRobust w y.mem V (V + 1 + P.length) (y.mem (x.regs pg + 1 + i)) S[i] F := by
    intro i hi
    have hpi := hSp i hi
    rw [hmem _ (by omega)]
    exact GLRobust.of_lt (hpi.mono_mem hmem) (by omega) (by omega)
  have hwords : ∀ ℓ < (slpInstrWords P[k]).length,
      y.mem (x.regs pp + 1 + (slpWords (P.take k)).length + ℓ) =
        (slpInstrWords P[k]).getD ℓ 0 := by
    intro ℓ hℓ
    rw [hmem _ (by omega)]
    exact hP.word hlt hℓ
  have hLacc : ∀ g : GL (Fin dim) ℤ, (g = 1 ∨ g ∈ SLP.values S (P.take k)) →
      ∀ r c, digitLen w (g.1 r c).natAbs ≤ L ∧ digitLen w (g⁻¹.1 r c).natAbs ≤ L := by
    intro g hg r c
    have hmemg : g ∈ Subgroup.closure {u | u ∈ S} := by
      rcases hg with rfl | hg
      · exact Subgroup.one_mem _
      · exact SLP.values_mem _ S (fun _ hs => Subgroup.subset_closure hs) _ g hg
    exact ⟨hL g hmemg r c, hL g⁻¹ (Subgroup.inv_mem _ hmemg) r c⟩
  obtain ⟨z₁, hz₁, q₁, fr₁, fr₂, mem₁, hv₁, keep₁⟩ :=
    dispatch_exec hw (S := S) (acc := SLP.values S (P.take k)) y P[k]
      (show V + 1 + P.length ≤ F by omega) g_q g_zero g_one g_two g_three g_ns g_pg1
      (hk.trans hacclen.symm) g_vals1 g_idp hF g_beta hwords hSy hvals hid hLacc
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by rw [hacclen]; omega))
      (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁'⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨pv, hpv⟩ : ∃ p, z₁.regs v = p := ⟨_, rfl⟩
  rw [hF₁'] at fr₁ fr₂ hv₁
  rw [hpv] at hv₁
  have z₁vals1 : z₁.regs vals1 = V + 1 := by
    rw [keep₁ vals1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_vals1]
  have z₁kk : z₁.regs kk = k := by
    rw [keep₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hk]
  have z₁one : z₁.regs one = 1 := by
    rw [keep₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_one]
  have hfa : Fits w (V + 1 + k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hz₁ ?_)
  wram_exec [z₁vals1, z₁kk, hpv, z₁one]
  refine ⟨by unfold bodyTime; omega, ?_, by wram_simp⟩
  refine inv_succ hlt (by omega) hy₀ hF fr₁ fr₂ mem₁ hv₁ rfl (by wram_simp) (by wram_simp [hF₁'])
    (by wram_simp [q₁]) fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_
  wram_simp
  exact keep₁ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₉

/-- **Evaluation of a straight-line program on elements of `GL_d(ℤ)` with their inverses**
(refines `SLP.eval` and `SLP.values`). For `w ≥ 2`, the radix in `beta`, `d` in `dd`,
generators `S` at `pg` (`GLPairListAt`) and a program `P` at `pp` (`SLPAt`) below the frontier
`f`, a digit bound `L` on the entries of every element of `⟨S⟩`, and `f + alloc d L |P|` fitting a
word, the program writes the identity at `f` (`GLOneW`), computes the values of all instructions
as in `SLP.values` (`gen` shares the generator, `mul` uses `GLMulW`, `inv` swaps the two
pointers), leaves in `res` the address of `SLP.eval S P` and in `resv` the list of all values,
within `time d L |P|` instructions. All new cells lie in `[f, f + alloc d L |P|)`. Memory below `f`
and the registers `pg`, `pp`, `dd`, `beta` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 98) {dim L : ℕ} {S : List (GL (Fin dim) ℤ)}
    {P : SLP} {f : ℕ} (hf : x.regs frontier = f) (hd : x.regs dd = dim)
    (hbeta : x.regs beta = radix w) (hS : GLPairListAt w x.mem (x.regs pg) S f)
    (hP : SLPAt x.mem (x.regs pp) P f)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L P.length)) :
    ∃ y, ExecWithin w program x y (time dim L P.length) ∧
      GLPairAt w y.mem (y.regs res) (SLP.eval S P) (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs resv) (SLP.values S P) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc dim L P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pg = x.regs pg ∧ y.regs pp = x.regs pp ∧ y.regs dd = dim ∧
      y.regs beta = radix w := by
  have hal : alloc dim L P.length = GLOneW.alloc dim + 1 + P.length +
      P.length * GLMulW.alloc dim L := rfl
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : Fits w 1 := h3.of_le (by omega)
  have h2 : Fits w 2 := h3.of_le (by omega)
  have hSf := hS.1
  have hSlen := hS.2.1
  have hPlen := hP.1
  have hPf := hP.2.1
  have hfg1 : Fits w (x.regs pg + 1) := hfit.of_le (by omega)
  have hfp1 : Fits w (x.regs pp + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs oFr = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs oDd = dim := by subst hx₁; wram_simp [hd]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 98, 74 ≤ r.val → r ≠ zero → r ≠ one → r ≠ two → r ≠ three →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ oDd := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oDd.val < 74) hr)
    have n₂ : r ≠ oFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : oFr.val < 74) hr)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  wram_call (GLOneW.exec hw (x₁.comap (natBank (k := 16) (n := 98) (by norm_num))) (dim := dim)
      (f := f) e₂ e₁ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs oRes = f := hres₁
  have hfr₁' : y₁.regs oFr = f + GLOneW.alloc dim := hfr₁
  set V := f + GLOneW.alloc dim with hV
  have k₁ : ∀ r : Fin 98, 74 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have y₁pg : y₁.regs pg = x.regs pg := by
    rw [k₁ pg (by decide), g₁ pg (by decide) (by decide) (by decide) (by decide) (by decide)]
  have y₁pp : y₁.regs pp = x.regs pp := by
    rw [k₁ pp (by decide), g₁ pp (by decide) (by decide) (by decide) (by decide) (by decide)]
  have y₁dd : y₁.regs dd = dim := by
    rw [k₁ dd (by decide), g₁ dd (by decide) (by decide) (by decide) (by decide) (by decide), hd]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by decide), x₁three]
  have y₁mpg : y₁.mem (x.regs pg) = S.length := by rw [hmem₁ _ (by omega), em₁, hSlen]
  have y₁mpp : y₁.mem (x.regs pp) = P.length := by rw [hmem₁ _ (by omega), em₁, hPlen]
  have hfV : Fits w (V + 1) := hfit.of_le (by omega)
  have hfV2 : Fits w (V + 1 + P.length) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', y₁pg, y₁pp, y₁one, y₁mpg, y₁mpp]
  refine WP.name fun y₂ hy₂ => ?_
  have hy₂kk : y₂.regs kk = 0 := by subst hy₂; wram_simp
  have hP0 : Inv w x S P f V L (y₂.regs kk) y₂ := by
    rw [hy₂kk]
    have hv0 : SLP.values S (P.take 0) = [] := rfl
    unfold Inv
    rw [hv0]
    have hidR : GLRobust w y₁.mem V (V + 1 + P.length) f (1 : GL (Fin dim) ℤ) V :=
      ⟨Or.inl (by unfold GLOneW.alloc at hV; omega), by unfold GLOneW.alloc at hV; omega,
        fun m' hm' => hP₁ m' fun c hc₁ hc₂ => hm' c (Or.inl hc₂) hc₂⟩
    subst hy₂
    refine ⟨by wram_simp [y₁pg], by wram_simp [y₁pp], by wram_simp [y₁dd], by wram_simp [y₁beta],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [y₁zero], by wram_simp [y₁one], by wram_simp [y₁two], by wram_simp [y₁three],
      ?_, by wram_simp; exact le_rfl, by wram_simp; omega, fun c hc => ?_, ?_, by wram_simp,
      fun i hi => absurd hi (by simp), ?_⟩
    · wram_simp
      simp [slpWords_nil]
    · wram_simp
      rw [hmem₁ c (by omega), em₁]
    · wram_simp
      exact hidR.of_below (fun c hc => Function.update_of_ne (by omega) _ _) (by omega)
    · wram_simp
      exact hidR.of_below (fun c hc => Function.update_of_ne (by omega) _ _) (by omega)
  obtain ⟨y₃, hrun, hI₃, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (N := P.length) (body := body) (Inv w x S P f V L) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hw x hV hS hP hL hfit) (by omega) hP0
  rw [hy₂kk, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pg, g_pp, g_dd, g_beta, -, -, -, g_resv, -, -, -, -, -, -, -, hF₁₃, hF₂₃, hmem₃, -,
    hcell₃, hvals₃, hlast₃⟩ := hI₃
  rw [List.take_length] at hvals₃ hlast₃
  have hvl := slpValues_length S P
  wram_exec
  refine ⟨?_, ⟨?_, ?_, fun k hk => ?_⟩, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hlast₃.toGLPairAt
  · wram_simp
    rw [g_resv, hvl]
    omega
  · wram_simp
    rw [g_resv, hvl]
    exact hcell₃
  · wram_simp
    rw [g_resv]
    exact (hvals₃ k hk).toGLPairAt
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    exact hmem₃ c hc
  · wram_simp
    exact g_pg
  · wram_simp
    exact g_pp
  · wram_simp
    exact g_dd
  · wram_simp
    exact g_beta

/-- **Evaluation on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 98 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim L : ℕ} {S : List (GL (Fin dim) ℤ)} {P : SLP} {f : ℕ}
    (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = dim)
    (hbeta : x.regs (gr beta) = radix w) (hS : GLPairListAt w x.mem (x.regs (gr pg)) S f)
    (hP : SLPAt x.mem (x.regs (gr pp)) P f)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L P.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L P.length) ∧
      GLPairAt w y.mem (y.regs (gr res)) (SLP.eval S P) (y.regs (gr frontier)) ∧
      GLPairListAt w y.mem (y.regs (gr resv)) (SLP.values S P) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc dim L P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr pp) = x.regs (gr pp) ∧
      y.regs (gr dd) = dim ∧ y.regs (gr beta) = radix w ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hd hbeta hS hP hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end SLPEvalGLW

/-! ### The new representative of a lifting step -/

namespace NewRepW

open Algorithm TupleTransporterW

/-- Bank register: `SLPEvalGLW.pg`. -/
abbrev ePg : Fin 106 := 74
/-- Bank register: `SLPEvalGLW.pp`. -/
abbrev ePp : Fin 106 := 75
/-- Bank register: `SLPEvalGLW.dd`. -/
abbrev eDd : Fin 106 := 76
/-- Bank register: `SLPEvalGLW.beta`. -/
abbrev eBeta : Fin 106 := 77
/-- Bank register: `SLPEvalGLW.frontier`. -/
abbrev eFr : Fin 106 := 78
/-- Bank register: `SLPEvalGLW.res`. -/
abbrev eRes : Fin 106 := 79
/-- Bank register: `GLMulW.pa`. -/
abbrev gPa : Fin 106 := 65
/-- Bank register: `GLMulW.pb`. -/
abbrev gPb : Fin 106 := 66
/-- Bank register: `GLMulW.beta`. -/
abbrev gBeta : Fin 106 := 67
/-- Bank register: `GLMulW.frontier`. -/
abbrev gFr : Fin 106 := 68
/-- Bank register: `GLMulW.res`. -/
abbrev gRes : Fin 106 := 69
/-- The address of the representative `a` (`GLPairAt`; preserved). -/
abbrev pa : Fin 106 := 98
/-- The address of the generators `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin 106 := 99
/-- The address of the program (`SLPAt`; preserved). -/
abbrev pp : Fin 106 := 100
/-- The dimension (preserved). -/
abbrev dd : Fin 106 := 101
/-- The radix (preserved). -/
abbrev beta : Fin 106 := 102
/-- The frontier. -/
abbrev frontier : Fin 106 := 103
/-- The result: the address of `a · SLP.eval H P`. -/
abbrev res : Fin 106 := 104
/-- Scratch. -/
abbrev t : Fin 106 := 105

/-- `SLP.eval H P` (`SLPEvalGLW`), then `a` times it (`GLMulW`). -/
def program : Code .standard 106 := ram[
  eDd ← dd; ePg ← ph; ePp ← pp; eBeta ← beta; eFr ← frontier;
  ⟪SLPEvalGLW.program.rename (natBank (by norm_num))⟫;
  frontier ← eFr; t ← eRes;
  gPa ← pa; gPb ← t; gBeta ← beta; gFr ← frontier;
  ⟪GLMulW.program.rename (natBank (by norm_num))⟫;
  frontier ← gFr; res ← gRes ]

/-- The instruction bound for dimension `d`, digit bound `L` and a program of `n`
instructions. -/
def time (d L n : ℕ) : ℕ := SLPEvalGLW.time d L n + GLMulW.time d L + 13

/-- The cells allocated at the frontier. -/
def alloc (d L n : ℕ) : ℕ := SLPEvalGLW.alloc d L n + GLMulW.alloc d L

/-- **The new representative** `a · SLP.eval H P` of a lifting step (the first component of
`TwoAdic.step`). For `w ≥ 2`, the radix in `beta`, `d` in `dd`, `a` at `pa` (`GLPairAt`), the
generators `H` at `ph` (`GLPairListAt`) and a program `P` at `pp` (`SLPAt`), all below the frontier
`f`, a digit bound `L` on the entries of `a`, `a⁻¹` and every element of `⟨H⟩`, and
`f + alloc d L |P|` fitting a word, the program writes `a · SLP.eval H P` with its inverse and
leaves its address in `res`, within `time d L |P|` instructions. All new cells lie in
`[f, f + alloc d L |P|)`. Memory below `f` and the registers `pa`, `ph`, `pp`, `dd`, `beta` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 106) {dim L : ℕ} {a : GL (Fin dim) ℤ}
    {H : List (GL (Fin dim) ℤ)} {P : SLP} {f : ℕ} (hf : x.regs frontier = f)
    (hd : x.regs dd = dim) (hbeta : x.regs beta = radix w)
    (ha : GLPairAt w x.mem (x.regs pa) a f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hP : SLPAt x.mem (x.regs pp) P f)
    (hLa : ∀ r c, digitLen w (a.1 r c).natAbs ≤ L ∧ digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L P.length)) :
    ∃ y, ExecWithin w program x y (time dim L P.length) ∧
      GLPairAt w y.mem (y.regs res) (a * SLP.eval H P) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc dim L P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = x.regs pa ∧ y.regs ph = x.regs ph ∧
      y.regs pp = x.regs pp ∧ y.regs dd = dim ∧ y.regs beta = radix w := by
  have hal : alloc dim L P.length = SLPEvalGLW.alloc dim L P.length + GLMulW.alloc dim L := rfl
  unfold program
  wram_exec [hd, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have e₁ : y₁.regs eFr = f := by subst hy₁; wram_simp
  have e₂ : y₁.regs eDd = dim := by subst hy₁; wram_simp
  have e₃ : y₁.regs eBeta = radix w := by subst hy₁; wram_simp
  have e₄ : GLPairListAt w y₁.mem (y₁.regs ePg) H f := by
    rw [em₁, show y₁.regs ePg = x.regs ph by subst hy₁; wram_simp]; exact hH
  have e₅ : SLPAt y₁.mem (y₁.regs ePp) P f := by
    rw [em₁, show y₁.regs ePp = x.regs pp by subst hy₁; wram_simp]; exact hP
  wram_call (SLPEvalGLW.exec hw (y₁.comap (natBank (k := 98) (n := 106) (by norm_num)))
      (dim := dim) (L := L) (S := H) (P := P) (f := f) e₁ e₂ e₃ e₄ e₅ hL
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hV₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs eFr = F' := ⟨_, rfl⟩
  obtain ⟨Rv, hRv⟩ : ∃ p, y₂.regs eRes = p := ⟨_, rfl⟩
  have hV₂' : GLPairAt w y₂.mem Rv (SLP.eval H P) F₁ := by rw [← hF₁, ← hRv]; exact hV₂
  have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + SLPEvalGLW.alloc dim L P.length := by rw [← hF₁]; exact hhi₂
  have k₂ : ∀ q : Fin 106, 98 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have em₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂pa : y₂.regs pa = x.regs pa := by rw [k₂ pa (by decide)]; subst hy₁; wram_simp
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
  have hvmem : SLP.eval H P ∈ Subgroup.closure {u | u ∈ H} := SLP.eval_mem_closure H P
  wram_exec [hF₁, hRv, y₂pa, y₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₁ : y₃.regs gBeta = radix w := by subst hy₃; wram_simp
  have g₂ : y₃.regs gFr = F₁ := by subst hy₃; wram_simp
  have g₃ : GLPairAt w y₃.mem (y₃.regs gPa) a F₁ := by
    rw [em₃, show y₃.regs gPa = x.regs pa by subst hy₃; wram_simp]
    exact (ha.mono_mem em₂).mono hlo₂'
  have g₄ : GLPairAt w y₃.mem (y₃.regs gPb) (SLP.eval H P) F₁ := by
    rw [em₃, show y₃.regs gPb = Rv by subst hy₃; wram_simp]; exact hV₂'
  wram_call (GLMulW.exec hw (y₃.comap (natBank (k := 74) (n := 106) (by norm_num)))
      (dim := dim) (L := L) (f := F₁) (g := a) (h := SLP.eval H P) g₁ g₂ g₃ g₄
      (fun r c => (hLa r c).1) (fun r c => (hLa r c).2) (fun r c => hL _ hvmem r c)
      (fun r c => hL _ (Subgroup.inv_mem _ hvmem) r c) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, -, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₄.regs gFr = F' := ⟨_, rfl⟩
  have hres₄' : y₄.regs gRes = F₁ := hres₄
  have hP₄' : GLPairAt w y₄.mem F₁ (a * SLP.eval H P) F₂ := by
    rw [← hF₂]; exact hP₄ y₄.mem fun _ _ _ => rfl
  have hhi₄' : F₂ ≤ F₁ + GLMulW.alloc dim L := by rw [← hF₂]; exact hhi₄
  have k₄ : ∀ q : Fin 106, 74 ≤ q.val → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  have reg : ∀ q : Fin 106, 98 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ res →
      y₄.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ gPa := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gPa.val < 98) hq)
    have n₂ : q ≠ gPb := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gPb.val < 98) hq)
    have n₃ : q ≠ gBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gBeta.val < 98) hq)
    have n₄ : q ≠ gFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : gFr.val < 98) hq)
    have n₅ : q ≠ ePg := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : ePg.val < 98) hq)
    have n₆ : q ≠ ePp := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : ePp.val < 98) hq)
    have n₇ : q ≠ eDd := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : eDd.val < 98) hq)
    have n₈ : q ≠ eBeta := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : eBeta.val < 98) hq)
    have n₉ : q ≠ eFr := fin_ne_of_lt_val (lt_of_lt_of_le (by decide : eFr.val < 98) hq)
    rw [k₄ q (by omega)]
    subst hy₃
    wram_simp
    rw [k₂ q hq]
    subst hy₁
    wram_simp
  wram_exec [hF₂, hres₄']
  refine ⟨by unfold time; omega, by wram_simp; exact hP₄', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₄ c (by omega), em₃, em₂ c hc]
  · wram_simp; rw [reg pa (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [reg ph (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [reg pp (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [reg dd (by decide) (by decide) (by decide) (by decide), hd]
  · wram_simp; rw [reg beta (by decide) (by decide) (by decide) (by decide), hbeta]

/-- **The new representative on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 106 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {dim L : ℕ} {a : GL (Fin dim) ℤ} {H : List (GL (Fin dim) ℤ)} {P : SLP} {f : ℕ}
    (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = dim)
    (hbeta : x.regs (gr beta) = radix w) (ha : GLPairAt w x.mem (x.regs (gr pa)) a f)
    (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f) (hP : SLPAt x.mem (x.regs (gr pp)) P f)
    (hLa : ∀ r c, digitLen w (a.1 r c).natAbs ≤ L ∧ digitLen w (a⁻¹.1 r c).natAbs ≤ L)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim L P.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L P.length) ∧
      GLPairAt w y.mem (y.regs (gr res)) (a * SLP.eval H P) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc dim L P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pa) = x.regs (gr pa) ∧
      y.regs (gr ph) = x.regs (gr ph) ∧ y.regs (gr pp) = x.regs (gr pp) ∧
      y.regs (gr dd) = dim ∧ y.regs (gr beta) = radix w ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hd hbeta ha hH hP hLa hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end NewRepW

/-! ### Footprints of integer data: the sentinel -/

namespace TupleTransporterW

section Sentinel

variable {w : ℕ} {m m' : ℕ → ℕ} {F : ℕ}

/-- The radix is at most the sentinel `2^w - 1`. -/
theorem radix_le_sentinel (hw : 2 ≤ w) : radix w ≤ 2 ^ w - 1 := by
  have h1 : 2 ^ (w / 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  show 2 ^ (w / 2) ≤ 2 ^ w - 1
  omega

/-- An integer below `F` starts at least two cells below `F`. -/
theorem IntAt.addr_le {p : ℕ} {z : ℤ} (h : IntAt w m p z F) : p + 2 ≤ F := by
  obtain ⟨-, -, hb⟩ := h
  unfold blockEnd at hb
  omega

/-- **Footprint.** Every cell of an integer below a frontier `F` that fits a word holds a value
below the sentinel `2^w - 1` (the sign, the digit count, or a digit, which is below the radix), so
changing only cells holding at least the sentinel keeps the integer. -/
theorem IntAt.congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p : ℕ} {z : ℤ} (h : IntAt w m p z F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : IntAt w m' p z F := by
  obtain ⟨hs, ⟨hl, hd⟩, hb⟩ := h
  have hFw : F < 2 ^ w := hF
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hr := radix_le_sentinel hw
  have hb' := hb
  unfold blockEnd at hb'
  refine ⟨?_, ⟨?_, fun i hi => ?_⟩, hb⟩
  · have hlt : m p < 2 ^ w - 1 := by rw [hs]; split <;> omega
    rw [hm p hlt, hs]
  · rw [hm (p + 1) (by rw [hl]; omega), hl]
  · have hlt : m (p + 1 + 1 + i) < 2 ^ w - 1 := by
      rw [hd i hi]
      have := getD_digitsOf_lt_radix hw z.natAbs i
      omega
    rw [hm _ hlt, hd i hi]

/-- The table of a square matrix below `F` starts at least two cells below `F`. -/
theorem IntMatTableAt.addr_le {p d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (h : IntMatTableAt w m p M F) : p + 2 ≤ F := by
  obtain ⟨T, ⟨-, hpf, -⟩, -⟩ := h
  omega

/-- **Footprint.** The same for the table of a square integer matrix (the dimensions, the
pointers, and the cells of the entries). -/
theorem IntMatTableAt.congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℤ} (h : IntMatTableAt w m p M F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : IntMatTableAt w m' p M F := by
  obtain ⟨T, ⟨hwf, hpf, hr, hc, he⟩, hrow, hcol, hent⟩ := h
  have hFw : F < 2 ^ w := hF
  have hdd : d ≤ d * d := Nat.le_mul_self d
  have hpf' := hpf
  rw [hrow, hcol] at hpf'
  refine ⟨T, ⟨hwf, hpf, ?_, ?_, fun i hi j hj => ?_⟩, hrow, hcol, hent⟩
  · rw [hm p (by rw [hr, hrow]; omega), hr]
  · rw [hm (p + 1) (by rw [hc, hcol]; omega), hc]
  · have hI : IntAt w m (m (p + 2 + (i * T.numCols + j))) (T.entry i j) F := he i hi j hj
    have hlt : m (p + 2 + (i * T.numCols + j)) < 2 ^ w - 1 := by
      have := IntAt.addr_le hI
      omega
    rw [hm _ hlt]
    exact IntAt.congr_sent hw hF hI hm

/-- **Footprint.** The same for an element of `GL_d(ℤ)` with its inverse. -/
theorem GLPairAt.congr_sent (hw : 2 ≤ w) (hF : Fits w F) {p d : ℕ} {g : GL (Fin d) ℤ}
    (h : GLPairAt w m p g F) (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) :
    GLPairAt w m' p g F := by
  obtain ⟨hp, h1, h2⟩ := h
  have hFw : F < 2 ^ w := hF
  have l1 := IntMatTableAt.addr_le h1
  have l2 := IntMatTableAt.addr_le h2
  refine ⟨hp, ?_, ?_⟩
  · rw [hm p (by omega)]
    exact IntMatTableAt.congr_sent hw hF h1 hm
  · rw [hm (p + 1) (by omega)]
    exact IntMatTableAt.congr_sent hw hF h2 hm

/-- **Footprint.** The same for a list of elements of `GL_d(ℤ)` with their inverses. -/
theorem GLPairListAt.congr_sent (hw : 2 ≤ w) (hF : Fits w F) {q d : ℕ}
    {l : List (GL (Fin d) ℤ)} (h : GLPairListAt w m q l F)
    (hm : ∀ a, m a < 2 ^ w - 1 → m' a = m a) : GLPairListAt w m' q l F := by
  obtain ⟨hq, hlen, hl⟩ := h
  have hFw : F < 2 ^ w := hF
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  have hP := hl k hk
  have hlt : m (q + 1 + k) + 1 < F := hP.1
  rw [hm _ (by omega)]
  exact GLPairAt.congr_sent hw hF hP hm

end Sentinel

end TupleTransporterW

/-! ### The generators of the next stabilizer -/

namespace StabGensW

open Algorithm Algorithm.PermGroup TupleTransporterW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the permutations `S` (`PermListAt`; preserved). -/
abbrev ps : Fin (64 + (C.r + 114)) := ⟨0, by omega⟩
/-- The address of the group elements `H` (`GLPairListAt`; preserved). -/
abbrev ph : Fin (64 + (C.r + 114)) := ⟨1, by omega⟩
/-- The degree `N` (preserved). -/
abbrev nn : Fin (64 + (C.r + 114)) := ⟨2, by omega⟩
/-- The base point `β` (preserved). -/
abbrev bp : Fin (64 + (C.r + 114)) := ⟨3, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (64 + (C.r + 114)) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (64 + (C.r + 114)) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (64 + (C.r + 114)) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (64 + (C.r + 114)) := ⟨7, by omega⟩
/-- The result: the address of the new generators. -/
abbrev res : Fin (64 + (C.r + 114)) := ⟨8, by omega⟩
/-- The permutations kept by the first pruning. -/
abbrev r1 : Fin (64 + (C.r + 114)) := ⟨9, by omega⟩
/-- The length cell of the indices kept by the first pruning. -/
abbrev c1 : Fin (64 + (C.r + 114)) := ⟨10, by omega⟩
/-- The Schreier generators with their programs. -/
abbrev r2 : Fin (64 + (C.r + 114)) := ⟨11, by omega⟩
/-- Their permutations. -/
abbrev r3 : Fin (64 + (C.r + 114)) := ⟨12, by omega⟩
/-- The length cell of the indices kept by the second pruning. -/
abbrev c2 : Fin (64 + (C.r + 114)) := ⟨13, by omega⟩
/-- The kept group elements `H'`. -/
abbrev hp : Fin (64 + (C.r + 114)) := ⟨14, by omega⟩
/-- The values of the kept programs on `H'`. -/
abbrev vl : Fin (64 + (C.r + 114)) := ⟨15, by omega⟩
/-- Their matrices. -/
abbrev vf : Fin (64 + (C.r + 114)) := ⟨16, by omega⟩
/-- Their permutations of `M/3M`. -/
abbrev r4 : Fin (64 + (C.r + 114)) := ⟨17, by omega⟩
/-- Constant one. -/
abbrev one : Fin (64 + (C.r + 114)) := ⟨18, by omega⟩
/-- Constant two. -/
abbrev two : Fin (64 + (C.r + 114)) := ⟨19, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (64 + (C.r + 114)) := ⟨20, by omega⟩
/-- Fragment input: the address of a list. -/
abbrev sq : Fin (64 + (C.r + 114)) := ⟨26, by omega⟩
/-- Fragment input: the length cell of a list of indices. -/
abbrev si : Fin (64 + (C.r + 114)) := ⟨27, by omega⟩
/-- Fragment output. -/
abbrev sd : Fin (64 + (C.r + 114)) := ⟨28, by omega⟩
/-- The first pointer of the input list. -/
abbrev sq1 : Fin (64 + (C.r + 114)) := ⟨29, by omega⟩
/-- The first index. -/
abbrev si1 : Fin (64 + (C.r + 114)) := ⟨30, by omega⟩
/-- The first pointer of the output list. -/
abbrev sd1 : Fin (64 + (C.r + 114)) := ⟨31, by omega⟩
/-- A loop limit. -/
abbrev n : Fin (64 + (C.r + 114)) := ⟨32, by omega⟩
/-- A loop index. -/
abbrev kk : Fin (64 + (C.r + 114)) := ⟨33, by omega⟩
/-- Scratch. -/
abbrev t : Fin (64 + (C.r + 114)) := ⟨34, by omega⟩
/-- Scratch. -/
abbrev u : Fin (64 + (C.r + 114)) := ⟨35, by omega⟩
/-- Scratch. -/
abbrev tmp : Fin (64 + (C.r + 114)) := ⟨36, by omega⟩

/-- The bank of a routine with `k ≤ M` registers: its register `j` is register `64 + j`. -/
def bank {M k : ℕ} (h : k ≤ M) (j : Fin k) : Fin (64 + M) := ⟨64 + j.val, by have := j.2; omega⟩

theorem bank_injective {M k : ℕ} (h : k ≤ M) : (bank h).Injective := fun a b hab =>
  Fin.ext (by have := congrArg Fin.val hab; simp only [bank] at this; omega)

theorem bank_ne {M k : ℕ} (h : k ≤ M) (j : Fin k) {r : Fin (64 + M)} (hr : r.val < 64) :
    bank h j ≠ r := fun hj => by
  have := congrArg Fin.val hj
  simp only [bank] at this
  omega

/-- The registers below `26` other than `frontier` keep their contents. -/
def Keeps (y z : Data (64 + (C.r + 114))) : Prop :=
  ∀ r : Fin (64 + (C.r + 114)), r.val < 26 → r ≠ frontier → z.regs r = y.regs r

theorem Keeps.trans {x y z : Data (64 + (C.r + 114))} (h₁ : Keeps x y) (h₂ : Keeps y z) :
    Keeps x z := fun r hr hf => (h₂ r hr hf).trans (h₁ r hr hf)

/-! #### Selection, matrices, sentinel -/

/-- Copy the pointer at the next index. -/
def selBody : Code .standard (64 + (C.r + 114)) := ram[
  t ← si1 + kk; t ← *t; t ← sq1 + t; t ← *t; u ← sd1 + kk; *u ← t; kk ← kk + one ]

/-- All indices. -/
def selLoop : Code .standard (64 + (C.r + 114)) := .loop (.lt kk n) selBody

/-- **Selection.** The pointers of the list at `sq` at the indices whose length cell is at `si`,
as a list at the frontier (address in `sd`). -/
def sel : Code .standard (64 + (C.r + 114)) := ram[
  n ← *si; sd ← frontier; *sd ← n; sq1 ← sq + one; si1 ← si + one; sd1 ← sd + one;
  frontier ← sd1 + n; kk ← #0; ⟪selLoop⟫ ]

theorem sel_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {q c F : ℕ} {K : List ℕ}
    (hq : y.regs sq = q) (hc : y.regs si = c) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hcl : y.mem c = K.length)
    (hcK : ∀ j (hj : j < K.length), y.mem (c + 1 + j) = K[j]) (hcF : c + 1 + K.length ≤ F)
    (hqF : q < F) (hqK : ∀ j (hj : j < K.length), q + 1 + K[j] < F)
    (hfit : Fits w (F + 1 + K.length)) :
    ∃ z, ExecWithin w sel y z (9 * K.length + 10) ∧ z.regs sd = F ∧
      z.regs frontier = F + 1 + K.length ∧ z.mem F = K.length ∧
      (∀ j (hj : j < K.length), z.mem (F + 1 + j) = y.mem (q + 1 + K[j])) ∧
      (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  have hfq : Fits w (q + 1) := hfit.of_le (by omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  unfold sel
  wram_exec [hc, hF, hcl, hq, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = Function.update y.mem F K.length := by subst hy₁; rfl
  have y₁sq1 : y₁.regs sq1 = q + 1 := by subst hy₁; wram_simp [hq]
  have y₁si1 : y₁.regs si1 = c + 1 := by subst hy₁; wram_simp [hc]
  have y₁sd1 : y₁.regs sd1 = F + 1 := by subst hy₁; wram_simp [hF]
  have y₁n : y₁.regs n = K.length := by subst hy₁; wram_simp [hc, hcl]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [hone]
  have hbody : ∀ z : Data (64 + (C.r + 114)),
      ((∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z.regs r = y₁.regs r) ∧
        (∀ j' < z.regs kk, z.mem (F + 1 + j') = y.mem (q + 1 + K.getD j' 0)) ∧
        ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + z.regs kk) → z.mem a = y₁.mem a) →
      z.regs kk < K.length →
      ∃ z', ExecWithin w selBody z z' 7 ∧
        ((∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z'.regs r = y₁.regs r) ∧
          (∀ j' < z.regs kk + 1, z'.mem (F + 1 + j') = y.mem (q + 1 + K.getD j' 0)) ∧
          ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + (z.regs kk + 1)) → z'.mem a = y₁.mem a) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hz hlt ⊢
    obtain ⟨hreg, hdone, hrest⟩ := hz
    have zsi1 : z.regs si1 = c + 1 := by
      rw [hreg si1 (by simp) (by simp) (by simp), y₁si1]
    have zsq1 : z.regs sq1 = q + 1 := by
      rw [hreg sq1 (by simp) (by simp) (by simp), y₁sq1]
    have zsd1 : z.regs sd1 = F + 1 := by
      rw [hreg sd1 (by simp) (by simp) (by simp), y₁sd1]
    have zone : z.regs one = 1 := by
      rw [hreg one (by simp) (by simp) (by simp), y₁one]
    have hKj : K.getD j 0 = K[j] := List.getD_eq_getElem _ _ hlt
    have rK : z.mem (c + 1 + j) = K[j] := by
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega), hcK j hlt]
    have rV : z.mem (q + 1 + K[j]) = y.mem (q + 1 + K[j]) := by
      have := hqK j hlt
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega)]
    have f1 : Fits w (c + 1 + j) := hfit.of_le (by omega)
    have f2 : Fits w (q + 1 + K[j]) := hfit.of_le (by have := hqK j hlt; omega)
    have f3 : Fits w (F + 1 + j) := hfit.of_le (by omega)
    have f4 : Fits w (j + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y₁.mem)
      (e := fun j' => y.mem (q + 1 + K.getD j' 0)) hdone hrest rfl
    unfold selBody
    wram_exec [zsi1, hj, rK, zsq1, rV, zsd1, zone]
    refine ⟨⟨fun r h₁ h₂ h₃ => ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp
      exact hreg r h₁ h₂ h₃
    · wram_simp
      rw [hKj] at hc'
      exact hc'
    · wram_simp
      rw [hKj] at hr'
      exact hr'
  obtain ⟨z, hz, ⟨hreg, hdone, hrest⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := n)
    (N := K.length) (body := selBody) (T := 7)
    (fun j z => (∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z.regs r = y₁.regs r) ∧
      (∀ j' < j, z.mem (F + 1 + j') = y.mem (q + 1 + K.getD j' 0)) ∧
      ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + j) → z.mem a = y₁.mem a)
    (fun z hz => (hz.1 n (by simp) (by simp) (by simp)).trans y₁n) hbody
    (by rw [hkk₁]; exact Nat.zero_le _)
    ⟨fun r _ _ _ => rfl, fun j' hj' => absurd hj' (by rw [hkk₁]; omega), fun a _ => rfl⟩
  rw [hkk₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ⟨by omega, ?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_, ?_⟩
  · rw [hreg sd (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF]
  · rw [hreg frontier (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF, hc, hcl]
  · rw [hrest F (by omega), em₁, Function.update_self]
  · rw [hdone j hj, List.getD_eq_getElem _ _ hj]
  · rw [hrest a (by omega), em₁, Function.update_of_ne (by omega)]
  · intro r hr hf
    have n₁ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ sq1 := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ si1 := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ sd1 := Fin.ne_of_val_ne (by simp; omega)
    rw [hreg r n₁ n₂ n₃]
    subst hy₁
    wram_simp

/-- Copy the pointer to the matrix of the next element. -/
def fstBody : Code .standard (64 + (C.r + 114)) := ram[
  t ← sq1 + kk; t ← *t; t ← *t; u ← sd1 + kk; *u ← t; kk ← kk + one ]

/-- All elements. -/
def fstLoop : Code .standard (64 + (C.r + 114)) := .loop (.lt kk n) fstBody

/-- **The matrices of a list of elements with inverses.** The pointers to the matrices of the
records of the list at `sq`, as a list at the frontier (address in `sd`). -/
def fst : Code .standard (64 + (C.r + 114)) := ram[
  n ← *sq; sd ← frontier; *sd ← n; sq1 ← sq + one; sd1 ← sd + one; frontier ← sd1 + n;
  kk ← #0; ⟪fstLoop⟫ ]

theorem fst_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {q F len : ℕ}
    (hq : y.regs sq = q) (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hql : y.mem q = len) (hqF : q + 1 + len ≤ F)
    (hp : ∀ k < len, y.mem (q + 1 + k) < F) (hfit : Fits w (F + 1 + len)) :
    ∃ z, ExecWithin w fst y z (8 * len + 9) ∧ z.regs sd = F ∧
      z.regs frontier = F + 1 + len ∧ z.mem F = len ∧
      (∀ k < len, z.mem (F + 1 + k) = y.mem (y.mem (q + 1 + k))) ∧
      (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  have hfq : Fits w (q + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  unfold fst
  wram_exec [hq, hF, hql, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = Function.update y.mem F len := by subst hy₁; rfl
  have y₁sq1 : y₁.regs sq1 = q + 1 := by subst hy₁; wram_simp [hq]
  have y₁sd1 : y₁.regs sd1 = F + 1 := by subst hy₁; wram_simp [hF]
  have y₁n : y₁.regs n = len := by subst hy₁; wram_simp [hq, hql]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [hone]
  have hbody : ∀ z : Data (64 + (C.r + 114)),
      ((∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z.regs r = y₁.regs r) ∧
        (∀ j' < z.regs kk, z.mem (F + 1 + j') = y.mem (y.mem (q + 1 + j'))) ∧
        ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + z.regs kk) → z.mem a = y₁.mem a) →
      z.regs kk < len →
      ∃ z', ExecWithin w fstBody z z' 6 ∧
        ((∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z'.regs r = y₁.regs r) ∧
          (∀ j' < z.regs kk + 1, z'.mem (F + 1 + j') = y.mem (y.mem (q + 1 + j'))) ∧
          ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + (z.regs kk + 1)) → z'.mem a = y₁.mem a) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hz hlt ⊢
    obtain ⟨hreg, hdone, hrest⟩ := hz
    have zsq1 : z.regs sq1 = q + 1 := by
      rw [hreg sq1 (by simp) (by simp) (by simp), y₁sq1]
    have zsd1 : z.regs sd1 = F + 1 := by
      rw [hreg sd1 (by simp) (by simp) (by simp), y₁sd1]
    have zone : z.regs one = 1 := by
      rw [hreg one (by simp) (by simp) (by simp), y₁one]
    have hpj := hp j hlt
    have rP : z.mem (q + 1 + j) = y.mem (q + 1 + j) := by
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega)]
    have rM : z.mem (y.mem (q + 1 + j)) = y.mem (y.mem (q + 1 + j)) := by
      rw [hrest _ (by omega), em₁, Function.update_of_ne (by omega)]
    have f1 : Fits w (q + 1 + j) := hfit.of_le (by omega)
    have f3 : Fits w (F + 1 + j) := hfit.of_le (by omega)
    have f4 : Fits w (j + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y₁.mem)
      (e := fun j' => y.mem (y.mem (q + 1 + j'))) hdone hrest rfl
    unfold fstBody
    wram_exec [zsq1, hj, rP, rM, zsd1, zone]
    refine ⟨⟨fun r h₁ h₂ h₃ => ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp
      exact hreg r h₁ h₂ h₃
    · wram_simp
      exact hc'
    · wram_simp
      exact hr'
  obtain ⟨z, hz, ⟨hreg, hdone, hrest⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := n)
    (N := len) (body := fstBody) (T := 6)
    (fun j z => (∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ u → r ≠ kk → z.regs r = y₁.regs r) ∧
      (∀ j' < j, z.mem (F + 1 + j') = y.mem (y.mem (q + 1 + j'))) ∧
      ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + j) → z.mem a = y₁.mem a)
    (fun z hz => (hz.1 n (by simp) (by simp) (by simp)).trans y₁n) hbody
    (by rw [hkk₁]; exact Nat.zero_le _)
    ⟨fun r _ _ _ => rfl, fun j' hj' => absurd hj' (by rw [hkk₁]; omega), fun a _ => rfl⟩
  rw [hkk₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ⟨by omega, ?_, ?_, ?_, fun k hk => hdone k hk, fun a ha => ?_, ?_⟩
  · rw [hreg sd (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF]
  · rw [hreg frontier (by simp) (by simp) (by simp)]
    subst hy₁
    wram_simp [hF, hq, hql]
  · rw [hrest F (by omega), em₁, Function.update_self]
  · rw [hrest a (by omega), em₁, Function.update_of_ne (by omega)]
  · intro r hr hf
    have n₁ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ sq1 := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ sd1 := Fin.ne_of_val_ne (by simp; omega)
    rw [hreg r n₁ n₂ n₃]
    subst hy₁
    wram_simp

/-- Write the sentinel at the next reserved cell. -/
def fillBody : Code .standard (64 + (C.r + 114)) := ram[ t ← sd1 + kk; *t ← vv; kk ← kk + one ]

/-- Write the sentinel at all reserved cells. -/
def fill : Code .standard (64 + (C.r + 114)) := .loop (.lt kk n) fillBody

/-- **Filling reserved cells with the sentinel.** -/
theorem fill_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {D len V : ℕ} (hd : y.regs sd1 = D)
    (hv : y.regs vv = V) (hn : y.regs n = len) (h1 : y.regs one = 1) (hk : y.regs kk = 0)
    (hfit : Fits w (D + len)) :
    ∃ z, ExecWithin w fill y z (5 * len + 2) ∧ (∀ i < len, z.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + len ≤ a) → z.mem a = y.mem a) ∧
      ∀ r, r ≠ t → r ≠ kk → z.regs r = y.regs r := by
  have hbody : ∀ z : Data (64 + (C.r + 114)), ((∀ i < z.regs kk, z.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + z.regs kk ≤ a) → z.mem a = y.mem a) ∧
      ∀ r, r ≠ t → r ≠ kk → z.regs r = y.regs r) → z.regs kk < len →
      ∃ z', ExecWithin w fillBody z z' 3 ∧
        ((∀ i < z.regs kk + 1, z'.mem (D + i) = V) ∧
          (∀ a, (a < D ∨ D + (z.regs kk + 1) ≤ a) → z'.mem a = y.mem a) ∧
          ∀ r, r ≠ t → r ≠ kk → z'.regs r = y.regs r) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨hcp, hout, hregs⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hcp hout hlt ⊢
    have zd : z.regs sd1 = D := (hregs sd1 (by simp) (by simp)).trans hd
    have zv : z.regs vv = V := (hregs vv (by simp) (by simp)).trans hv
    have z1 : z.regs one = 1 := (hregs one (by simp) (by simp)).trans h1
    have f1 : Fits w (D + j) := hfit.of_le (by omega)
    have f2 : Fits w (j + 1) := hfit.of_le (by omega)
    unfold fillBody
    wram_exec [zd, hj, zv, z1]
    refine ⟨⟨fun i hi => ?_, fun a ha => ?_, fun r h₁ h₂ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hcp i hi
      · wram_simp
    · wram_simp
      exact hout a (by omega)
    · wram_simp
      exact hregs r h₁ h₂
  obtain ⟨z, hz, ⟨hcp, hout, hregs⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := n)
    (body := fillBody) (N := len) (T := 3)
    (fun j z => (∀ i < j, z.mem (D + i) = V) ∧
      (∀ a, (a < D ∨ D + j ≤ a) → z.mem a = y.mem a) ∧
      ∀ r, r ≠ t → r ≠ kk → z.regs r = y.regs r)
    (fun z hz => (hz.2.2 n (by simp) (by simp)).trans hn) hbody
    (by rw [hk]; exact Nat.zero_le _)
    ⟨fun i hi => absurd hi (by rw [hk]; omega), fun a _ => rfl, fun r _ _ => rfl⟩
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hcp, hout, hregs⟩

/-! #### The calls -/

/-- The bank of `PruneW`. -/
abbrev pbank (C : MembershipCode O) : Fin (C.r + 16) → Fin (64 + (C.r + 114)) := bank (by omega)
/-- Bank register `PruneW.pl`. -/
abbrev qPl : Fin (64 + (C.r + 114)) := ⟨64 + C.r, by omega⟩
/-- Bank register `PruneW.beta`. -/
abbrev qBeta : Fin (64 + (C.r + 114)) := ⟨64 + (C.r + 1), by omega⟩
/-- Bank register `PruneW.half`. -/
abbrev qHalf : Fin (64 + (C.r + 114)) := ⟨64 + (C.r + 2), by omega⟩
/-- Bank register `PruneW.frontier`. -/
abbrev qFr : Fin (64 + (C.r + 114)) := ⟨64 + (C.r + 3), by omega⟩
/-- Bank register `PruneW.res`. -/
abbrev qRes : Fin (64 + (C.r + 114)) := ⟨64 + (C.r + 4), by omega⟩

/-- The bank of `SchreierW`. -/
abbrev sbank (C : MembershipCode O) : Fin 76 → Fin (64 + (C.r + 114)) := bank (by omega)
/-- Bank register `SchreierW.pg`. -/
abbrev sPg : Fin (64 + (C.r + 114)) := ⟨111, by omega⟩
/-- Bank register `SchreierW.nn`. -/
abbrev sNn : Fin (64 + (C.r + 114)) := ⟨112, by omega⟩
/-- Bank register `SchreierW.bp`. -/
abbrev sBp : Fin (64 + (C.r + 114)) := ⟨113, by omega⟩
/-- Bank register `SchreierW.frontier`. -/
abbrev sFr : Fin (64 + (C.r + 114)) := ⟨114, by omega⟩
/-- Bank register `SchreierW.res`. -/
abbrev sRes : Fin (64 + (C.r + 114)) := ⟨115, by omega⟩

/-- The bank of `PermProgToListW`. -/
abbrev tbank (C : MembershipCode O) : Fin 12 → Fin (64 + (C.r + 114)) := bank (by omega)
/-- Bank register `PermProgToListW.pa`. -/
abbrev tPa : Fin (64 + (C.r + 114)) := ⟨64, by omega⟩
/-- Bank register `PermProgToListW.frontier`. -/
abbrev tFr : Fin (64 + (C.r + 114)) := ⟨65, by omega⟩
/-- Bank register `PermProgToListW.res`. -/
abbrev tRes : Fin (64 + (C.r + 114)) := ⟨66, by omega⟩

/-- The bank of `PermOf3ListW`. -/
abbrev lbank (C : MembershipCode O) : Fin 42 → Fin (64 + (C.r + 114)) := bank (by omega)
/-- Bank register `PermOf3ListW.pl`. -/
abbrev lPl : Fin (64 + (C.r + 114)) := ⟨96, by omega⟩
/-- Bank register `PermOf3ListW.beta`. -/
abbrev lBeta : Fin (64 + (C.r + 114)) := ⟨97, by omega⟩
/-- Bank register `PermOf3ListW.frontier`. -/
abbrev lFr : Fin (64 + (C.r + 114)) := ⟨98, by omega⟩
/-- Bank register `PermOf3ListW.res`. -/
abbrev lRes : Fin (64 + (C.r + 114)) := ⟨99, by omega⟩

/-- The bank of `SLPEvalGLW`. -/
abbrev ebank (C : MembershipCode O) : Fin 98 → Fin (64 + (C.r + 114)) := bank (by omega)
/-- Bank register `SLPEvalGLW.pg`. -/
abbrev ePg : Fin (64 + (C.r + 114)) := ⟨138, by omega⟩
/-- Bank register `SLPEvalGLW.pp`. -/
abbrev ePp : Fin (64 + (C.r + 114)) := ⟨139, by omega⟩
/-- Bank register `SLPEvalGLW.dd`. -/
abbrev eDd : Fin (64 + (C.r + 114)) := ⟨140, by omega⟩
/-- Bank register `SLPEvalGLW.beta`. -/
abbrev eBeta : Fin (64 + (C.r + 114)) := ⟨141, by omega⟩
/-- Bank register `SLPEvalGLW.frontier`. -/
abbrev eFr : Fin (64 + (C.r + 114)) := ⟨142, by omega⟩
/-- Bank register `SLPEvalGLW.res`. -/
abbrev eRes : Fin (64 + (C.r + 114)) := ⟨143, by omega⟩

/-- **Pruning** the permutations at `sq` (`PruneW`): the kept permutations at the frontier
(address in `sd`), the address of the length cell of the kept indices in `si`. -/
def pruneCode (C : MembershipCode O) : Code .standard (64 + (C.r + 114)) := ram[
  qPl ← sq; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(PruneW.program C).rename (pbank C)⟫;
  frontier ← qFr; sd ← qRes; t ← *sq; t ← t + one; si ← sd + t ]

theorem prune_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + (C.r + 114)))
    {N : ℕ} {L : List (Equiv.Perm (Fin N))} {q F : ℕ} (hq : y.regs sq = q)
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hone : y.regs one = 1) (hL : PermListAt w y.mem q L F)
    (hfit : Fits w (F + PruneW.alloc C N L.length)) :
    ∃ z, ExecWithin w (pruneCode C) y z (PruneW.time C N L.length + 10) ∧ z.regs sd = F ∧
      z.regs si = F + 1 + L.length ∧ PermListAt w z.mem F (prune O L) (z.regs frontier) ∧
      z.mem (F + 1 + L.length) = (pruneIdx O L).length ∧
      (∀ j (hj : j < (pruneIdx O L).length),
        z.mem (F + 1 + L.length + 1 + j) = (pruneIdx O L)[j]) ∧
      z.regs frontier = F + 2 + 2 * L.length ∧ (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  have hal : PruneW.alloc C N L.length =
      2 + 2 * L.length + citedPolyBound C.c (N + L.length) := rfl
  have hLf := hL.1
  have hLlen := hL.2.1
  unfold pruneCode
  wram_exec [hq, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ qPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ qFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hres₂, hP₂, hcnt₂, hK₂, hfr₂, hmem₂, -, -, -, hout₂⟩ :=
    PruneW.exec_rename C (pbank C) (bank_injective _) hw x₁ (ps := L) (f := F)
      (by show x₁.regs qFr = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs qPl) L F; rw [em₁]; subst hx₁; wram_simp [hq]
          exact hL) hfit
  have hres₂' : y₂.regs qRes = F := hres₂
  have hfr₂' : y₂.regs qFr = F + 2 + 2 * L.length := hfr₂
  have k₂ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → y₂.regs r = y.regs r :=
    fun r hr => (hout₂ r fun k => bank_ne _ k hr).trans (g₁ r hr)
  have y₂sq : y₂.regs sq = q := (k₂ sq (by simp)).trans hq
  have y₂one : y₂.regs one = 1 := (k₂ one (by simp)).trans hone
  have y₂q : y₂.mem q = L.length := by rw [hmem₂ q (by omega), em₁, hLlen]
  have f1 : Fits w (L.length + 1) := hfit.of_le (by rw [hal]; omega)
  have f2 : Fits w (F + (L.length + 1)) := hfit.of_le (by rw [hal]; omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hfr₂', hres₂', y₂sq, y₂q, y₂one]
  refine ⟨by wram_simp, by wram_simp; omega, ?_, ?_, fun j hj => ?_, by wram_simp,
    fun a ha => ?_, fun r hr hf => ?_⟩
  · wram_simp
    rw [← hfr₂']
    exact hP₂
  · wram_simp
    exact hcnt₂
  · wram_simp
    have h := hK₂.2 j hj
    rw [List.getD_eq_getElem _ _ hj] at h
    rw [show F + 1 + L.length + 1 + j = F + 2 + L.length + j by omega]
    exact h
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · have n₁ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ si := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact k₂ r (by omega)

/-- **Schreier generators** (`SchreierW`) of the permutations at `sq`, at the point in `bp`: the
list at the address in `sd`. -/
def schCode : Code .standard (64 + (C.r + 114)) := ram[
  sPg ← sq; sNn ← nn; sBp ← bp; sFr ← frontier;
  ⟪SchreierW.program.rename (sbank C)⟫;
  sd ← sRes; frontier ← sFr ]

theorem sch_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {β : Fin N} {q F : ℕ} (hq : y.regs sq = q)
    (hF : y.regs frontier = F) (hn : y.regs nn = N) (hb : y.regs bp = (β : ℕ))
    (hS : PermListAt w y.mem q S F) (hfit : Fits w (F + SchreierW.alloc N S.length)) :
    ∃ z, ExecWithin w (schCode (C := C)) y z (SchreierW.time N S.length + 6) ∧
      PermProgListAt w z.mem (z.regs sd) (schreier S β) (z.regs frontier) ∧
      F ≤ z.regs sd ∧ z.regs frontier ≤ F + SchreierW.alloc N S.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  unfold schCode
  wram_exec [hq, hn, hb, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ sPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sNn := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ sBp := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hP₂, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩ :=
    SchreierW.exec_rename (sbank C) (bank_injective _) x₁ (S := S) (β := β) (f := F)
      (by show x₁.regs sFr = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs sNn = N; subst hx₁; wram_simp [hn])
      (by show x₁.regs sBp = (β : ℕ); subst hx₁; wram_simp [hb])
      (by show PermListAt w x₁.mem (x₁.regs sPg) S F; rw [em₁]; subst hx₁; wram_simp [hq]
          exact hS) hfit
  have k₂ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → y₂.regs r = y.regs r :=
    fun r hr => (hout₂ r fun k => bank_ne _ k hr).trans (g₁ r hr)
  obtain ⟨R, hR⟩ : ∃ R, y₂.regs sRes = R := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs sFr = F' := ⟨_, rfl⟩
  have hP₂' : PermProgListAt w y₂.mem R (schreier S β) F₂ := by rw [← hR, ← hF₂]; exact hP₂
  have hlo₂' : F ≤ R := by rw [← hR]; exact hlo₂
  have hhi₂' : F₂ ≤ F + SchreierW.alloc N S.length := by rw [← hF₂]; exact hhi₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hR, hF₂]
  refine ⟨by wram_simp; exact hP₂', by wram_simp; exact hlo₂', by wram_simp; exact hhi₂',
    fun a ha => ?_, fun r hr hf => ?_⟩
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · have n₁ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact k₂ r (by omega)

/-- **The permutations of a list of pairs** (`PermProgToListW`) at `sq`: the list at the frontier
(address in `sd`). -/
def ppCode : Code .standard (64 + (C.r + 114)) := ram[
  tPa ← sq; tFr ← frontier;
  ⟪PermProgToListW.program.rename (tbank C)⟫;
  sd ← tRes; frontier ← tFr ]

theorem pp_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {N : ℕ}
    {L : List (Equiv.Perm (Fin N) × SLP)} {q F : ℕ} (hq : y.regs sq = q)
    (hF : y.regs frontier = F) (hL : PermProgListAt w y.mem q L F)
    (hfit : Fits w (F + 1 + L.length)) :
    ∃ z, ExecWithin w (ppCode (C := C)) y z (PermProgToListW.time L.length + 4) ∧ z.regs sd = F ∧
      PermListAt w z.mem F (L.map Prod.fst) (z.regs frontier) ∧
      z.regs frontier = F + 1 + L.length ∧ (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  unfold ppCode
  wram_exec [hq, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ tPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hres₂, hP₂, hfr₂, hmem₂, -, hout₂⟩ :=
    PermProgToListW.exec_rename (tbank C) (bank_injective _) x₁ (L := L) (f := F)
      (by show x₁.regs tFr = F; subst hx₁; wram_simp [hF])
      (by show PermProgListAt w x₁.mem (x₁.regs tPa) L F; rw [em₁]; subst hx₁; wram_simp [hq]
          exact hL) hfit
  have k₂ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → y₂.regs r = y.regs r :=
    fun r hr => (hout₂ r fun k => bank_ne _ k hr).trans (g₁ r hr)
  have hres₂' : y₂.regs tRes = F := hres₂
  have hfr₂' : y₂.regs tFr = F + 1 + L.length := hfr₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hfr₂']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a ha => ?_, fun r hr hf => ?_⟩
  · wram_simp
    rw [← hfr₂']
    exact hP₂
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · have n₁ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact k₂ r (by omega)

/-- **The permutations of `M/3M`** (`PermOf3ListW`) of the matrices at `sq`: the list at the
frontier (address in `sd`). -/
def p3Code : Code .standard (64 + (C.r + 114)) := ram[
  lPl ← sq; lBeta ← beta; lFr ← frontier;
  ⟪PermOf3ListW.program.rename (lbank C)⟫;
  sd ← lRes; frontier ← lFr ]

theorem p3_exec {w : ℕ} (y : Data (64 + (C.r + 114))) {d L : ℕ} {Vs : List (GL (Fin d) ℤ)}
    {q F : ℕ} (hq : y.regs sq = q) (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hV : SingleExponentialLIP.WordRAM.GLListAt w y.mem q Vs F)
    (hL : ∀ g ∈ Vs, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (F + PermOf3ListW.alloc Vs.length d)) :
    ∃ z, ExecWithin w (p3Code (C := C)) y z (PermOf3ListW.time Vs.length d L + 5) ∧
      z.regs sd = F ∧ PermListAt w z.mem F (Vs.map fun g => permOf3 g) (z.regs frontier) ∧
      F + 1 + Vs.length ≤ z.regs frontier ∧
      z.regs frontier ≤ F + PermOf3ListW.alloc Vs.length d ∧
      (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  unfold p3Code
  wram_exec [hq, hbeta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ lPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ lBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ lFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₂, hy₂, hres₂, hP₂, hlo₂, hhi₂, hmem₂, -, -, hout₂⟩ :=
    PermOf3ListW.exec_rename (lbank C) (bank_injective _) x₁ (S := Vs) (f := F) (L := L)
      (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs lFr = F; subst hx₁; wram_simp [hF])
      (by show SingleExponentialLIP.WordRAM.GLListAt w x₁.mem (x₁.regs lPl) Vs F
          rw [em₁]; subst hx₁; wram_simp [hq]
          exact hV) hL hfit
  have k₂ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → y₂.regs r = y.regs r :=
    fun r hr => (hout₂ r fun k => bank_ne _ k hr).trans (g₁ r hr)
  have hres₂' : y₂.regs lRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs lFr = F' := ⟨_, rfl⟩
  have hP₂' : PermListAt w y₂.mem F (Vs.map fun g => permOf3 g) F₂ := by rw [← hF₂]; exact hP₂
  have hlo₂' : F + 1 + Vs.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PermOf3ListW.alloc Vs.length d := by rw [← hF₂]; exact hhi₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hF₂]
  refine ⟨by wram_simp, by wram_simp; exact hP₂', by wram_simp; exact hlo₂',
    by wram_simp; exact hhi₂', fun a ha => ?_, fun r hr hf => ?_⟩
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · have n₁ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact k₂ r (by omega)

/-! #### The values of the kept programs -/

theorem evTime_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.time d L a ≤ SLPEvalGLW.time d L b := by
  unfold SLPEvalGLW.time
  have := Nat.mul_le_mul_right (SLPEvalGLW.bodyTime d L + 2) h
  omega

theorem evAlloc_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    SLPEvalGLW.alloc d L a ≤ SLPEvalGLW.alloc d L b := by
  unfold SLPEvalGLW.alloc
  have := Nat.mul_le_mul_right (GLMulW.alloc d L) h
  omega

/-- Evaluate the program of the pair at the next kept index on the elements at `hp`
(`SLPEvalGLW`) and store the address of the value. -/
def evBody : Code .standard (64 + (C.r + 114)) := ram[
  t ← si1 + kk; t ← *t; t ← t + t; t ← sq1 + t; t ← *t;
  ePg ← hp; ePp ← t; eDd ← dd; eBeta ← beta; eFr ← frontier;
  ⟪SLPEvalGLW.program.rename (ebank C)⟫;
  frontier ← eFr; t ← eRes; u ← sd1 + kk; *u ← t; kk ← kk + one ]

/-- All kept indices. -/
def evLoop : Code .standard (64 + (C.r + 114)) := .loop (.lt kk n) evBody

/-- **The values of the kept programs.** For the pairs at `sq` (`PermProgListAt`) and the indices
whose length cell is at `si`, reserve the list of values at the frontier (address in `sd`), fill
its pointer cells with the sentinel, and evaluate the program of each kept pair on the elements at
`hp`, storing the address of each value. -/
def evl : Code .standard (64 + (C.r + 114)) := ram[
  n ← *si; sd ← frontier; *sd ← n; si1 ← si + one; sq1 ← sq + two; sd1 ← sd + one;
  frontier ← sd1 + n; kk ← #0; ⟪fill⟫; kk ← #0; ⟪evLoop⟫ ]

/-- The invariant of the evaluation loop after `j` values: the registers, the frontier, the
memory below the pointer cells (`m₀`), the values so far, and the sentinel in the other pointer
cells. -/
def EInv (w : ℕ) (y₂ : Data (64 + (C.r + 114))) {N dim : ℕ}
    (Ls : List (Equiv.Perm (Fin N) × SLP)) (K : List ℕ) (H' : List (GL (Fin dim) ℤ))
    (F A : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (z : Data (64 + (C.r + 114))) : Prop :=
  (∀ r : Fin (64 + (C.r + 114)), r.val < 64 → r ≠ frontier → r ≠ kk → r ≠ t → r ≠ u →
      z.regs r = y₂.regs r) ∧
    F + 1 + K.length ≤ z.regs frontier ∧ z.regs frontier ≤ F + 1 + K.length + j * A ∧
    (∀ a < F + 1, z.mem a = m₀ a) ∧
    (∀ j' < j, GLPairAt w z.mem (z.mem (F + 1 + j'))
      (SLP.eval H' (Ls.getD (K.getD j' 0) (1, [])).2) (z.regs frontier)) ∧
    ∀ j', j ≤ j' → j' < K.length → z.mem (F + 1 + j') = 2 ^ w - 1

set_option maxHeartbeats 1000000 in
/-- **One value.** -/
theorem ev_step {w : ℕ} (hw : 2 ≤ w) (y₂ : Data (64 + (C.r + 114))) {N dim L B : ℕ}
    {Ls : List (Equiv.Perm (Fin N) × SLP)} {K : List ℕ} {H' : List (GL (Fin dim) ℤ)}
    {q c P F : ℕ} {m₀ : ℕ → ℕ}
    (hsq1 : y₂.regs sq1 = q + 2) (hsi1 : y₂.regs si1 = c + 1) (hsd1 : y₂.regs sd1 = F + 1)
    (hP : y₂.regs hp = P) (hd : y₂.regs dd = dim) (hbeta : y₂.regs beta = radix w)
    (hone : y₂.regs one = 1)
    (hLs : PermProgListAt w m₀ q Ls F) (hH : GLPairListAt w m₀ P H' F)
    (hcK : ∀ j (hj : j < K.length), m₀ (c + 1 + j) = K[j]) (hcF : c + 1 + K.length ≤ F)
    (hKlt : ∀ k ∈ K, k < Ls.length) (hlen : ∀ z ∈ Ls, z.2.length ≤ B)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ H'}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + 1 + K.length + K.length * SLPEvalGLW.alloc dim L B))
    (z : Data (64 + (C.r + 114)))
    (hz : EInv w y₂ Ls K H' F (SLPEvalGLW.alloc dim L B) m₀ (z.regs kk) z)
    (hlt : z.regs kk < K.length) :
    ∃ z', ExecWithin w evBody z z' (SLPEvalGLW.time dim L B + 16) ∧
      EInv w y₂ Ls K H' F (SLPEvalGLW.alloc dim L B) m₀ (z.regs kk + 1) z' ∧
      z'.regs kk = z.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hz hlt ⊢
  obtain ⟨hreg, hlo, hhi, hmem, hvals, hsent⟩ := hz
  obtain ⟨F₀, hF₀⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₀] at hlo hhi hvals
  obtain ⟨A, hA⟩ : ∃ A, SLPEvalGLW.alloc dim L B = A := ⟨_, rfl⟩
  rw [hA] at hfit hhi ⊢
  have hjA : (j + 1) * A ≤ K.length * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have zsq1 : z.regs sq1 = q + 2 :=
    (hreg sq1 (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsq1
  have zsi1 : z.regs si1 = c + 1 :=
    (hreg si1 (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsi1
  have zsd1 : z.regs sd1 = F + 1 :=
    (hreg sd1 (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsd1
  have zP : z.regs hp = P := (hreg hp (by simp) (by simp) (by simp) (by simp) (by simp)).trans hP
  have zd : z.regs dd = dim := (hreg dd (by simp) (by simp) (by simp) (by simp) (by simp)).trans hd
  have zbeta : z.regs beta = radix w :=
    (hreg beta (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have zone : z.regs one = 1 :=
    (hreg one (by simp) (by simp) (by simp) (by simp) (by simp)).trans hone
  have hKj : K.getD j 0 = K[j] := List.getD_eq_getElem _ _ hlt
  have hkl : K[j] < Ls.length := hKlt _ (List.getElem_mem hlt)
  have hLsf := hLs.1
  have hmF : ∀ a < F, z.mem a = m₀ a := fun a ha => hmem a (by omega)
  have rK : z.mem (c + 1 + j) = K[j] := by rw [hmF _ (by omega), hcK j hlt]
  obtain ⟨PP, hPP⟩ : ∃ p, m₀ (q + 2 + 2 * K[j]) = p := ⟨_, rfl⟩
  have rP : z.mem (q + 2 + (K[j] + K[j])) = PP := by
    rw [hmF _ (by omega), ← hPP]
    congr 1
    omega
  have hSLP : SLPAt z.mem PP (Ls.getD K[j] (1, [])).2 F₀ := by
    rw [List.getD_eq_getElem _ _ hkl, ← hPP]
    exact (((hLs.2.2 K[j] hkl).2).mono_mem hmF).mono (by omega)
  have hPlen : (Ls.getD K[j] (1, [])).2.length ≤ B := by
    rw [List.getD_eq_getElem _ _ hkl]
    exact hlen _ (List.getElem_mem hkl)
  have hal := evAlloc_mono dim L hPlen
  rw [hA] at hal
  have hH₀ : GLPairListAt w z.mem P H' F₀ := (hH.mono_mem hmF).mono (by omega)
  have f1 : Fits w (c + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (K[j] + K[j]) := hfit.of_le (by omega)
  have f3 : Fits w (q + 2 + (K[j] + K[j])) := hfit.of_le (by omega)
  unfold evBody
  wram_exec [zsi1, hj, rK, zsq1, rP, zP, zd, zbeta, hF₀]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → r ≠ t → x₁.regs r = z.regs r := by
    intro r hr ht
    have n₁ : r ≠ ePg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eDd := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y', hy', hR, -, hlo', hhi', hmem', -, -, -, -, hout'⟩ :=
    SLPEvalGLW.exec_rename (ebank C) (bank_injective _) hw x₁ (S := H')
      (P := (Ls.getD K[j] (1, [])).2) (f := F₀) (L := L)
      (by show x₁.regs eFr = F₀; subst hx₁; wram_simp)
      (by show x₁.regs eDd = dim; subst hx₁; wram_simp)
      (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp)
      (by show GLPairListAt w x₁.mem (x₁.regs ePg) H' F₀; rw [em₁]; subst hx₁; wram_simp
          exact hH₀)
      (by show SLPAt x₁.mem (x₁.regs ePp) _ F₀; rw [em₁]; subst hx₁; wram_simp; exact hSLP)
      hLb (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y'.regs eFr = F' := ⟨_, rfl⟩
  obtain ⟨R, hRr⟩ : ∃ p, y'.regs eRes = p := ⟨_, rfl⟩
  have hR' : GLPairAt w y'.mem R (SLP.eval H' (Ls.getD K[j] (1, [])).2) F₁ := by
    rw [← hRr, ← hF₁]; exact hR
  have hlo₁ : F₀ ≤ F₁ := by rw [← hF₁]; exact hlo'
  have hhi₁ : F₁ ≤ F₀ + A := by
    have : y'.regs eFr ≤ F₀ + SLPEvalGLW.alloc dim L (Ls.getD K[j] (1, [])).2.length := hhi'
    omega
  have k' : ∀ r : Fin (64 + (C.r + 114)), r.val < 64 → r ≠ t → y'.regs r = z.regs r :=
    fun r hr ht => (hout' r fun k => bank_ne _ k hr).trans (g₁ r hr ht)
  have y'sd1 : y'.regs sd1 = F + 1 := (k' sd1 (by simp) (by simp)).trans zsd1
  have y'kk : y'.regs kk = j := (k' kk (by simp) (by simp)).trans hj
  have y'one : y'.regs one = 1 := (k' one (by simp) (by simp)).trans zone
  have hm' : ∀ a < F₀, y'.mem a = z.mem a := fun a ha => by rw [hmem' a ha, em₁]
  have hsj : y'.mem (F + 1 + j) = 2 ^ w - 1 := by
    rw [hm' _ (by omega)]
    exact hsent j le_rfl hlt
  have f4 : Fits w (F + 1 + j) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have fF₁ : Fits w F₁ := hfit.of_le (by omega)
  have hcg : ∀ a, y'.mem a < 2 ^ w - 1 → Function.update y'.mem (F + 1 + j) R a = y'.mem a := by
    intro a ha
    by_cases hae : a = F + 1 + j
    · subst hae
      omega
    · rw [Function.update_of_ne hae]
  have post : ∀ z' : Data (64 + (C.r + 114)), z'.mem = Function.update y'.mem (F + 1 + j) R →
      z'.regs frontier = F₁ →
      (∀ r : Fin (64 + (C.r + 114)), r.val < 64 → r ≠ frontier → r ≠ kk → r ≠ t → r ≠ u →
        z'.regs r = y'.regs r) →
      EInv w y₂ Ls K H' F A m₀ (j + 1) z' := by
    intro z' zm zf zr
    refine ⟨fun r hr h₁ h₂ h₃ h₄ => ?_, ?_, ?_, fun a ha => ?_, fun j' hj' => ?_,
      fun j' hj₁ hj₂ => ?_⟩
    · rw [zr r hr h₁ h₂ h₃ h₄, k' r hr h₃]
      exact hreg r hr h₁ h₂ h₃ h₄
    · rw [zf]; omega
    · rw [zf]; omega
    · rw [zm, Function.update_of_ne (by omega), hm' a (by omega)]
      exact hmem a ha
    · rw [zm, zf]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [Function.update_of_ne (show F + 1 + j' ≠ F + 1 + j by omega)]
        have h₀ := hvals j' hj'
        have h₁ : GLPairAt w y'.mem (y'.mem (F + 1 + j'))
            (SLP.eval H' (Ls.getD (K.getD j' 0) (1, [])).2) F₁ := by
          rw [hm' _ (by omega)]
          exact (h₀.mono_mem hm').mono hlo₁
        exact GLPairAt.congr_sent hw fF₁ h₁ hcg
      · rw [Function.update_self, hKj]
        exact GLPairAt.congr_sent hw fF₁ hR' hcg
    · rw [zm, Function.update_of_ne (by omega), hm' _ (by omega)]
      exact hsent j' (by omega) hj₂
  refine WP.of_execWithin hy' ?_
  have htm := evTime_mono dim L hPlen
  wram_exec [hF₁, hRr, y'sd1, y'kk, y'one]
  exact ⟨post _ (by wram_simp) (by wram_simp) (fun r hr h₁ h₂ h₃ h₄ => by wram_simp),
    by wram_simp⟩

set_option maxHeartbeats 1000000 in
/-- **The values of the kept programs.** For pairs `Ls` at `sq` (`PermProgListAt`), indices `K`
of `Ls` whose length cell is at `si`, elements `H'` at `hp` (`GLPairListAt`) with a digit bound
`L` on `⟨H'⟩`, and programs of at most `B` instructions, the fragment writes at the frontier `F`
(address in `sd`) the list of the values `SLP.eval H' (Ls.getD k (1, [])).2` for `k ∈ K`
(`GLPairListAt`). Its pointer cells are reserved first and filled with the sentinel, so storing a
pointer keeps every value computed before (`GLPairAt.congr_sent`). -/
theorem evl_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + (C.r + 114))) {N dim L B : ℕ}
    {Ls : List (Equiv.Perm (Fin N) × SLP)} {K : List ℕ} {H' : List (GL (Fin dim) ℤ)}
    {q c P F : ℕ}
    (hq : y.regs sq = q) (hc : y.regs si = c) (hP : y.regs hp = P) (hF : y.regs frontier = F)
    (hd : y.regs dd = dim) (hbeta : y.regs beta = radix w) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hvv : y.regs vv = 2 ^ w - 1)
    (hLs : PermProgListAt w y.mem q Ls F) (hH : GLPairListAt w y.mem P H' F)
    (hcl : y.mem c = K.length) (hcK : ∀ j (hj : j < K.length), y.mem (c + 1 + j) = K[j])
    (hcF : c + 1 + K.length ≤ F) (hKlt : ∀ k ∈ K, k < Ls.length)
    (hlen : ∀ z ∈ Ls, z.2.length ≤ B)
    (hLb : ∀ g ∈ Subgroup.closure {u | u ∈ H'}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (F + 1 + K.length + K.length * SLPEvalGLW.alloc dim L B)) :
    ∃ z, ExecWithin w evl y z
        (K.length * (SLPEvalGLW.time dim L B + 18) + 5 * K.length + 15) ∧
      z.regs sd = F ∧
      GLPairListAt w z.mem F (K.map fun k => SLP.eval H' (Ls.getD k (1, [])).2)
        (z.regs frontier) ∧
      F + 1 + K.length ≤ z.regs frontier ∧
      z.regs frontier ≤ F + 1 + K.length + K.length * SLPEvalGLW.alloc dim L B ∧
      (∀ a < F, z.mem a = y.mem a) ∧ Keeps y z := by
  have hLsf := hLs.1
  have hfq : Fits w (q + 2) := hfit.of_le (by omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  have hfFK : Fits w (F + 1 + K.length) := hfit.of_le (by omega)
  unfold evl
  wram_exec [hc, hF, hcl, hq, hone, htwo]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update y.mem F K.length := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (64 + (C.r + 114)), r.val < 26 → r ≠ frontier → y₁.regs r = y.regs r := by
    intro r hr hf
    have n₁ : r ≠ n := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sd := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ si1 := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sq1 := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sd1 := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have y₁sd1 : y₁.regs sd1 = F + 1 := by subst hy₁; wram_simp [hF]
  have y₁vv : y₁.regs vv = 2 ^ w - 1 := by subst hy₁; wram_simp [hvv]
  have y₁n : y₁.regs n = K.length := by subst hy₁; wram_simp [hc, hcl]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp [hone]
  have y₁kk : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have y₁sq1 : y₁.regs sq1 = q + 2 := by subst hy₁; wram_simp [hq]
  have y₁si1 : y₁.regs si1 = c + 1 := by subst hy₁; wram_simp [hc]
  have y₁sd : y₁.regs sd = F := by subst hy₁; wram_simp [hF]
  have y₁fr : y₁.regs frontier = F + 1 + K.length := by subst hy₁; wram_simp [hF, hc, hcl]
  obtain ⟨z₁, hz₁, hcp₁, hout₁, hreg₁⟩ := fill_exec y₁ (w := w) y₁sd1 y₁vv y₁n y₁one y₁kk hfFK
  refine WP.of_execWithin hz₁ ?_
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have r₂ : ∀ r : Fin (64 + (C.r + 114)), r ≠ t → r ≠ kk → y₂.regs r = y₁.regs r := by
    intro r h₁ h₂
    rw [← hreg₁ r h₁ h₂]
    subst hy₂
    wram_simp
  have y₂kk : y₂.regs kk = 0 := by subst hy₂; wram_simp
  have m₀F : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega)]
  have hLs₀ : PermProgListAt w y₁.mem q Ls F := hLs.mono_mem m₀F
  have hH₀ : GLPairListAt w y₁.mem P H' F := hH.mono_mem m₀F
  have hcK₀ : ∀ j (hj : j < K.length), y₁.mem (c + 1 + j) = K[j] := fun j hj => by
    rw [m₀F _ (by omega)]
    exact hcK j hj
  have hI₀ : EInv w y₂ Ls K H' F (SLPEvalGLW.alloc dim L B) y₁.mem (y₂.regs kk) y₂ := by
    rw [y₂kk]
    refine ⟨fun r _ _ _ _ _ => rfl, ?_, ?_, fun a ha => ?_, fun j' hj' => absurd hj' (by omega),
      fun j' _ hj₂ => ?_⟩
    · rw [r₂ frontier (by simp) (by simp), y₁fr]
    · rw [r₂ frontier (by simp) (by simp), y₁fr]
      omega
    · rw [em₂, hout₁ a (Or.inl (by omega))]
    · rw [em₂, hcp₁ j' hj₂]
  have y₂n : y₂.regs n = K.length := (r₂ n (by simp) (by simp)).trans y₁n
  obtain ⟨z, hz, hI, -⟩ := ExecWithin.loop_count (index := kk) (limit := n) (N := K.length)
    (body := evBody) (T := SLPEvalGLW.time dim L B + 16)
    (EInv w y₂ Ls K H' F (SLPEvalGLW.alloc dim L B) y₁.mem)
    (fun z hz => (hz.1 n (by simp) (by simp) (by simp) (by simp) (by simp)).trans y₂n)
    (ev_step hw y₂ ((r₂ sq1 (by simp) (by simp)).trans y₁sq1)
      ((r₂ si1 (by simp) (by simp)).trans y₁si1) ((r₂ sd1 (by simp) (by simp)).trans y₁sd1)
      ((r₂ hp (by simp) (by simp)).trans ((g₁ hp (by simp) (by simp)).trans hP))
      ((r₂ dd (by simp) (by simp)).trans ((g₁ dd (by simp) (by simp)).trans hd))
      ((r₂ beta (by simp) (by simp)).trans ((g₁ beta (by simp) (by simp)).trans hbeta))
      ((r₂ one (by simp) (by simp)).trans y₁one) hLs₀ hH₀ hcK₀ hcF hKlt hlen hLb hfit)
    (by rw [y₂kk]; exact Nat.zero_le _) hI₀
  rw [y₂kk, Nat.sub_zero] at hz
  obtain ⟨hreg, hlo, hhi, hmem, hvals, -⟩ := hI
  have hT : K.length * (SLPEvalGLW.time dim L B + 16 + 2) =
      K.length * (SLPEvalGLW.time dim L B + 18) := by ring
  refine WP.of_execWithin hz ⟨by omega, ?_, ⟨?_, ?_, fun k hk => ?_⟩, hlo, hhi, fun a ha => ?_,
    fun r hr hf => ?_⟩
  · rw [hreg sd (by simp) (by simp) (by simp) (by simp) (by simp),
      r₂ sd (by simp) (by simp), y₁sd]
  · rw [List.length_map]
    exact hlo
  · rw [List.length_map, hmem F (by omega), em₁, Function.update_self]
  · rw [List.length_map] at hk
    have h := hvals k hk
    rw [List.getD_eq_getElem _ _ hk] at h
    rw [List.getElem_map]
    exact h
  · rw [hmem a (by omega), m₀F a ha]
  · have n₁ : r ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ u := Fin.ne_of_val_ne (by simp; omega)
    rw [hreg r (by omega) hf n₁ n₂ n₃, r₂ r n₂ n₁, g₁ r hr hf]

/-! #### Bounds and lists -/

theorem pruneAlloc_mono (C : MembershipCode O) (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    PruneW.alloc C N a ≤ PruneW.alloc C N b := by
  unfold PruneW.alloc
  have := citedPolyBound_le_of_le C.c (show N + a ≤ N + b by omega)
  omega

theorem pruneTime_mono (C : MembershipCode O) (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    PruneW.time C N a ≤ PruneW.time C N b := by
  unfold PruneW.time PruneW.bodyTime
  have h₁ := citedPolyBound_le_of_le C.c (show N + a ≤ N + b by omega)
  have := Nat.mul_le_mul h (show citedPolyBound C.c (N + a) + 18 + 2 ≤
    citedPolyBound C.c (N + b) + 18 + 2 by omega)
  omega

theorem schAlloc_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    SchreierW.alloc N a ≤ SchreierW.alloc N b := by
  rw [SchreierW.alloc_eq, SchreierW.alloc_eq]
  have := Nat.mul_le_mul_right (27 * N + 34) (Nat.mul_le_mul_left N h)
  omega

theorem schTime_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    SchreierW.time N a ≤ SchreierW.time N b := by
  rw [SchreierW.time_eq, SchreierW.time_eq]
  have := Nat.mul_le_mul_right (234 * N + 401) (Nat.mul_le_mul_left N h)
  exact Nat.add_le_add_right (Nat.add_le_add_right this _) _

theorem p3Alloc_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    PermOf3ListW.alloc a d ≤ PermOf3ListW.alloc b d := by
  unfold PermOf3ListW.alloc
  have := Nat.mul_le_mul_right (PermOf3W.alloc d) h
  omega

theorem p3Time_mono (d L : ℕ) {a b : ℕ} (h : a ≤ b) :
    PermOf3ListW.time a d L ≤ PermOf3ListW.time b d L := by
  unfold PermOf3ListW.time
  have := Nat.mul_le_mul_right (PermOf3W.time d L + 11) h
  omega

/-- The list written by a selection from a list of elements with inverses. -/
theorem sel_glpair {w : ℕ} {m₁ m₂ : ℕ → ℕ} {q F F' F'' d : ℕ} {l : List (GL (Fin d) ℤ)}
    {K : List ℕ} (hl : GLPairListAt w m₁ q l F) (hK : ∀ k ∈ K, k < l.length) (hFF : F ≤ F')
    (hlo : ∀ a < F, m₂ a = m₁ a) (hcl : m₂ F' = K.length)
    (hcells : ∀ j (hj : j < K.length), m₂ (F' + 1 + j) = m₁ (q + 1 + K[j]))
    (hF'' : F' + 1 + K.length ≤ F'') :
    GLPairListAt w m₂ F' (K.map fun k => l.getD k 1) F'' := by
  refine ⟨by rw [List.length_map]; exact hF'', by rw [List.length_map]; exact hcl,
    fun j hj => ?_⟩
  rw [List.length_map] at hj
  have hKj := hK _ (List.getElem_mem hj)
  rw [List.getElem_map, hcells j hj, List.getD_eq_getElem _ _ hKj]
  exact ((hl.2.2 K[j] hKj).mono_mem hlo).mono (by omega)

/-- The list of matrices written from a list of elements with inverses. -/
theorem fst_gllist {w : ℕ} {m₁ m₂ : ℕ → ℕ} {q F F' F'' d : ℕ} {l : List (GL (Fin d) ℤ)}
    (hl : GLPairListAt w m₁ q l F) (hFF : F ≤ F') (hlo : ∀ a < F, m₂ a = m₁ a)
    (hcl : m₂ F' = l.length)
    (hcells : ∀ k < l.length, m₂ (F' + 1 + k) = m₁ (m₁ (q + 1 + k)))
    (hF'' : F' + 1 + l.length ≤ F'') :
    SingleExponentialLIP.WordRAM.GLListAt w m₂ F' l F'' := by
  refine ⟨hF'', hcl, fun k hk => ?_⟩
  rw [hcells k hk]
  exact (((hl.2.2 k hk).2.1).mono_mem hlo).mono (by omega)

/-- The fixed registers. -/
def Fx (w P₀ Q₀ N b dim : ℕ) (y : Data (64 + (C.r + 114))) : Prop :=
  y.regs ps = P₀ ∧ y.regs ph = Q₀ ∧ y.regs nn = N ∧ y.regs bp = b ∧ y.regs dd = dim ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs vv = 2 ^ w - 1

theorem Fx.keeps {w P₀ Q₀ N b dim : ℕ} {y z : Data (64 + (C.r + 114))}
    (h : Fx w P₀ Q₀ N b dim y) (hk : Keeps y z) : Fx w P₀ Q₀ N b dim z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨(hk ps (by simp) (by simp)).trans h1, (hk ph (by simp) (by simp)).trans h2,
    (hk nn (by simp) (by simp)).trans h3, (hk bp (by simp) (by simp)).trans h4,
    (hk dd (by simp) (by simp)).trans h5, (hk beta (by simp) (by simp)).trans h6,
    (hk half (by simp) (by simp)).trans h7, (hk one (by simp) (by simp)).trans h8,
    (hk two (by simp) (by simp)).trans h9, (hk vv (by simp) (by simp)).trans h10⟩

theorem Fx.set' {w P₀ Q₀ N b dim : ℕ} {y : Data (64 + (C.r + 114))}
    {r : Fin (64 + (C.r + 114))} {v : ℕ} (hr : (7 ≤ r.val ∧ r.val < 18) ∨ 21 ≤ r.val)
    (h : Fx w P₀ Q₀ N b dim y) : Fx w P₀ Q₀ N b dim (y.set r v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have n₁ : ps ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : ph ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : nn ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₄ : bp ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₅ : dd ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₆ : beta ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₇ : half ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₈ : one ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₉ : two ≠ r := Fin.ne_of_val_ne (by simp; omega)
  have n₁₀ : vv ≠ r := Fin.ne_of_val_ne (by simp; omega)
  exact ⟨by wram_simp [h1], by wram_simp [h2], by wram_simp [h3], by wram_simp [h4],
    by wram_simp [h5], by wram_simp [h6], by wram_simp [h7], by wram_simp [h8],
    by wram_simp [h9], by wram_simp [h10]⟩

/-! #### The three phases -/

/-- The cells of the first phase. -/
def allocA (C : MembershipCode O) (N s NS : ℕ) : ℕ :=
  PruneW.alloc C N s + SchreierW.alloc N s + (1 + NS) + PruneW.alloc C N NS

/-- The instructions of the first phase. -/
def timeA (C : MembershipCode O) (N s NS : ℕ) : ℕ :=
  PruneW.time C N s + SchreierW.time N s + PermProgToListW.time NS + PruneW.time C N NS + 40

/-- The cells of the second phase. -/
def allocB (N d L s NS : ℕ) : ℕ := (1 + s) + (1 + NS + NS * SLPEvalGLW.alloc d L (4 * N + 4))

/-- The instructions of the second phase. -/
def timeB (N d L s NS : ℕ) : ℕ :=
  (9 * s + 10) + (NS * (SLPEvalGLW.time d L (4 * N + 4) + 23) + 15) + 10

/-- The cells of the third phase. -/
def allocC (C : MembershipCode O) (d NS : ℕ) : ℕ :=
  (1 + NS) + PermOf3ListW.alloc NS d + PruneW.alloc C (3 ^ d) NS + (1 + NS)

/-- The instructions of the third phase. -/
def timeC (C : MembershipCode O) (d L NS : ℕ) : ℕ :=
  (8 * NS + 9) + PermOf3ListW.time NS d L + PruneW.time C (3 ^ d) NS + (9 * NS + 10) + 20

/-- **First phase**: prune `S`, the Schreier generators of the kept permutations, their
permutations, and their pruning. -/
def phA (C : MembershipCode O) : Code .standard (64 + (C.r + 114)) := ram[
  sq ← ps; ⟪pruneCode C⟫; c1 ← si;
  sq ← sd; ⟪schCode⟫; r2 ← sd;
  sq ← sd; ⟪ppCode⟫;
  sq ← sd; ⟪pruneCode C⟫; c2 ← si ]

set_option maxHeartbeats 4000000 in
theorem phA_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + (C.r + 114)))
    {N dim : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N} {P₀ Q₀ f s NS : ℕ}
    (hFx : Fx w P₀ Q₀ N β dim y) (hf : y.regs frontier = f) (hS : PermListAt w y.mem P₀ S f)
    (hs : S.length = s) (hNS : N * s = NS) (hfit : Fits w (f + allocA C N s NS)) :
    ∃ z, ExecWithin w (phA C) y z (timeA C N s NS) ∧ Fx w P₀ Q₀ N β dim z ∧
      z.regs c1 = f + 1 + s ∧ z.mem (f + 1 + s) = (pruneIdx O S).length ∧
      (∀ j (hj : j < (pruneIdx O S).length), z.mem (f + 1 + s + 1 + j) = (pruneIdx O S)[j]) ∧
      f + 2 + 2 * s ≤ z.regs r2 ∧
      PermProgListAt w z.mem (z.regs r2) (schreier (prune O S) β) (z.regs c2) ∧
      z.mem (z.regs c2) = (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length ∧
      (∀ j (hj : j < (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length),
        z.mem (z.regs c2 + 1 + j) = (pruneIdx O ((schreier (prune O S) β).map Prod.fst))[j]) ∧
      z.regs frontier = z.regs c2 + 1 + (schreier (prune O S) β).length ∧
      z.regs frontier ≤ f + allocA C N s NS ∧ (∀ a < f, z.mem a = y.mem a) := by
  have hK₁len : (pruneIdx O S).length ≤ s := hs ▸ length_pruneIdx_le O S
  have hS₁len : (prune O S).length ≤ s := by
    rw [prune_eq_map_pruneIdx, List.length_map]; exact hK₁len
  have hLslen : (schreier (prune O S) β).length ≤ NS := by
    rw [length_schreier, ← hNS]
    exact Nat.mul_le_mul (length_orbitTransversal_le _ _) hS₁len
  have hal : allocA C N s NS =
      PruneW.alloc C N s + SchreierW.alloc N s + (1 + NS) + PruneW.alloc C N NS := rfl
  have m1 : 2 + 2 * s ≤ PruneW.alloc C N s := by unfold PruneW.alloc; omega
  have m2 := schAlloc_mono N hS₁len
  have m4 := pruneAlloc_mono C N (show ((schreier (prune O S) β).map Prod.fst).length ≤ NS by
    rw [List.length_map]; exact hLslen)
  have m4' : 2 + 2 * NS ≤ PruneW.alloc C N NS := by unfold PruneW.alloc; omega
  have t2 := schTime_mono N hS₁len
  have t3 : PermProgToListW.time (schreier (prune O S) β).length ≤ PermProgToListW.time NS := by
    unfold PermProgToListW.time; omega
  have t4 := pruneTime_mono C N (show ((schreier (prune O S) β).map Prod.fst).length ≤ NS by
    rw [List.length_map]; exact hLslen)
  have hta : timeA C N s NS = PruneW.time C N s + SchreierW.time N s +
      PermProgToListW.time NS + PruneW.time C N NS + 40 := rfl
  have hSf := hS.1
  unfold phA
  wram_exec [hFx.1]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have Fx₁ : Fx w P₀ Q₀ N β dim y₁ := by subst hy₁; exact Fx.set' (by simp) hFx
  have y₁sq : y₁.regs sq = P₀ := by subst hy₁; wram_simp [hFx.1]
  have y₁fr : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  obtain ⟨z₁, hz₁, z₁sd, z₁si, hP₁, hcnt₁, hidx₁, z₁fr, mc₁, k₁⟩ :=
    prune_exec C hw y₁ (N := N) (L := S) y₁sq y₁fr Fx₁.2.2.2.2.2.1 Fx₁.2.2.2.2.2.2.1
      Fx₁.2.2.2.2.2.2.2.1 (by rw [em₁]; exact hS) (hfit.of_le (by rw [hs]; omega))
  rw [hs] at z₁si hcnt₁ hidx₁ z₁fr hz₁
  have Fz₁ := Fx₁.keeps k₁
  refine WP.of_execWithin hz₁ ?_
  wram_exec [z₁si, z₁sd]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have Fx₂ : Fx w P₀ Q₀ N β dim y₂ := by
    subst hy₂
    repeat (refine Fx.set' (by simp) ?_)
    exact Fz₁
  have y₂sq : y₂.regs sq = f := by subst hy₂; wram_simp [z₁sd]
  have y₂fr : y₂.regs frontier = f + 2 + 2 * s := by subst hy₂; wram_simp [z₁fr]
  have y₂c1 : y₂.regs c1 = f + 1 + s := by subst hy₂; wram_simp [z₁si]
  obtain ⟨z₂, hz₂, hP₂, hlo₂, hhi₂, mc₂, k₂⟩ :=
    sch_exec y₂ (S := prune O S) (β := β) y₂sq y₂fr Fx₂.2.2.1 Fx₂.2.2.2.1
      (by rw [em₂, z₁fr.symm]; exact hP₁) (hfit.of_le (by omega))
  obtain ⟨R₂, hR₂⟩ : ∃ p, z₂.regs sd = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ p, z₂.regs frontier = p := ⟨_, rfl⟩
  rw [hR₂, hF₂] at hP₂
  rw [hR₂] at hlo₂
  rw [hF₂] at hhi₂
  have hP₂f := hP₂.1
  have Fz₂ := Fx₂.keeps k₂
  have z₂c1 : z₂.regs c1 = f + 1 + s := (k₂ c1 (by simp) (by simp)).trans y₂c1
  refine WP.of_execWithin hz₂ ?_
  wram_exec [hR₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  have Fx₃ : Fx w P₀ Q₀ N β dim y₃ := by
    subst hy₃
    repeat (refine Fx.set' (by simp) ?_)
    exact Fz₂
  have y₃sq : y₃.regs sq = R₂ := by subst hy₃; wram_simp [hR₂]
  have y₃fr : y₃.regs frontier = F₂ := by subst hy₃; wram_simp [hF₂]
  have y₃c1 : y₃.regs c1 = f + 1 + s := by subst hy₃; wram_simp [z₂c1]
  have y₃r2 : y₃.regs r2 = R₂ := by subst hy₃; wram_simp [hR₂]
  obtain ⟨z₃, hz₃, z₃sd, hP₃, z₃fr, mc₃, k₃⟩ :=
    pp_exec y₃ (L := schreier (prune O S) β) y₃sq y₃fr (by rw [em₃]; exact hP₂)
      (hfit.of_le (by omega))
  have Fz₃ := Fx₃.keeps k₃
  refine WP.of_execWithin hz₃ ?_
  wram_exec [z₃sd]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = z₃.mem := by subst hy₄; rfl
  have Fx₄ : Fx w P₀ Q₀ N β dim y₄ := by
    subst hy₄
    repeat (refine Fx.set' (by simp) ?_)
    exact Fz₃
  have y₄sq : y₄.regs sq = F₂ := by subst hy₄; wram_simp [z₃sd]
  have y₄fr : y₄.regs frontier = F₂ + 1 + (schreier (prune O S) β).length := by
    subst hy₄; wram_simp [z₃fr]
  have y₄c1 : y₄.regs c1 = f + 1 + s := by
    subst hy₄; wram_simp; exact (k₃ c1 (by simp) (by simp)).trans y₃c1
  have y₄r2 : y₄.regs r2 = R₂ := by
    subst hy₄; wram_simp; exact (k₃ r2 (by simp) (by simp)).trans y₃r2
  obtain ⟨z₄, hz₄, -, z₄si, -, hcnt₄, hidx₄, z₄fr, mc₄, k₄⟩ :=
    prune_exec C hw y₄ (N := N) (L := (schreier (prune O S) β).map Prod.fst) y₄sq y₄fr
      Fx₄.2.2.2.2.2.1 Fx₄.2.2.2.2.2.2.1 Fx₄.2.2.2.2.2.2.2.1
      (by rw [em₄, ← z₃fr]; exact hP₃) (hfit.of_le (by omega))
  rw [List.length_map] at z₄si hcnt₄ hidx₄ z₄fr
  have Fz₄ := Fx₄.keeps k₄
  have z₄c1 : z₄.regs c1 = f + 1 + s := (k₄ c1 (by simp) (by simp)).trans y₄c1
  have z₄r2 : z₄.regs r2 = R₂ := (k₄ r2 (by simp) (by simp)).trans y₄r2
  have M : ∀ a < F₂, z₄.mem a = z₂.mem a := fun a ha => by
    rw [mc₄ a (by omega), em₄, mc₃ a ha, em₃]
  have M' : ∀ a < f + 2 + 2 * s, z₄.mem a = z₁.mem a := fun a ha => by
    rw [M a (by omega), mc₂ a ha, em₂]
  refine WP.of_execWithin hz₄ ?_
  wram_exec [z₄si]
  refine ⟨Fx.set' (by simp) Fz₄, by wram_simp [z₄c1], ?_, fun j hj => ?_, ?_, ?_, ?_,
    fun j hj => ?_, ?_, ?_, fun a ha => ?_⟩
  · wram_simp
    rw [M' _ (by omega)]
    exact hcnt₁
  · wram_simp
    rw [M' _ (by omega)]
    exact hidx₁ j hj
  · wram_simp [z₄r2]
    exact hlo₂
  · wram_simp [z₄r2]
    exact (hP₂.mono_mem M).mono (by omega)
  · wram_simp
    exact hcnt₄
  · wram_simp
    exact hidx₄ j hj
  · wram_simp [z₄fr]
    omega
  · wram_simp [z₄fr]
    omega
  · wram_simp
    rw [M' a (by omega), mc₁ a ha, em₁]

/-- **Second phase**: the kept elements `H'`, and the values of the kept programs on them. -/
def phB : Code .standard (64 + (C.r + 114)) := ram[
  sq ← ph; si ← c1; ⟪sel⟫; hp ← sd;
  sq ← r2; si ← c2; ⟪evl⟫; vl ← sd ]

set_option maxHeartbeats 4000000 in
theorem phB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + (C.r + 114))) {N dim L : ℕ}
    {S : List (Equiv.Perm (Fin N))} {β : Fin N} {H : List (GL (Fin dim) ℤ)}
    {P₀ Q₀ f s NS F₄ : ℕ}
    (hFx : Fx w P₀ Q₀ N β dim y) (hs : S.length = s) (hlen : S.length = H.length)
    (hH : GLPairListAt w y.mem Q₀ H f)
    (hc1 : y.regs c1 = f + 1 + s) (hcnt₁ : y.mem (f + 1 + s) = (pruneIdx O S).length)
    (hidx₁ : ∀ j (hj : j < (pruneIdx O S).length),
      y.mem (f + 1 + s + 1 + j) = (pruneIdx O S)[j])
    (hr2 : f + 2 + 2 * s ≤ y.regs r2)
    (hLs : PermProgListAt w y.mem (y.regs r2) (schreier (prune O S) β) (y.regs c2))
    (hcnt₂ : y.mem (y.regs c2) = (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length)
    (hidx₂ : ∀ j (hj : j < (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length),
      y.mem (y.regs c2 + 1 + j) = (pruneIdx O ((schreier (prune O S) β).map Prod.fst))[j])
    (hfr : y.regs frontier = F₄) (hF₄ : F₄ = y.regs c2 + 1 + (schreier (prune O S) β).length)
    (hNS : (schreier (prune O S) β).length ≤ NS)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (F₄ + allocB N dim L s NS)) :
    ∃ z, ExecWithin w (phB (C := C)) y z (timeB N dim L s NS) ∧ Fx w P₀ Q₀ N β dim z ∧
      F₄ ≤ z.regs vl ∧
      GLPairListAt w z.mem (z.regs vl)
        ((pruneIdx O ((schreier (prune O S) β).map Prod.fst)).map fun k =>
          SLP.eval ((pruneIdx O S).map fun k => H.getD k 1)
            ((schreier (prune O S) β).getD k (1, [])).2) (z.regs frontier) ∧
      z.regs frontier ≤ F₄ + allocB N dim L s NS ∧ (∀ a < F₄, z.mem a = y.mem a) := by
  have hK₁lt : ∀ k ∈ pruneIdx O S, k < s := fun k hk => hs ▸ lt_of_mem_pruneIdx O hk
  have hK₁len : (pruneIdx O S).length ≤ s := hs ▸ length_pruneIdx_le O S
  have hK₁H : ∀ k ∈ pruneIdx O S, k < H.length := fun k hk => by
    rw [← hlen, hs]; exact hK₁lt k hk
  have hK₂lt : ∀ k ∈ pruneIdx O ((schreier (prune O S) β).map Prod.fst),
      k < (schreier (prune O S) β).length := fun k hk => by
    have := lt_of_mem_pruneIdx O hk; rwa [List.length_map] at this
  have hK₂len : (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length ≤
      (schreier (prune O S) β).length := by
    have := length_pruneIdx_le O ((schreier (prune O S) β).map Prod.fst)
    rwa [List.length_map] at this
  have hprog := length_prog_schreier_le (prune O S) β
  have hH'sub : ∀ g ∈ (pruneIdx O S).map (fun k => H.getD k 1), g ∈ H := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    rw [List.getD_eq_getElem _ _ (hK₁H k hk)]
    exact List.getElem_mem _
  have hLb : ∀ g ∈ Subgroup.closure {u | u ∈ (pruneIdx O S).map (fun k => H.getD k 1)},
      ∀ r c, digitLen w (g.1 r c).natAbs ≤ L :=
    fun g hg => hL g (Subgroup.closure_mono (fun u hu => hH'sub u hu) hg)
  have hab : allocB N dim L s NS =
      (1 + s) + (1 + NS + NS * SLPEvalGLW.alloc dim L (4 * N + 4)) := rfl
  have htb : timeB N dim L s NS =
      (9 * s + 10) + (NS * (SLPEvalGLW.time dim L (4 * N + 4) + 23) + 15) + 10 := rfl
  have m6 : (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length *
      SLPEvalGLW.alloc dim L (4 * N + 4) ≤ NS * SLPEvalGLW.alloc dim L (4 * N + 4) :=
    Nat.mul_le_mul_right _ (hK₂len.trans hNS)
  have t6 : (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length *
      (SLPEvalGLW.time dim L (4 * N + 4) + 18) ≤ NS * (SLPEvalGLW.time dim L (4 * N + 4) + 18) :=
    Nat.mul_le_mul_right _ (hK₂len.trans hNS)
  have t6' : NS * (SLPEvalGLW.time dim L (4 * N + 4) + 23) =
      NS * (SLPEvalGLW.time dim L (4 * N + 4) + 18) + 5 * NS := by ring
  have hHf := hH.1
  obtain ⟨R₂, hR₂⟩ : ∃ p, y.regs r2 = p := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ p, y.regs c2 = p := ⟨_, rfl⟩
  rw [hR₂, hc₂] at hLs
  rw [hc₂] at hcnt₂ hidx₂ hF₄
  rw [hR₂] at hr2
  have hLsf := hLs.1
  unfold phB
  wram_exec [hFx.2.1, hc1]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y.mem := by subst hy₅; rfl
  have Fx₅ : Fx w P₀ Q₀ N β dim y₅ := by
    subst hy₅
    repeat (refine Fx.set' (by simp) ?_)
    exact hFx
  have y₅sq : y₅.regs sq = Q₀ := by subst hy₅; wram_simp [hFx.2.1]
  have y₅si : y₅.regs si = f + 1 + s := by subst hy₅; wram_simp [hc1]
  have y₅fr : y₅.regs frontier = F₄ := by subst hy₅; wram_simp [hfr]
  have y₅r2 : y₅.regs r2 = R₂ := by subst hy₅; wram_simp [hR₂]
  have y₅c2 : y₅.regs c2 = c₂ := by subst hy₅; wram_simp [hc₂]
  obtain ⟨z₅, hz₅, z₅sd, z₅fr, hcnt₅, hcells₅, mc₅, k₅⟩ :=
    sel_exec y₅ (K := pruneIdx O S) y₅sq y₅si y₅fr Fx₅.2.2.2.2.2.2.2.1
      (by rw [em₅]; exact hcnt₁) (fun j hj => by rw [em₅]; exact hidx₁ j hj) (by omega)
      (by omega) (fun j hj => by have := hK₁H _ (List.getElem_mem hj); omega)
      (hfit.of_le (by omega))
  have hH'₅ : GLPairListAt w z₅.mem F₄ ((pruneIdx O S).map fun k => H.getD k 1)
      (F₄ + 1 + (pruneIdx O S).length) :=
    sel_glpair hH hK₁H (by omega) (fun a ha => by rw [mc₅ a (by omega), em₅]) hcnt₅
      (fun j hj => by rw [hcells₅ j hj, em₅]) le_rfl
  have Fz₅ := Fx₅.keeps k₅
  have z₅r2 : z₅.regs r2 = R₂ := (k₅ r2 (by simp) (by simp)).trans y₅r2
  have z₅c2 : z₅.regs c2 = c₂ := (k₅ c2 (by simp) (by simp)).trans y₅c2
  refine WP.of_execWithin hz₅ ?_
  wram_exec [z₅sd, z₅r2, z₅c2]
  refine WP.name fun y₆ hy₆ => ?_
  have em₆ : y₆.mem = z₅.mem := by subst hy₆; rfl
  have Fx₆ : Fx w P₀ Q₀ N β dim y₆ := by
    subst hy₆
    repeat (refine Fx.set' (by simp) ?_)
    exact Fz₅
  have y₆sq : y₆.regs sq = R₂ := by subst hy₆; wram_simp [z₅r2]
  have y₆si : y₆.regs si = c₂ := by subst hy₆; wram_simp [z₅c2]
  have y₆hp : y₆.regs hp = F₄ := by subst hy₆; wram_simp [z₅sd]
  have y₆fr : y₆.regs frontier = F₄ + 1 + (pruneIdx O S).length := by
    subst hy₆; wram_simp [z₅fr]
  have M₆ : ∀ a < F₄, y₆.mem a = y.mem a := fun a ha => by rw [em₆, mc₅ a ha, em₅]
  obtain ⟨z₆, hz₆, z₆sd, hV₆, hlo₆, hhi₆, mc₆, k₆⟩ :=
    evl_exec hw y₆ (Ls := schreier (prune O S) β)
      (K := pruneIdx O ((schreier (prune O S) β).map Prod.fst))
      (H' := (pruneIdx O S).map fun k => H.getD k 1) (B := 4 * N + 4) (L := L)
      y₆sq y₆si y₆hp y₆fr Fx₆.2.2.2.2.1 Fx₆.2.2.2.2.2.1 Fx₆.2.2.2.2.2.2.2.1
      Fx₆.2.2.2.2.2.2.2.2.1 Fx₆.2.2.2.2.2.2.2.2.2
      ((hLs.mono_mem fun a ha => M₆ a (by omega)).mono (by omega))
      (by rw [em₆]; exact hH'₅) (by rw [M₆ _ (by omega)]; exact hcnt₂)
      (fun j hj => by rw [M₆ _ (by omega)]; exact hidx₂ j hj) (by omega) hK₂lt hprog hLb
      (hfit.of_le (by omega))
  have Fz₆ := Fx₆.keeps k₆
  refine WP.of_execWithin hz₆ ?_
  wram_exec [z₆sd]
  refine ⟨Fx.set' (by simp) Fz₆, by wram_simp; omega, by wram_simp; exact hV₆,
    by wram_simp; omega, fun a ha => ?_⟩
  wram_simp
  rw [mc₆ a (by omega), M₆ a ha]

/-- **Third phase**: the matrices of the values, their permutations of `M/3M`, their pruning,
and the kept values (address in `sd`). -/
def phC (C : MembershipCode O) : Code .standard (64 + (C.r + 114)) := ram[
  sq ← vl; ⟪fst⟫;
  sq ← sd; ⟪p3Code⟫;
  sq ← sd; ⟪pruneCode C⟫;
  sq ← vl; ⟪sel⟫ ]

set_option maxHeartbeats 4000000 in
theorem phC_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + (C.r + 114)))
    {N dim L : ℕ} {β : Fin N} {V : List (GL (Fin dim) ℤ)} {P₀ Q₀ F₅ F₆ NS : ℕ}
    (hFx : Fx w P₀ Q₀ N β dim y) (hvl : y.regs vl = F₅) (hfr : y.regs frontier = F₆)
    (hV : GLPairListAt w y.mem F₅ V F₆) (hVlen : V.length ≤ NS)
    (hLV : ∀ g ∈ V, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (F₆ + allocC C dim NS)) :
    ∃ z, ExecWithin w (phC C) y z (timeC C dim L NS) ∧ Fx w P₀ Q₀ N β dim z ∧
      F₆ ≤ z.regs sd ∧
      GLPairListAt w z.mem (z.regs sd) (pruneBy O (fun g => permOf3 g) V) (z.regs frontier) ∧
      z.regs frontier ≤ F₆ + allocC C dim NS ∧ (∀ a < F₆, z.mem a = y.mem a) := by
  have hac : allocC C dim NS =
      (1 + NS) + PermOf3ListW.alloc NS dim + PruneW.alloc C (3 ^ dim) NS + (1 + NS) := rfl
  have htc : timeC C dim L NS = (8 * NS + 9) + PermOf3ListW.time NS dim L +
      PruneW.time C (3 ^ dim) NS + (9 * NS + 10) + 20 := rfl
  have hK₃lt : ∀ k ∈ pruneIdx O (V.map fun g => permOf3 g), k < V.length := fun k hk => by
    have := lt_of_mem_pruneIdx O hk; rwa [List.length_map] at this
  have hK₃len : (pruneIdx O (V.map fun g => permOf3 g)).length ≤ V.length := by
    have := length_pruneIdx_le O (V.map fun g => permOf3 g); rwa [List.length_map] at this
  have m8 := p3Alloc_mono dim hVlen
  have m9 := pruneAlloc_mono C (3 ^ dim) hVlen
  have m9' : 2 + 2 * NS ≤ PruneW.alloc C (3 ^ dim) NS := by unfold PruneW.alloc; omega
  have t8 := p3Time_mono dim L hVlen
  have t9 := pruneTime_mono C (3 ^ dim) hVlen
  have hVf := hV.1
  unfold phC
  wram_exec [hvl]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y.mem := by subst hy₇; rfl
  have Fx₇ : Fx w P₀ Q₀ N β dim y₇ := by subst hy₇; exact Fx.set' (by simp) hFx
  have y₇sq : y₇.regs sq = F₅ := by subst hy₇; wram_simp [hvl]
  have y₇fr : y₇.regs frontier = F₆ := by subst hy₇; wram_simp [hfr]
  have y₇vl : y₇.regs vl = F₅ := by subst hy₇; wram_simp [hvl]
  obtain ⟨z₇, hz₇, z₇sd, z₇fr, hcnt₇, hcells₇, mc₇, k₇⟩ :=
    fst_exec y₇ (len := V.length) y₇sq y₇fr Fx₇.2.2.2.2.2.2.2.1
      (by rw [em₇]; exact hV.2.1) (by omega)
      (fun k hk => by rw [em₇]; have := (hV.2.2 k hk).1; omega)
      (hfit.of_le (by omega))
  have hG₇ : SingleExponentialLIP.WordRAM.GLListAt w z₇.mem F₆ V (F₆ + 1 + V.length) :=
    fst_gllist hV le_rfl (fun a ha => by rw [mc₇ a ha, em₇]) hcnt₇
      (fun k hk => by rw [hcells₇ k hk, em₇]) le_rfl
  have Fz₇ := Fx₇.keeps k₇
  have z₇vl : z₇.regs vl = F₅ := (k₇ vl (by simp) (by simp)).trans y₇vl
  refine WP.of_execWithin hz₇ ?_
  wram_exec [z₇sd]
  refine WP.name fun y₈ hy₈ => ?_
  have em₈ : y₈.mem = z₇.mem := by subst hy₈; rfl
  have Fx₈ : Fx w P₀ Q₀ N β dim y₈ := by subst hy₈; exact Fx.set' (by simp) Fz₇
  have y₈sq : y₈.regs sq = F₆ := by subst hy₈; wram_simp [z₇sd]
  have y₈fr : y₈.regs frontier = F₆ + 1 + V.length := by subst hy₈; wram_simp [z₇fr]
  have y₈vl : y₈.regs vl = F₅ := by subst hy₈; wram_simp [z₇vl]
  obtain ⟨z₈, hz₈, z₈sd, hP₈, hlo₈, hhi₈, mc₈, k₈⟩ :=
    p3_exec y₈ (Vs := V) (L := L) y₈sq y₈fr Fx₈.2.2.2.2.2.1 (by rw [em₈]; exact hG₇) hLV
      (hfit.of_le (by omega))
  obtain ⟨F₈, hF₈⟩ : ∃ p, z₈.regs frontier = p := ⟨_, rfl⟩
  rw [hF₈] at hP₈ hlo₈ hhi₈
  have Fz₈ := Fx₈.keeps k₈
  have z₈vl : z₈.regs vl = F₅ := (k₈ vl (by simp) (by simp)).trans y₈vl
  refine WP.of_execWithin hz₈ ?_
  wram_exec [z₈sd]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = z₈.mem := by subst hy₉; rfl
  have Fx₉ : Fx w P₀ Q₀ N β dim y₉ := by subst hy₉; exact Fx.set' (by simp) Fz₈
  have y₉sq : y₉.regs sq = F₆ + 1 + V.length := by subst hy₉; wram_simp [z₈sd]
  have y₉fr : y₉.regs frontier = F₈ := by subst hy₉; wram_simp [hF₈]
  have y₉vl : y₉.regs vl = F₅ := by subst hy₉; wram_simp [z₈vl]
  obtain ⟨z₉, hz₉, -, z₉si, -, hcnt₉, hidx₉, z₉fr, mc₉, k₉⟩ :=
    prune_exec C hw y₉ (N := 3 ^ dim) (L := V.map fun g => permOf3 g) y₉sq y₉fr
      Fx₉.2.2.2.2.2.1 Fx₉.2.2.2.2.2.2.1 Fx₉.2.2.2.2.2.2.2.1 (by rw [em₉]; exact hP₈)
      (hfit.of_le (by rw [List.length_map]; omega))
  rw [List.length_map] at z₉si hcnt₉ hidx₉ z₉fr hz₉
  have Fz₉ := Fx₉.keeps k₉
  have z₉vl : z₉.regs vl = F₅ := (k₉ vl (by simp) (by simp)).trans y₉vl
  refine WP.of_execWithin hz₉ ?_
  wram_exec [z₉vl]
  refine WP.name fun y₁₀ hy₁₀ => ?_
  have em₁₀ : y₁₀.mem = z₉.mem := by subst hy₁₀; rfl
  have Fx₁₀ : Fx w P₀ Q₀ N β dim y₁₀ := by subst hy₁₀; exact Fx.set' (by simp) Fz₉
  have y₁₀sq : y₁₀.regs sq = F₅ := by subst hy₁₀; wram_simp [z₉vl]
  have y₁₀si : y₁₀.regs si = F₈ + 1 + V.length := by subst hy₁₀; wram_simp; exact z₉si
  have y₁₀fr : y₁₀.regs frontier = F₈ + 2 + 2 * V.length := by
    subst hy₁₀; wram_simp; exact z₉fr
  have M₁₀ : ∀ a < F₆, y₁₀.mem a = y.mem a := fun a ha => by
    rw [em₁₀, mc₉ a (by omega), em₉, mc₈ a (by omega), em₈, mc₇ a ha, em₇]
  obtain ⟨z₁₀, hz₁₀, z₁₀sd, z₁₀fr, hcnt₁₀, hcells₁₀, mc₁₀, k₁₀⟩ :=
    sel_exec y₁₀ (K := pruneIdx O (V.map fun g => permOf3 g)) y₁₀sq y₁₀si y₁₀fr
      Fx₁₀.2.2.2.2.2.2.2.1 (by rw [em₁₀]; exact hcnt₉)
      (fun j hj => by rw [em₁₀]; exact hidx₉ j hj) (by omega) (by omega)
      (fun j hj => by have := hK₃lt _ (List.getElem_mem hj); omega)
      (hfit.of_le (by omega))
  have hR : GLPairListAt w z₁₀.mem (F₈ + 2 + 2 * V.length)
      ((pruneIdx O (V.map fun g => permOf3 g)).map fun k => V.getD k 1)
      (F₈ + 2 + 2 * V.length + 1 + (pruneIdx O (V.map fun g => permOf3 g)).length) :=
    sel_glpair hV hK₃lt (by omega)
      (fun a ha => by rw [mc₁₀ a (by omega), M₁₀ a ha]) hcnt₁₀
      (fun j hj => by
        have := hK₃lt _ (List.getElem_mem hj)
        rw [hcells₁₀ j hj, M₁₀ _ (by omega)]) le_rfl
  have hfin : pruneBy O (fun g => permOf3 g) V =
      (pruneIdx O (V.map fun g => permOf3 g)).map fun k => V.getD k 1 :=
    pruneBy_eq_map_pruneIdx O _ V 1
  refine WP.of_execWithin hz₁₀ ⟨by omega, Fx₁₀.keeps k₁₀, by rw [z₁₀sd]; omega, ?_, ?_,
    fun a ha => ?_⟩
  · rw [z₁₀sd, z₁₀fr, hfin]
    exact hR
  · rw [z₁₀fr]
    omega
  · rw [mc₁₀ a (by omega), M₁₀ a ha]

/-! #### The program -/

/-- **The generators of the next stabilizer** (following `StabGensF.stabGens_eq`): compute the
sentinel, then the three phases (`phA`, `phB`, `phC`). The output list is allocated after the
last oracle call. -/
def program (C : MembershipCode O) : Code .standard (64 + (C.r + 114)) := ram[
  one ← #1; two ← #2; tmp ← width%; tmp ← tmp - one; vv ← one <<< tmp; vv ← vv - one;
  vv ← vv + vv; vv ← vv + one;
  ⟪phA C⟫; ⟪phB⟫; ⟪phC C⟫; res ← sd ]

/-- The cells used above the frontier, for degree `N`, dimension `d`, digit bound `L` and `s`
generators (`N s` bounds the number of Schreier generators, `4 N + 4` their program lengths). -/
def alloc (C : MembershipCode O) (N d L s : ℕ) : ℕ :=
  allocA C N s (N * s) + allocB N d L s (N * s) + allocC C d (N * s)

/-- The instruction bound. -/
def time (C : MembershipCode O) (N d L s : ℕ) : ℕ :=
  timeA C N s (N * s) + timeB N d L s (N * s) + timeC C d L (N * s) + 10

set_option maxHeartbeats 4000000 in
/-- **The generators of the next stabilizer on the word RAM** (refines the right-hand side of
`StabGensF.stabGens_eq`, hence `TwoAdic.stabGens` for `S = H.map (comb i x)` and `β = pt i x x`,
see `exec_stabGens`). With `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, `N` in `nn`, `β` in
`bp`, `d` in `dd`, permutations `S` of degree `N` at `ps` (`PermListAt`) and as many elements `H`
of `GL_d(ℤ)` at `ph` (`GLPairListAt`), all below the frontier `f`, a digit bound `L` on the
entries of every element of `⟨H⟩`, and `f + alloc C N d L |S|` fitting a word, the program writes
`pruneBy O permOf3 ((pruneBy O Prod.fst (schreier (prune O S) β)).map
fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2)` (`GLPairListAt`, records shared
with the values computed) and leaves its address in `res`, within `time C N d L |S|`
instructions, with three calls of `PruneW` (each calling the membership code once per entry).
All new cells lie in `[f, f + alloc C N d L |S|)`. Memory below `f` and the registers `ps`, `ph`,
`nn`, `bp`, `dd`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + (C.r + 114)))
    {N dim L : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N} {H : List (GL (Fin dim) ℤ)}
    {f : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hd : x.regs dd = dim) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs ps) S f) (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hlen : S.length = H.length)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C N dim L S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N dim L S.length) ∧
      GLPairListAt w y.mem (y.regs res) (pruneBy O (fun g => permOf3 g)
        ((pruneBy O Prod.fst (schreier (prune O S) β)).map
          fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C N dim L S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs ps = x.regs ps ∧ y.regs ph = x.regs ph ∧
      y.regs nn = N ∧ y.regs bp = (β : ℕ) ∧ y.regs dd = dim ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨s, hs⟩ : ∃ s, S.length = s := ⟨_, rfl⟩
  rw [hs] at hfit ⊢
  obtain ⟨NS, hNS⟩ : ∃ a, N * s = a := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hP₀] at hS
  rw [hQ₀] at hH
  have hal : alloc C N dim L s = allocA C N s NS + allocB N dim L s NS + allocC C dim NS := by
    rw [← hNS]; rfl
  have htm : time C N dim L s = timeA C N s NS + timeB N dim L s NS + timeC C dim L NS + 10 := by
    rw [← hNS]; rfl
  have hS₁len : (prune O S).length ≤ s := by
    rw [prune_eq_map_pruneIdx, List.length_map]; exact hs ▸ length_pruneIdx_le O S
  have hLslen : (schreier (prune O S) β).length ≤ NS := by
    rw [length_schreier, ← hNS]
    exact Nat.mul_le_mul (length_orbitTransversal_le _ _) hS₁len
  have hK₂len : (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).length ≤
      (schreier (prune O S) β).length := by
    have := length_pruneIdx_le O ((schreier (prune O S) β).map Prod.fst)
    rwa [List.length_map] at this
  -- word facts
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + alloc C N dim L s < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have f1 : Fits w 1 := f2.of_le (by norm_num)
  unfold program
  wram_exec [hsh, hV2]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have Fx₁ : Fx w P₀ Q₀ N β dim y₁ := by
    subst hy₁
    exact ⟨by wram_simp [hP₀], by wram_simp [hQ₀], by wram_simp [hn], by wram_simp [hb],
      by wram_simp [hd], by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp,
      by wram_simp, by wram_simp⟩
  have y₁fr : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  obtain ⟨zA, hzA, FxA, hc1A, hcnt1A, hidx1A, hr2A, hLsA, hcnt2A, hidx2A, hfrA, hhiA, mcA⟩ :=
    phA_exec C hw y₁ (S := S) (β := β) Fx₁ y₁fr (by rw [em₁]; exact hS) hs hNS
      (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hzA ?_
  have hHA : GLPairListAt w zA.mem Q₀ H f :=
    hH.mono_mem fun a ha => by rw [mcA a ha, em₁]
  obtain ⟨zB, hzB, FxB, hloB, hVB, hhiB, mcB⟩ :=
    phB_exec hw zA (H := H) (L := L) (NS := NS) FxA hs hlen hHA hc1A hcnt1A hidx1A hr2A hLsA
      hcnt2A hidx2A hfrA rfl hLslen hL (hfit.of_le (by rw [hal]; omega))
  refine WP.seq (WP.of_execWithin hzB ?_)
  obtain ⟨zC, hzC, FxC, hloC, hRC, hhiC, mcC⟩ :=
    phC_exec C hw zB (L := L) (NS := NS) FxB rfl rfl hVB
      (by rw [List.length_map]; omega)
      (fun g hg i j => by
        rw [List.mem_map] at hg
        obtain ⟨k, -, rfl⟩ := hg
        refine hL _ (Subgroup.closure_mono (fun u hu => ?_) (SLP.eval_mem_closure _ _)) i j
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hu
        have hk'' : k' < H.length := by rw [← hlen]; exact lt_of_mem_pruneIdx O hk'
        show H.getD k' 1 ∈ H
        rw [List.getD_eq_getElem _ _ hk'']
        exact List.getElem_mem hk'')
      (hfit.of_le (by rw [hal]; omega))
  refine WP.seq (WP.of_execWithin hzC ?_)
  have hVeq : (pruneBy O Prod.fst (schreier (prune O S) β)).map
      (fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2) =
      (pruneIdx O ((schreier (prune O S) β).map Prod.fst)).map fun k =>
        SLP.eval ((pruneIdx O S).map fun k => H.getD k 1)
          ((schreier (prune O S) β).getD k (1, [])).2 := by
    rw [pruneBy_eq_map_pruneIdx O Prod.fst _ (1, []), List.map_map]
    rfl
  have hLsAf := hLsA.1
  have hVBf := hVB.1
  have mAll : ∀ c < f, zC.mem c = x.mem c := fun c hc => by
    rw [mcC c (by omega), mcB c (by omega), mcA c hc, em₁]
  wram_exec
  refine ⟨by wram_simp; rw [hVeq]; exact hRC, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun c hc => by wram_simp; exact mAll c hc, ?_, ?_,
    by wram_simp; exact FxC.2.2.1, by wram_simp; exact FxC.2.2.2.1,
    by wram_simp; exact FxC.2.2.2.2.1, by wram_simp; exact FxC.2.2.2.2.2.1,
    by wram_simp; exact FxC.2.2.2.2.2.2.1⟩
  · wram_simp; rw [FxC.1, hP₀]
  · wram_simp; rw [FxC.2.1, hQ₀]

/-- **The generators of the next stabilizer on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (64 + (C.r + 114)) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {N dim L : ℕ}
    {S : List (Equiv.Perm (Fin N))} {β : Fin N} {H : List (GL (Fin dim) ℤ)} {f : ℕ}
    (hf : x.regs (gr frontier) = f) (hn : x.regs (gr nn) = N) (hb : x.regs (gr bp) = (β : ℕ))
    (hd : x.regs (gr dd) = dim) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hS : PermListAt w x.mem (x.regs (gr ps)) S f)
    (hH : GLPairListAt w x.mem (x.regs (gr ph)) H f) (hlen : S.length = H.length)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C N dim L S.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N dim L S.length) ∧
      GLPairListAt w y.mem (y.regs (gr res)) (pruneBy O (fun g => permOf3 g)
        ((pruneBy O Prod.fst (schreier (prune O S) β)).map
          fun z => SLP.eval ((pruneIdx O S).map fun k => H.getD k 1) z.2))
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc C N dim L S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr ps) = x.regs (gr ps) ∧
      y.regs (gr ph) = x.regs (gr ph) ∧ y.regs (gr nn) = N ∧ y.regs (gr bp) = (β : ℕ) ∧
      y.regs (gr dd) = dim ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec C hw (x.comap gr) hf hn hb hd hbeta hhalf hS hH hlen hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

/-- **`TwoAdic.stabGens` on the word RAM.** `exec` for the combined generators
`S = H.map (comb i x)` of degree `N = 3^d + 2^d` and the base point `β = 3^d` (`pt i x x`): the
program writes `TwoAdic.stabGens O i x H` (`StabGensF.stabGens_eq`). -/
theorem exec_stabGens (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + (C.r + 114))) {dim L i : ℕ} {xv : Fin dim → ℤ}
    {H : List (GL (Fin dim) ℤ)} {f : ℕ} (hf : x.regs frontier = f)
    (hn : x.regs nn = 3 ^ dim + 2 ^ dim) (hb : x.regs bp = 3 ^ dim) (hd : x.regs dd = dim)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs ps) (H.map (TwoAdic.comb i xv)) f)
    (hH : GLPairListAt w x.mem (x.regs ph) H f)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ H}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C (3 ^ dim + 2 ^ dim) dim L H.length)) :
    ∃ y, ExecWithin w (program C) x y (time C (3 ^ dim + 2 ^ dim) dim L H.length) ∧
      GLPairListAt w y.mem (y.regs res) (TwoAdic.stabGens O i xv H) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C (3 ^ dim + 2 ^ dim) dim L H.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs ps = x.regs ps ∧ y.regs ph = x.regs ph ∧
      y.regs nn = 3 ^ dim + 2 ^ dim ∧ y.regs dd = dim ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hl : (H.map (TwoAdic.comb i xv)).length = H.length := List.length_map _
  obtain ⟨y, hy, hR, hlo, hhi, hmem, h₁, h₂, h₃, -, h₅, h₆, h₇⟩ :=
    exec C hw x (β := TwoAdic.pt i xv xv) (L := L) hf hn
      (by rw [hb, LiftW.pt_self_val]) hd hbeta hhalf hS hH hl hL (by rw [hl]; exact hfit)
  rw [hl] at hy hhi
  rw [← StabGensF.stabGens_eq] at hR
  exact ⟨y, hy, hR, hlo, hhi, hmem, h₁, h₂, h₃, h₅, h₆, h₇⟩

end StabGensW






end SingleExponentialLIP.WordRAM
