import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.WordRAM.MV13.VFilterF

/-!
# [MV13] on the word RAM: `VFilter` (Algorithm 3)

The word-RAM program `VFilterW.program` computes `VFilter` of [MV13, Algorithm 3] exactly: from a
list of records (`VNListAt`) of the vectors `U`, it writes a list of records of
`ShortestVectorLIP.MV13.vFilterZ U` and its length. The records of the output are those of the input
(shared, not copied). It proves no numbered lemma of the paper; the algorithm is the one of
`MV13.vFilterZ`, in the form of `VFilterF.vFilterZ_eq` (`WordRAM/MV13/VFilterF.lean`).

## The program

1. **Sort** (`sortBody`, once per entry `U[i]`): compare the squared norm stored in the record of
   `U[i]` with the integer `0` (`IntCmp`); if it is nonzero, insert the record into the sorted list
   `S` (`ins`): count the entries of `S` of squared norm at most `‖U[i]‖²` (`scan`, one `IntCmp`
   each), then write a fresh array at the frontier: the entries before that position
   (`ArrayCopy`), the record of `U[i]`, and the remaining entries (`ArrayCopy`). This is
   `VFilterF.sortF U`, the insertion sort from the left that equals the `mergeSort` of `vFilterZ`.
2. **Filter** (`foldBody`, once per entry `S[k]`): evaluate `VFilterF.testF V S[k]`, that is
   `⟨v, S[k]⟩ < ‖v‖²` for every `v` of the current list `V` (`test`: one inner product `LLLDotW`
   and one `IntCmp` per `v`), and if it holds append the record of `S[k]` to `V` (`AppendW`, a
   fresh copy of the array).

All data are persistent: the program writes only at or above the frontier, so every list built
before stays valid (`VNListAt.mono_mem`).

## Costs

For squared norms below `2 ^ b`, every integer compared has at most `b + 1` bits, so a comparison
costs at most `cmpTime b = 12 b + 40` instructions, and an inner product `LLLVec.time m (b + 2)`
instructions and `LLLVec.alloc m (b + 2)` cells (`dot_exec` with `X = 2 ^ b`, `K = b + 2`). With
`N = |U|`, the sort costs `O(N² b)` and the filter `O(N² m b²)` instructions; the bound
`time m N b` is also the cell bound, and `time_le : time m N b ≤ 2 ^ 40 (N + 1)² (m + 1) (b + 1)⁴`.

## Registers

`160` registers: the bank `0, …, 79` for the subroutines (`LLLDotW` in `0, …, 79`, `IntCmp` in
`0, …, 17`, `AppendW` in `0, …, 15`, `ArrayCopy` in `0, …, 6`), the internal registers
`80, …, 96`, and the interface `pu 140, nu 141, pz 142, len 143, beta 144, frontier 145, res 146,
nres 147`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open VFilterF

namespace VFilterW

/-! ### Registers -/

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 160 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 160 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 160 := 2
/-- The array of `AppendW` (bank register `AppendW.pl`). -/
abbrev aPl : Fin 160 := 7
/-- The length of `AppendW` (bank register `AppendW.n`). -/
abbrev aN : Fin 160 := 8
/-- The new cell of `AppendW` (bank register `AppendW.val`). -/
abbrev aVal : Fin 160 := 9
/-- The frontier of `AppendW` (bank register `AppendW.frontier`). -/
abbrev aFrontier : Fin 160 := 10
/-- The result of `AppendW` (bank register `AppendW.res`). -/
abbrev aRes : Fin 160 := 11
/-- The first operand of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev cPa : Fin 160 := 12
/-- The second operand of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev cPb : Fin 160 := 13
/-- The answer of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev cOrd : Fin 160 := 14
/-- The radix of `LLLDotW` (bank register `LLLDotW.beta`). -/
abbrev dBeta : Fin 160 := 57
/-- The frontier of `LLLDotW` (bank register `LLLDotW.frontier`). -/
abbrev dFrontier : Fin 160 := 59
/-- The result of `LLLDotW` (bank register `LLLDotW.res`). -/
abbrev dRes : Fin 160 := 60
/-- The first vector of `LLLDotW` (bank register `LLLDotW.pa`). -/
abbrev dPa : Fin 160 := 64
/-- The second vector of `LLLDotW` (bank register `LLLDotW.pb`). -/
abbrev dPb : Fin 160 := 65
/-- The length of `LLLDotW` (bank register `LLLDotW.len`). -/
abbrev dLen : Fin 160 := 66
/-- The accumulator of `LLLDotW` (bank register `LLLDotW.acc`). -/
abbrev dAcc : Fin 160 := 67
/-- Constant one. -/
abbrev one : Fin 160 := 80
/-- Constant two. -/
abbrev two : Fin 160 := 81
/-- The index `i` into `U` (sort). -/
abbrev ui : Fin 160 := 82
/-- The array of the sorted list `S`. -/
abbrev ps : Fin 160 := 83
/-- The length of `S`. -/
abbrev ns : Fin 160 := 84
/-- The current record. -/
abbrev rcd : Fin 160 := 85
/-- The pointer to the squared norm of the vector to insert. -/
abbrev qn : Fin 160 := 86
/-- The index `j` into `S` (scan). -/
abbrev sj : Fin 160 := 87
/-- The count of the scan: the insertion position. -/
abbrev cnt : Fin 160 := 88
/-- Scratch. -/
abbrev t : Fin 160 := 89
/-- Scratch. -/
abbrev s : Fin 160 := 90
/-- The index `k` into `S` (filter). -/
abbrev sk : Fin 160 := 91
/-- The array of the list `V` of kept vectors. -/
abbrev pv : Fin 160 := 92
/-- The length of `V`. -/
abbrev nv : Fin 160 := 93
/-- The index `l` into `V` (test). -/
abbrev vl : Fin 160 := 94
/-- The result of the test: `1` while every comparison holds. -/
abbrev flag : Fin 160 := 95
/-- The pointer to the vector tested. -/
abbrev pvu : Fin 160 := 96
/-- Input: the list `U` of records (preserved). -/
abbrev pu : Fin 160 := 140
/-- Input: `|U|` (preserved). -/
abbrev nu : Fin 160 := 141
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 160 := 142
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 160 := 143
/-- The radix (preserved). -/
abbrev beta : Fin 160 := 144
/-- The frontier. -/
abbrev frontier : Fin 160 := 145
/-- Output: the list `vFilterZ U` of records. -/
abbrev res : Fin 160 := 146
/-- Output: its length. -/
abbrev nres : Fin 160 := 147

/-! ### The programs -/

/-- One comparison of the scan: count `S[j]` if `‖S[j]‖² ≤ ‖u‖²`. -/
def scanBody : Code .standard 160 := ram[
  t ← ps + sj; t ← *t; t ← t + one; t ← *t; cPa ← t; cPb ← qn;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  t ← cOrd;
  if t < two then [ cnt ← cnt + one ] else [ t ← t ];
  sj ← sj + one ]

/-- **The scan**: the number of entries of `S` of squared norm at most `‖u‖²`. -/
def scan : Code .standard 160 := ram[ cnt ← #0; sj ← #0; while sj < ns do [ ⟪scanBody⟫ ] ]

/-- **Insertion** of the record `rcd` into `S`, as a fresh array at the frontier. -/
def ins : Code .standard 160 := ram[
  ⟪scan⟫;
  cSrc ← ps; cDst ← frontier; cLen ← cnt;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  t ← frontier + cnt; *t ← rcd;
  cSrc ← ps + cnt; cDst ← t + one; cLen ← ns - cnt;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  ps ← frontier; ns ← ns + one; frontier ← frontier + ns ]

/-- One step of the sort: insert `U[i]` unless its squared norm is `0`. -/
def sortBody : Code .standard 160 := ram[
  rcd ← pu + ui; rcd ← *rcd; qn ← rcd + one; qn ← *qn; cPa ← qn; cPb ← pz;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  t ← cOrd;
  if t = one then [ t ← t ] else [ ⟪ins⟫ ];
  ui ← ui + one ]

/-- One comparison of the test: `⟨V[l], u⟩ < ‖V[l]‖²`, else clear the flag. -/
def testBody : Code .standard 160 := ram[
  t ← pv + vl; t ← *t; s ← *t; t ← t + one; t ← *t;
  dPa ← s; dPb ← pvu; dLen ← len; dAcc ← pz; dBeta ← beta; dFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier; cPa ← dRes; cPb ← t;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  s ← cOrd;
  if s < one then [ s ← s ] else [ flag ← #0 ];
  vl ← vl + one ]

/-- **The test** `VFilterF.testF V u`, into `flag`. -/
def test : Code .standard 160 := ram[ flag ← #1; vl ← #0; while vl < nv do [ ⟪testBody⟫ ] ]

/-- One step of `VFilter`: append the record of `S[k]` to `V` if it passes the test. -/
def foldBody : Code .standard 160 := ram[
  rcd ← ps + sk; rcd ← *rcd; pvu ← *rcd;
  ⟪test⟫;
  if flag = one then [
    aPl ← pv; aN ← nv; aVal ← rcd; aFrontier ← frontier;
    ⟪AppendW.program.rename (natBank (by norm_num))⟫;
    pv ← aRes; frontier ← aFrontier; nv ← nv + one ] else [ t ← t ];
  sk ← sk + one ]

/-- **`VFilter` on the word RAM**: the sort, then the filter. -/
def program : Code .standard 160 := ram[
  one ← #1; two ← #2; ps ← frontier; ns ← #0; ui ← #0;
  while ui < nu do [ ⟪sortBody⟫ ];
  pv ← frontier; nv ← #0; sk ← #0;
  while sk < ns do [ ⟪foldBody⟫ ];
  res ← pv; nres ← nv ]

/-! ### Costs -/

/-- The instruction bound of one comparison of integers below `2 ^ (b + 1)`. -/
def cmpTime (b : ℕ) : ℕ := 12 * b + 40

/-- The instruction bound of the scan of `n` entries. -/
def scanTime (n b : ℕ) : ℕ := n * (cmpTime b + 22) + 4

/-- The instruction bound of an insertion into `n` entries. -/
def insTime (n b : ℕ) : ℕ := scanTime n b + 7 * n + 20

/-- The instruction bound of one step of the sort, for `|U| = N`. -/
def sortBodyTime (N b : ℕ) : ℕ := insTime N b + cmpTime b + 10

/-- The instruction bound of one comparison of the test. -/
def testBodyTime (m b : ℕ) : ℕ := LLLVec.time m (b + 2) + cmpTime b + 20

/-- The instruction bound of the test against `n` vectors. -/
def testTime (m n b : ℕ) : ℕ := n * (testBodyTime m b + 2) + 4

/-- The instruction bound of one step of the filter, for `|U| = N`. -/
def foldBodyTime (m N b : ℕ) : ℕ := testTime m N b + 7 * N + 30

/-- **The instruction bound** of `VFilter` on `N` vectors of length `m` with squared norms below
`2 ^ b`; it also bounds the cells allocated. -/
def time (m N b : ℕ) : ℕ := N * (sortBodyTime N b + 2) + N * (foldBodyTime m N b + 2) + 20

/-- The cells allocated by one step of the filter, for `|U| = N`. -/
def foldAlloc (m N b : ℕ) : ℕ := N * LLLVec.alloc m (b + 2) + N

/-- The bound of the scan is monotone in the number of entries. -/
theorem scanTime_mono {n n' b : ℕ} (h : n ≤ n') : scanTime n b ≤ scanTime n' b := by
  unfold scanTime
  have := Nat.mul_le_mul_right (cmpTime b + 22) h
  omega

/-- The bound of an insertion is monotone in the number of entries. -/
theorem insTime_mono {n n' b : ℕ} (h : n ≤ n') : insTime n b ≤ insTime n' b := by
  unfold insTime
  have := scanTime_mono (b := b) h
  omega

/-- The bound of the test is monotone in the number of vectors. -/
theorem testTime_mono {m n n' b : ℕ} (h : n ≤ n') : testTime m n b ≤ testTime m n' b := by
  unfold testTime
  have := Nat.mul_le_mul_right (testBodyTime m b + 2) h
  omega

/-! ### Helpers -/

/-- A register at or above `c` is not a register below `c`. -/
theorem reg_ne {r q : Fin 160} {c : ℕ} (hr : c ≤ r.val) (hq : q.val < c) : r ≠ q := by
  rintro rfl
  omega

/-- A squared norm below `2 ^ b` has magnitude below `2 ^ b`. -/
theorem natAbs_dot_self_lt {m b : ℕ} {v : Fin m → ℤ} (h : v ⬝ᵥ v < 2 ^ b) :
    (v ⬝ᵥ v).natAbs < 2 ^ b := by
  have h1 : ((v ⬝ᵥ v).natAbs : ℤ) = v ⬝ᵥ v := Int.natAbs_of_nonneg (dot_self_nonneg' v)
  have h2 : (((v ⬝ᵥ v).natAbs : ℕ) : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
    rw [h1]; push_cast; exact h
  exact_mod_cast h2

/-- An inner product of vectors of squared norms below `2 ^ b` has magnitude below
`2 ^ (b + 1)` (`|⟨u, v⟩| ≤ ‖u‖² + ‖v‖²`). -/
theorem natAbs_dot_lt {m b : ℕ} {u v : Fin m → ℤ} (hu : u ⬝ᵥ u < 2 ^ b)
    (hv : v ⬝ᵥ v < 2 ^ b) : (u ⬝ᵥ v).natAbs < 2 ^ (b + 1) := by
  have h := natAbs_partial_dot_le u v m
  rw [← dot_eq_sum_ext] at h
  have h2 : (((u ⬝ᵥ v).natAbs : ℕ) : ℤ) < ((2 ^ (b + 1) : ℕ) : ℤ) := by
    have e : ((2 ^ (b + 1) : ℕ) : ℤ) = 2 ^ b * 2 := by push_cast; ring
    rw [e]
    linarith
  exact_mod_cast h2

/-! ### The scan -/

/-- The invariant of the scan after `j` comparisons. -/
def ScanInv {m : ℕ} (x₀ : Data 160) (S : List (Fin m → ℤ)) (u : Fin m → ℤ) (j : ℕ)
    (y : Data 160) : Prop :=
  (∀ r : Fin 160, 80 ≤ r.val → r ≠ cnt → r ≠ sj → r ≠ t → y.regs r = x₀.regs r) ∧
    y.mem = x₀.mem ∧ y.regs cnt = (S.take j).countP (fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u))

/-- **One comparison** of the scan keeps the invariant. -/
theorem scanBody_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 160} {m Ls n Q G b : ℕ}
    {S : List (Fin m → ℤ)} {u : Fin m → ℤ}
    (hps : x₀.regs ps = Ls) (hqn : x₀.regs qn = Q) (hone : x₀.regs one = 1)
    (htwo : x₀.regs two = 2) (hn : S.length = n)
    (hS : VNListAt w x₀.mem Ls S G) (hu : IntAt w x₀.mem Q (u ⬝ᵥ u) G)
    (hSb : ∀ v ∈ S, v ⬝ᵥ v < 2 ^ b) (hub : u ⬝ᵥ u < 2 ^ b) (hfit : Fits w G)
    (y : Data 160) (hy : ScanInv x₀ S u (y.regs sj) y) (hj : y.regs sj < n) :
    ∃ z, ExecWithin w scanBody y z (cmpTime b + 20) ∧ ScanInv x₀ S u (y.regs sj + 1) z ∧
      z.regs sj = y.regs sj + 1 := by
  obtain ⟨hfr, hmem, hcnt⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs sj = j := ⟨_, rfl⟩
  rw [hjv] at hcnt hj ⊢
  have hjS : j < S.length := hn ▸ hj
  have yps : y.regs ps = Ls := by
    rw [hfr ps (by decide) (by decide) (by decide) (by decide), hps]
  have yqn : y.regs qn = Q := by
    rw [hfr qn (by decide) (by decide) (by decide) (by decide), hqn]
  have yone : y.regs one = 1 := by
    rw [hfr one (by decide) (by decide) (by decide) (by decide), hone]
  have ytwo : y.regs two = 2 := by
    rw [hfr two (by decide) (by decide) (by decide) (by decide), htwo]
  have hR : VNAt w y.mem (y.mem (Ls + j)) S[j] G := by rw [hmem]; exact hS.get hjS
  obtain ⟨R, hRv⟩ : ∃ R, y.mem (Ls + j) = R := ⟨_, rfl⟩
  rw [hRv] at hR
  obtain ⟨P, hPv⟩ : ∃ P, y.mem (R + 1) = P := ⟨_, rfl⟩
  have hP : IntAt w y.mem P (S[j] ⬝ᵥ S[j]) G := hPv ▸ hR.2.2
  have hLsG : Ls + n ≤ G := hn ▸ hS.1
  have hRG : R + 2 ≤ G := hR.1
  have hfLs : Fits w (Ls + j) := hfit.of_le (by omega)
  have hfR : Fits w (R + 1) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hcp : (S.take j).countP (fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u)) ≤ j :=
    List.countP_le_length.trans (List.length_take_le _ _)
  have hfc : Fits w ((S.take j).countP (fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u)) + 1) :=
    hfit.of_le (by omega)
  unfold scanBody
  wram_exec [yps, hjv, hRv, yone, hPv, yqn]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = P := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Q := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ cPa := reg_ne hr (by decide)
    have n₂ : r ≠ cPb := reg_ne hr (by decide)
    subst hx₁; wram_simp
  wram_call (IntCmp.exec_rename (natBank (k := 18) (n := 160) (by norm_num))
    (natBank_injective _) hw x₁ (z₁ := S[j] ⬝ᵥ S[j]) (z₂ := u ⬝ᵥ u) (f := G)
    (by show IntAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hP)
    (by show IntAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁, hmem]; exact hu) hfit)
    with y₁ ⟨hord, hmem₁, -, -, hout₁⟩
  have hord' : y₁.regs cOrd = if S[j] ⬝ᵥ S[j] < u ⬝ᵥ u then 0
      else if S[j] ⬝ᵥ S[j] = u ⬝ᵥ u then 1 else 2 := hord
  have k₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr h₁]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), ytwo]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), yone]
  have y₁sj : y₁.regs sj = j := by rw [k₁ sj (by decide) (by decide), hjv]
  have y₁cnt : y₁.regs cnt = (S.take j).countP (fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u)) := by
    rw [k₁ cnt (by decide) (by decide), hcnt]
  have hm₁ : y₁.mem = x₀.mem := by rw [hmem₁, em₁, hmem]
  have hla : digitLen w (S[j] ⬝ᵥ S[j]).natAbs ≤ b :=
    digitLen_le_of_lt_pow hw (natAbs_dot_self_lt (hSb _ (List.getElem_mem hjS)))
  have hlb : digitLen w (u ⬝ᵥ u).natAbs ≤ b := digitLen_le_of_lt_pow hw (natAbs_dot_self_lt hub)
  have hct := countP_take_succ S (fun v => decide (v ⬝ᵥ v ≤ u ⬝ᵥ u)) hjS
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cOrd = o := ⟨_, rfl⟩
  by_cases hle : S[j] ⬝ᵥ S[j] ≤ u ⬝ᵥ u
  · have ho : o < 2 := by rw [← hov, hord']; split_ifs <;> omega
    wram_exec [hov, y₁two, y₁cnt, y₁one, y₁sj]
    refine ⟨by unfold cmpTime IntCmp.time; omega, ⟨fun r hr h₁ h₂ h₃ => ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp; rw [k₁ r hr h₃, hfr r hr h₁ h₂ h₃]
    · wram_simp; exact hm₁
    · wram_simp; rw [hct]; simp [hle]
  · have ho : ¬o < 2 := by rw [← hov, hord']; split_ifs <;> omega
    wram_exec [hov, y₁two, y₁one, y₁sj]
    refine ⟨by unfold cmpTime IntCmp.time; omega, ⟨fun r hr h₁ h₂ h₃ => ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp; rw [k₁ r hr h₃, hfr r hr h₁ h₂ h₃]
    · wram_simp; exact hm₁
    · wram_simp; rw [hct, y₁cnt]; simp [hle]

/-- **The scan on the word RAM.** For the list `S` at `ps` (`|S| = n` in `ns`) and the integer
`‖u‖²` at `qn`, below `G`, the program leaves `insPos S u` in `cnt`, within `scanTime n b`
instructions. Memory is unchanged, and so are the registers from `80` on other than `cnt`, `sj`,
`t`. -/
theorem scan_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {m Ls n Q G b : ℕ}
    {S : List (Fin m → ℤ)} {u : Fin m → ℤ}
    (hps : x.regs ps = Ls) (hns : x.regs ns = n) (hqn : x.regs qn = Q) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hn : S.length = n)
    (hS : VNListAt w x.mem Ls S G) (hu : IntAt w x.mem Q (u ⬝ᵥ u) G)
    (hSb : ∀ v ∈ S, v ⬝ᵥ v < 2 ^ b) (hub : u ⬝ᵥ u < 2 ^ b) (hfit : Fits w G) :
    ∃ y, ExecWithin w scan x y (scanTime n b) ∧ y.regs cnt = insPos S u ∧ y.mem = x.mem ∧
      ∀ r : Fin 160, 80 ≤ r.val → r ≠ cnt → r ≠ sj → r ≠ t → y.regs r = x.regs r := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold scan
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hj0 : x₁.regs sj = 0 := by subst hx₁; wram_simp
  have hI : ScanInv x S u (x₁.regs sj) x₁ := by
    rw [hj0]
    refine ⟨fun r hr h₁ h₂ h₃ => by subst hx₁; wram_simp, by subst hx₁; rfl, ?_⟩
    rw [List.take_zero, List.countP_nil]
    subst hx₁; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := sj) (limit := ns) (N := n)
    (T := cmpTime b + 20) (body := scanBody) (ScanInv x S u)
    (fun y hy => by rw [hy.1 ns (by decide) (by decide) (by decide) (by decide), hns])
    (fun y hy hj => scanBody_step hw hps hqn hone htwo hn hS hu hSb hub hfit y hy hj)
    (by omega) hI
  rw [hj0, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfr, hmem, hcnt⟩ := hyI
  have e : n * (cmpTime b + 20 + 2) = n * (cmpTime b + 22) := by ring
  refine ⟨by unfold scanTime; omega, ?_, hmem, hfr⟩
  rw [hcnt, List.take_of_length_le (by omega)]
  rfl

/-! ### Insertion -/

/-- **The cells of `insAfter S u`**: the entries of `S` before the insertion position, the record
of `u`, then the remaining entries of `S`. -/
theorem vnListAt_insAfter {w : ℕ} {mem mem' : ℕ → ℕ} {m Ls G Rc : ℕ} {S : List (Fin m → ℤ)}
    {u : Fin m → ℤ} (hS : VNListAt w mem Ls S G) (hR : VNAt w mem Rc u G)
    (hlo : ∀ i < insPos S u, mem' (G + i) = mem (Ls + i))
    (hmid : mem' (G + insPos S u) = Rc)
    (hhi : ∀ i < S.length - insPos S u,
      mem' (G + insPos S u + 1 + i) = mem (Ls + insPos S u + i))
    (hm : ∀ a < G, mem' a = mem a) :
    VNListAt w mem' G (insAfter S u) (G + S.length + 1) := by
  have hp := insPos_le S u
  refine ⟨by rw [length_insAfter]; omega, fun i hi => ?_⟩
  have hi' : i < S.length + 1 := by rwa [length_insAfter] at hi
  rcases lt_trichotomy i (insPos S u) with hlt | heq | hgt
  · rw [getElem_insAfter_lt S u hlt hi, hlo i hlt]
    exact ((hS.get (by omega)).mono_mem hm).mono (by omega)
  · subst heq
    rw [getElem_insAfter_eq S u hi, hmid]
    exact (hR.mono_mem hm).mono (by omega)
  · rw [getElem_insAfter_gt S u hgt hi]
    have e : G + i = G + insPos S u + 1 + (i - insPos S u - 1) := by omega
    rw [e, hhi _ (by omega)]
    have e' : Ls + insPos S u + (i - insPos S u - 1) = Ls + (i - 1) := by omega
    rw [e']
    exact ((hS.get (by omega)).mono_mem hm).mono (by omega)

/-- **Insertion on the word RAM.** For the list `S` at `ps` (`|S| = n` in `ns`) and the record
`Rc` of `u` in `rcd` (with `qn` the pointer to `‖u‖²`), below the frontier `G`, the program writes
a list of `insAfter S u` at `G` (`ps = G`, `ns = n + 1`) and moves the frontier to `G + n + 1`,
within `insTime n b` instructions. Memory below `G` is unchanged, and so are the registers from
`80` on other than `cnt`, `sj`, `t`, `ps`, `ns`, `frontier`. -/
theorem ins_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {m Ls n Rc G b : ℕ}
    {S : List (Fin m → ℤ)} {u : Fin m → ℤ}
    (hps : x.regs ps = Ls) (hns : x.regs ns = n) (hrcd : x.regs rcd = Rc)
    (hqn : x.regs qn = x.mem (Rc + 1)) (hfr : x.regs frontier = G) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hn : S.length = n)
    (hS : VNListAt w x.mem Ls S G) (hR : VNAt w x.mem Rc u G)
    (hSb : ∀ v ∈ S, v ⬝ᵥ v < 2 ^ b) (hub : u ⬝ᵥ u < 2 ^ b) (hfit : Fits w (G + n + 1)) :
    ∃ y, ExecWithin w ins x y (insTime n b) ∧ y.regs ps = G ∧ y.regs ns = n + 1 ∧
      y.regs frontier = G + n + 1 ∧ VNListAt w y.mem G (insAfter S u) (G + n + 1) ∧
      (∀ a < G, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, 80 ≤ r.val → r ≠ cnt → r ≠ sj → r ≠ t → r ≠ ps → r ≠ ns →
        r ≠ frontier → y.regs r = x.regs r := by
  have hfG : Fits w G := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hLsG : Ls + n ≤ G := hn ▸ hS.1
  have hp : insPos S u ≤ n := hn ▸ insPos_le S u
  unfold ins
  wram_exec
  refine WP.of_spec (scan_exec hw x hps hns hqn hone htwo hn hS hR.2.2 hSb hub hfG) ?_
  rintro y₁ ⟨hcnt₁, hmem₁, hfr₁⟩
  have y₁ps : y₁.regs ps = Ls := by
    rw [hfr₁ ps (by decide) (by decide) (by decide) (by decide), hps]
  have y₁ns : y₁.regs ns = n := by
    rw [hfr₁ ns (by decide) (by decide) (by decide) (by decide), hns]
  have y₁rcd : y₁.regs rcd = Rc := by
    rw [hfr₁ rcd (by decide) (by decide) (by decide) (by decide), hrcd]
  have y₁fr : y₁.regs frontier = G := by
    rw [hfr₁ frontier (by decide) (by decide) (by decide) (by decide), hfr]
  have y₁one : y₁.regs one = 1 := by
    rw [hfr₁ one (by decide) (by decide) (by decide) (by decide), hone]
  wram_exec [y₁ps, y₁fr, hcnt₁]
  refine WP.name fun x₂ hx₂ => ?_
  refine WP.of_spec (copy_exec (r := 160) (by norm_num) x₂ (S := Ls) (D := G) (k := insPos S u)
    (by subst hx₂; wram_simp [y₁ps]) (by subst hx₂; wram_simp [y₁fr])
    (by subst hx₂; wram_simp [hcnt₁]) h1 (hfit.of_le (by omega)) (by omega)) ?_
  rintro y₂ ⟨hc₂, ho₂, hr₂⟩
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 160, 80 ≤ r.val → y₂.regs r = y₁.regs r := by
    intro r hr
    rw [hr₂ r (by omega)]
    have n₁ : r ≠ cSrc := reg_ne hr (by decide)
    have n₂ : r ≠ cDst := reg_ne hr (by decide)
    have n₃ : r ≠ cLen := reg_ne hr (by decide)
    subst hx₂; wram_simp
  have y₂fr : y₂.regs frontier = G := by rw [g₂ frontier (by decide), y₁fr]
  have y₂cnt : y₂.regs cnt = insPos S u := by rw [g₂ cnt (by decide), hcnt₁]
  have y₂rcd : y₂.regs rcd = Rc := by rw [g₂ rcd (by decide), y₁rcd]
  have y₂ps : y₂.regs ps = Ls := by rw [g₂ ps (by decide), y₁ps]
  have y₂ns : y₂.regs ns = n := by rw [g₂ ns (by decide), y₁ns]
  have y₂one : y₂.regs one = 1 := by rw [g₂ one (by decide), y₁one]
  have hfGp : Fits w (G + insPos S u) := hfit.of_le (by omega)
  have hfLp : Fits w (Ls + insPos S u) := hfit.of_le (by omega)
  have hfGp1 : Fits w (G + insPos S u + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n - insPos S u) := hfit.of_le (by omega)
  wram_exec [y₂fr, y₂cnt, y₂rcd, y₂ps, y₂one, y₂ns]
  refine WP.name fun x₃ hx₃ => ?_
  refine WP.of_spec (copy_exec (r := 160) (by norm_num) x₃ (S := Ls + insPos S u)
    (D := G + insPos S u + 1) (k := n - insPos S u)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    h1 (hfit.of_le (by omega)) (by omega)) ?_
  rintro y₃ ⟨hc₃, ho₃, hr₃⟩
  have em₃ : ∀ a, x₃.mem a = Function.update y₂.mem (G + insPos S u) Rc a := by
    intro a; subst hx₃; rfl
  have g₃ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → y₃.regs r = y₂.regs r := by
    intro r hr h₁
    rw [hr₃ r (by omega)]
    have n₁ : r ≠ cSrc := reg_ne hr (by decide)
    have n₂ : r ≠ cDst := reg_ne hr (by decide)
    have n₃ : r ≠ cLen := reg_ne hr (by decide)
    subst hx₃; wram_simp
  have y₃fr : y₃.regs frontier = G := by rw [g₃ frontier (by decide) (by decide), y₂fr]
  have y₃ns : y₃.regs ns = n := by rw [g₃ ns (by decide) (by decide), y₂ns]
  have y₃one : y₃.regs one = 1 := by rw [g₃ one (by decide) (by decide), y₂one]
  have hfn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hm₃ : ∀ a < G, y₃.mem a = x.mem a := by
    intro a ha
    rw [ho₃ a (Or.inl (by omega)), em₃, Function.update_of_ne (by omega), ho₂ a (Or.inl ha),
      em₂, hmem₁]
  wram_exec [y₃fr, y₃ns, y₃one]
  refine ⟨by unfold insTime; omega, by wram_simp, by wram_simp, by wram_simp; omega, ?_, ?_, ?_⟩
  · wram_simp
    rw [show G + n + 1 = G + S.length + 1 by rw [hn]]
    refine vnListAt_insAfter hS hR (fun i hi => ?_) ?_ (fun i hi => ?_) hm₃
    · rw [ho₃ _ (Or.inl (by omega)), em₃, Function.update_of_ne (by omega), hc₂ i hi, em₂,
        hmem₁]
    · rw [ho₃ _ (Or.inl (by omega)), em₃, Function.update_self]
    · rw [hc₃ i (by omega), em₃, Function.update_of_ne (by omega), ho₂ _ (Or.inl (by omega)),
        em₂, hmem₁]
  · intro a ha
    wram_simp
    exact hm₃ a ha
  · intro r hr h₁ h₂ h₃ h₄ h₅ h₆
    wram_simp
    rw [g₃ r hr h₃, g₂ r hr, hfr₁ r hr h₁ h₂ h₃]

/-! ### The sort -/

/-- The invariant of the sort after `i` steps: the registers of the interface, and a list of
`sortF (U.take i)` at `ps` (length in `ns`) below the frontier, which has advanced by at most
`i |U|` cells; memory below `F` is that of `M₀`. -/
def SortInv (w : ℕ) (M₀ : ℕ → ℕ) {m : ℕ} (U : List (Fin m → ℤ)) (Pu Pz F : ℕ) (i : ℕ)
    (y : Data 160) : Prop :=
  y.regs pu = Pu ∧ y.regs nu = U.length ∧ y.regs pz = Pz ∧ y.regs len = m ∧
    y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs ns = (sortF (U.take i)).length ∧
    VNListAt w y.mem (y.regs ps) (sortF (U.take i)) (y.regs frontier) ∧
    F ≤ y.regs frontier ∧ y.regs frontier ≤ F + i * U.length ∧ ∀ a < F, y.mem a = M₀ a

/-- **One step** of the sort keeps the invariant. -/
theorem sortBody_step {w : ℕ} (hw : 2 ≤ w) {M₀ : ℕ → ℕ} {m Pu Pz F b : ℕ}
    {U : List (Fin m → ℤ)} (hU : VNListAt w M₀ Pu U F) (hz : IntAt w M₀ Pz 0 F)
    (hUb : ∀ u ∈ U, u ⬝ᵥ u < 2 ^ b) (hfit : Fits w (F + U.length * U.length))
    (y : Data 160) (hy : SortInv w M₀ U Pu Pz F (y.regs ui) y) (hi : y.regs ui < U.length) :
    ∃ z, ExecWithin w sortBody y z (sortBodyTime U.length b) ∧
      SortInv w M₀ U Pu Pz F (y.regs ui + 1) z ∧ z.regs ui = y.regs ui + 1 := by
  obtain ⟨ypu, ynu, ypz, ylen, ybeta, yone, ytwo, yns, hSl, hFG, hGF, hmem⟩ := hy
  obtain ⟨i, hiv⟩ : ∃ i, y.regs ui = i := ⟨_, rfl⟩
  rw [hiv] at yns hSl hGF hi ⊢
  obtain ⟨G, hGv⟩ : ∃ G, y.regs frontier = G := ⟨_, rfl⟩
  obtain ⟨Ls, hLsv⟩ : ∃ L, y.regs ps = L := ⟨_, rfl⟩
  rw [hGv, hLsv] at hSl
  rw [hGv] at hFG hGF
  have hiN : (i + 1) * U.length ≤ U.length * U.length := Nat.mul_le_mul_right _ hi
  have hsucc : (i + 1) * U.length = i * U.length + U.length := Nat.succ_mul _ _
  have hfG : Fits w G := hfit.of_le (by omega)
  have hlenS : (sortF (U.take i)).length ≤ i :=
    (length_sortF_le _).trans (List.length_take_le _ _)
  have hSb : ∀ v ∈ sortF (U.take i), v ⬝ᵥ v < 2 ^ b :=
    fun v hv => hUb v (List.mem_of_mem_take (mem_sortF hv))
  have hPuF : Pu + U.length ≤ F := hU.1
  have hUy : VNListAt w y.mem Pu U G := (hU.mono_mem hmem).mono hFG
  obtain ⟨Rc, hRv⟩ : ∃ R, y.mem (Pu + i) = R := ⟨_, rfl⟩
  have hR : VNAt w y.mem Rc U[i] G := hRv ▸ hUy.get hi
  obtain ⟨Q, hQv⟩ : ∃ Q, y.mem (Rc + 1) = Q := ⟨_, rfl⟩
  have hQ : IntAt w y.mem Q (U[i] ⬝ᵥ U[i]) G := hQv ▸ hR.2.2
  have hzy : IntAt w y.mem Pz 0 G := (hz.mono_mem hmem).mono hFG
  have hRG : Rc + 2 ≤ G := hR.1
  have hfPu : Fits w (Pu + i) := hfit.of_le (by omega)
  have hfR : Fits w (Rc + 1) := hfG.of_le (by omega)
  have hfi : Fits w (i + 1) := hfit.of_le (by omega)
  unfold sortBody
  wram_exec [ypu, hiv, hRv, yone, hQv, ypz]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cPa = Q := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = Pz := by subst hx₁; wram_simp
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁rcd : x₁.regs rcd = Rc := by subst hx₁; wram_simp
  have x₁qn : x₁.regs qn = Q := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ rcd → r ≠ qn → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ cPa := reg_ne hr (by decide)
    have n₂ : r ≠ cPb := reg_ne hr (by decide)
    subst hx₁; wram_simp
  wram_call (IntCmp.exec_rename (natBank (k := 18) (n := 160) (by norm_num))
    (natBank_injective _) hw x₁ (z₁ := U[i] ⬝ᵥ U[i]) (z₂ := 0) (f := G)
    (by show IntAt w x₁.mem (x₁.regs cPa) _ _; rw [e₁, em₁]; exact hQ)
    (by show IntAt w x₁.mem (x₁.regs cPb) _ _; rw [e₂, em₁]; exact hzy) hfG)
    with y₁ ⟨hord, hmem₁, -, -, hout₁⟩
  have hord' : y₁.regs cOrd = if U[i] ⬝ᵥ U[i] < 0 then 0
      else if U[i] ⬝ᵥ U[i] = 0 then 1 else 2 := hord
  have k₁' : ∀ r : Fin 160, 80 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ (by omega))
  have k₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ rcd → r ≠ qn → y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ => by rw [k₁' r hr, g₁ r hr h₁ h₂]
  have hm₁ : y₁.mem = y.mem := by rw [hmem₁, em₁]
  have hla : digitLen w (U[i] ⬝ᵥ U[i]).natAbs ≤ b :=
    digitLen_le_of_lt_pow hw (natAbs_dot_self_lt (hUb _ (List.getElem_mem hi)))
  have hl0 : digitLen w (0 : ℤ).natAbs = 0 := by simp
  have hκ0 : 0 ≤ U[i] ⬝ᵥ U[i] := dot_self_nonneg' _
  have hstep := sortF_take_succ U hi
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide) (by decide), yone]
  have y₁ui : y₁.regs ui = i := by rw [k₁ ui (by decide) (by decide) (by decide), hiv]
  obtain ⟨o, hov⟩ : ∃ o, y₁.regs cOrd = o := ⟨_, rfl⟩
  by_cases h0 : U[i] ⬝ᵥ U[i] = 0
  · -- the squared norm is `0`: skip
    have ho : o = 1 := by rw [← hov, hord', ite_eq_right (by omega), ite_eq_left h0]
    have hS' : sortF (U.take (i + 1)) = sortF (U.take i) := by
      rw [hstep, sortStep, ite_eq_left h0]
    wram_exec [hov, y₁one, ho, y₁ui]
    refine ⟨by unfold sortBodyTime cmpTime IntCmp.time; omega, ?_, by wram_simp⟩
    unfold SortInv
    rw [hS']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · wram_simp; rw [k₁ pu (by decide) (by decide) (by decide), ypu]
    · wram_simp; rw [k₁ nu (by decide) (by decide) (by decide), ynu]
    · wram_simp; rw [k₁ pz (by decide) (by decide) (by decide), ypz]
    · wram_simp; rw [k₁ len (by decide) (by decide) (by decide), ylen]
    · wram_simp; rw [k₁ beta (by decide) (by decide) (by decide), ybeta]
    · wram_simp; rw [y₁one]
    · wram_simp; rw [k₁ two (by decide) (by decide) (by decide), ytwo]
    · wram_simp; rw [k₁ ns (by decide) (by decide) (by decide), yns]
    · wram_simp
      rw [k₁ ps (by decide) (by decide) (by decide), hLsv,
        k₁ frontier (by decide) (by decide) (by decide), hGv, hm₁]
      exact hSl
    · wram_simp; rw [k₁ frontier (by decide) (by decide) (by decide), hGv]; exact hFG
    · wram_simp; rw [k₁ frontier (by decide) (by decide) (by decide), hGv]; omega
    · wram_simp; rw [hm₁]; exact hmem a ha
  · -- the squared norm is nonzero: insert
    have ho : o ≠ 1 := by
      rw [← hov, hord', ite_eq_right (by omega), ite_eq_right h0]; omega
    have hS' : sortF (U.take (i + 1)) = insAfter (sortF (U.take i)) U[i] := by
      rw [hstep, sortStep, ite_eq_right h0]
    wram_exec [hov, y₁one]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y.mem := by subst hx₂; rw [← hm₁]; rfl
    have g₂ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
      intro r hr h₁; subst hx₂; wram_simp
    have k₂ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → r ≠ rcd → r ≠ qn → x₂.regs r = y.regs r :=
      fun r hr h₁ h₂ h₃ => by rw [g₂ r hr h₁, k₁ r hr h₂ h₃]
    have hfit₂ : Fits w (G + (sortF (U.take i)).length + 1) := hfit.of_le (by omega)
    refine WP.of_spec (ins_exec hw x₂ (Ls := Ls) (n := (sortF (U.take i)).length) (Rc := Rc)
      (G := G) (b := b) (S := sortF (U.take i)) (u := U[i])
      (by rw [k₂ ps (by decide) (by decide) (by decide) (by decide), hLsv])
      (by rw [k₂ ns (by decide) (by decide) (by decide) (by decide), yns])
      (by rw [g₂ rcd (by decide) (by decide), k₁' rcd (by decide), x₁rcd])
      (by rw [g₂ qn (by decide) (by decide), k₁' qn (by decide), x₁qn, em₂, hQv])
      (by rw [k₂ frontier (by decide) (by decide) (by decide) (by decide), hGv])
      (by rw [k₂ one (by decide) (by decide) (by decide) (by decide), yone])
      (by rw [k₂ two (by decide) (by decide) (by decide) (by decide), ytwo]) rfl
      (by rw [em₂]; exact hSl) (by rw [em₂]; exact hR) hSb (hUb _ (List.getElem_mem hi))
      hfit₂) ?_
    rintro y₂ ⟨hps₂, hns₂, hfr₂, hSl₂, hmem₂, hk₂⟩
    have k₃ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → r ≠ rcd → r ≠ qn → r ≠ cnt → r ≠ sj →
        r ≠ ps → r ≠ ns → r ≠ frontier → y₂.regs r = y.regs r :=
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by rw [hk₂ r hr h₄ h₅ h₁ h₆ h₇ h₈, k₂ r hr h₁ h₂ h₃]
    have y₂ui : y₂.regs ui = i := by
      rw [k₃ ui (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hiv]
    have y₂one : y₂.regs one = 1 := by
      rw [k₃ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), yone]
    have hins := insTime_mono (b := b) (show (sortF (U.take i)).length ≤ U.length by omega)
    wram_exec [y₂ui, y₂one]
    refine ⟨by unfold sortBodyTime cmpTime IntCmp.time at *; omega, ?_, by wram_simp⟩
    unfold SortInv
    rw [hS']
    have reg : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → r ≠ rcd → r ≠ qn → r ≠ cnt → r ≠ sj →
        r ≠ ps → r ≠ ns → r ≠ frontier → r ≠ ui →
        ((y₂.set ui (i + 1)).regs r) = y.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      wram_simp
      exact k₃ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [reg pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ypu]
    · rw [reg nu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ynu]
    · rw [reg pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ypz]
    · rw [reg len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ylen]
    · rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ybeta]
    · rw [reg one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), yone]
    · rw [reg two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), ytwo]
    · wram_simp; rw [hns₂, length_insAfter]
    · wram_simp; rw [hps₂, hfr₂]; exact hSl₂
    · wram_simp; omega
    · wram_simp; rw [hfr₂]; omega
    · wram_simp; rw [hmem₂ a (by omega), em₂]; exact hmem a ha

/-! ### The test -/

/-- The invariant of the test after `l` comparisons: the flag is `1` exactly when the first `l`
comparisons hold; the frontier has advanced by at most `l A` cells; memory below `G` and the
registers from `80` on other than `flag`, `vl`, `t`, `s`, `frontier` are those of `x₀`. -/
def TestInv (x₀ : Data 160) {m : ℕ} (V : List (Fin m → ℤ)) (u : Fin m → ℤ) (G A : ℕ) (l : ℕ)
    (y : Data 160) : Prop :=
  (∀ r : Fin 160, 80 ≤ r.val → r ≠ flag → r ≠ vl → r ≠ t → r ≠ s → r ≠ frontier →
      y.regs r = x₀.regs r) ∧
    G ≤ y.regs frontier ∧ y.regs frontier ≤ G + l * A ∧ (∀ a < G, y.mem a = x₀.mem a) ∧
    y.regs flag = if (V.take l).all (fun v => decide (v ⬝ᵥ u < v ⬝ᵥ v)) then 1 else 0

/-- **One comparison** of the test keeps the invariant. -/
theorem testBody_step {w : ℕ} (hw : 2 ≤ w) {x₀ : Data 160} {m Lv n Pw Pz G b : ℕ}
    {V : List (Fin m → ℤ)} {u : Fin m → ℤ}
    (hpv : x₀.regs pv = Lv) (hpvu : x₀.regs pvu = Pw) (hpz : x₀.regs pz = Pz)
    (hlen : x₀.regs len = m) (hbeta : x₀.regs beta = radix w) (hone : x₀.regs one = 1)
    (hn : V.length = n)
    (hV : VNListAt w x₀.mem Lv V G) (hu : PVecAt w x₀.mem Pw u G) (hz : IntAt w x₀.mem Pz 0 G)
    (hVb : ∀ v ∈ V, v ⬝ᵥ v < 2 ^ b) (hub : u ⬝ᵥ u < 2 ^ b)
    (hfit : Fits w (G + n * LLLVec.alloc m (b + 2)))
    (y : Data 160) (hy : TestInv x₀ V u G (LLLVec.alloc m (b + 2)) (y.regs vl) y)
    (hl : y.regs vl < n) :
    ∃ z, ExecWithin w testBody y z (testBodyTime m b) ∧
      TestInv x₀ V u G (LLLVec.alloc m (b + 2)) (y.regs vl + 1) z ∧
      z.regs vl = y.regs vl + 1 := by
  obtain ⟨hfr, hGy, hyG, hmem, hflag⟩ := hy
  obtain ⟨l, hlv⟩ : ∃ l, y.regs vl = l := ⟨_, rfl⟩
  rw [hlv] at hyG hflag hl ⊢
  obtain ⟨Gy, hGyv⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hGyv] at hGy hyG
  have hlV : l < V.length := hn ▸ hl
  have hlA : (l + 1) * LLLVec.alloc m (b + 2) ≤ n * LLLVec.alloc m (b + 2) :=
    Nat.mul_le_mul_right _ hl
  have hsucc : (l + 1) * LLLVec.alloc m (b + 2) =
      l * LLLVec.alloc m (b + 2) + LLLVec.alloc m (b + 2) := Nat.succ_mul _ _
  have hfGy : Fits w Gy := hfit.of_le (by omega)
  have ypv : y.regs pv = Lv := by
    rw [hfr pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpv]
  have ypvu : y.regs pvu = Pw := by
    rw [hfr pvu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpvu]
  have ypz : y.regs pz = Pz := by
    rw [hfr pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpz]
  have ylen : y.regs len = m := by
    rw [hfr len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlen]
  have ybeta : y.regs beta = radix w := by
    rw [hfr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have yone : y.regs one = 1 := by
    rw [hfr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hLvG : Lv + n ≤ G := hn ▸ hV.1
  have hR : VNAt w y.mem (y.mem (Lv + l)) V[l] Gy :=
    ((hV.mono_mem hmem).get hlV).mono hGy
  obtain ⟨Rv, hRv⟩ : ∃ R, y.mem (Lv + l) = R := ⟨_, rfl⟩
  rw [hRv] at hR
  obtain ⟨Pv, hPv⟩ : ∃ P, y.mem Rv = P := ⟨_, rfl⟩
  obtain ⟨Nv, hNv⟩ : ∃ N, y.mem (Rv + 1) = N := ⟨_, rfl⟩
  have hvec : PVecAt w y.mem Pv V[l] Gy := hPv ▸ hR.2.1
  have hnorm : IntAt w y.mem Nv (V[l] ⬝ᵥ V[l]) Gy := hNv ▸ hR.2.2
  have huy : PVecAt w y.mem Pw u Gy := (hu.mono_mem hmem).mono hGy
  have hzy : IntAt w y.mem Pz 0 Gy := (hz.mono_mem hmem).mono hGy
  have hRG : Rv + 2 ≤ Gy := hR.1
  have hfLv : Fits w (Lv + l) := hfit.of_le (by omega)
  have hfR : Fits w (Rv + 1) := hfGy.of_le (by omega)
  have hfl : Fits w (l + 1) := hfit.of_le (by omega)
  have hvb : V[l] ⬝ᵥ V[l] < 2 ^ b := hVb _ (List.getElem_mem hlV)
  unfold testBody
  wram_exec [ypv, hlv, hRv, hPv, yone, hNv, ypvu, ylen, ypz, ybeta, hGyv]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁t : x₁.regs t = Nv := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → r ≠ s → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ dPa := reg_ne hr (by decide)
    have n₂ : r ≠ dPb := reg_ne hr (by decide)
    have n₃ : r ≠ dLen := reg_ne hr (by decide)
    have n₄ : r ≠ dAcc := reg_ne hr (by decide)
    have n₅ : r ≠ dBeta := reg_ne hr (by decide)
    have n₆ : r ≠ dFrontier := reg_ne hr (by decide)
    subst hx₁; wram_simp
  have hX : V[l] ⬝ᵥ V[l] ≤ ((2 ^ b : ℕ) : ℤ) := by push_cast; exact hvb.le
  have hXu : u ⬝ᵥ u ≤ ((2 ^ b : ℕ) : ℤ) := by push_cast; exact hub.le
  have hK : 2 * 2 ^ b < 2 ^ (b + 2) := by
    have h2 : 0 < 2 ^ b := by positivity
    calc 2 * 2 ^ b < 4 * 2 ^ b := by omega
      _ = 2 ^ (b + 2) := by ring
  wram_call (dot_exec (natBank (k := 80) (n := 160) (by norm_num)) (natBank_injective _) hw x₁
    (P1 := Pv) (P2 := Pw) (Pz := Pz) (F := Gy) (X := 2 ^ b) (K := b + 2) (u := V[l]) (v := u)
    (by subst hx₁; wram_simp [ybeta]) (by subst hx₁; wram_simp [hGyv])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [ypvu])
    (by subst hx₁; wram_simp [ylen]) (by subst hx₁; wram_simp [ypz])
    (by rw [em₁]; exact hvec) (by rw [em₁]; exact huy) (by rw [em₁]; exact hzy) hX hXu hK
    (hfit.of_le (by omega)))
    with y₁ ⟨hint₁, hm₁, hF₁, hF₁', hr₁⟩
  obtain ⟨G₁, hG₁⟩ : ∃ g, y₁.regs dFrontier = g := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ d, y₁.regs dRes = d := ⟨_, rfl⟩
  replace hint₁ : IntAt w y₁.mem D (V[l] ⬝ᵥ u) G₁ := hG₁ ▸ hD ▸ hint₁
  replace hF₁ : Gy ≤ G₁ := hG₁ ▸ hF₁
  replace hF₁' : G₁ ≤ Gy + LLLVec.alloc m (b + 2) := hG₁ ▸ hF₁'
  have k₁ : ∀ r : Fin 160, 80 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hr₁ r (natBank_ne _ hr)
  have y₁t : y₁.regs t = Nv := by rw [k₁ t (by decide), x₁t]
  have hfG₁ : Fits w G₁ := hfit.of_le (by omega)
  wram_exec [hG₁, hD, y₁t]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂cPa : x₂.regs cPa = D := by subst hx₂; wram_simp
  have x₂cPb : x₂.regs cPb = Nv := by subst hx₂; wram_simp
  have x₂fr : x₂.regs frontier = G₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ frontier → x₂.regs r = y₁.regs r := by
    intro r hr h₁
    have n₁ : r ≠ cPa := reg_ne hr (by decide)
    have n₂ : r ≠ cPb := reg_ne hr (by decide)
    subst hx₂; wram_simp
  have hmy₁ : ∀ a < Gy, y₁.mem a = y.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have hnorm₂ : IntAt w x₂.mem Nv (V[l] ⬝ᵥ V[l]) G₁ := by
    rw [em₂]; exact (hnorm.mono_mem hmy₁).mono hF₁
  wram_call (IntCmp.exec_rename (natBank (k := 18) (n := 160) (by norm_num))
    (natBank_injective _) hw x₂ (z₁ := V[l] ⬝ᵥ u) (z₂ := V[l] ⬝ᵥ V[l]) (f := G₁)
    (by show IntAt w x₂.mem (x₂.regs cPa) _ _; rw [x₂cPa, em₂]; exact hint₁)
    (by show IntAt w x₂.mem (x₂.regs cPb) _ _; rw [x₂cPb]; exact hnorm₂) hfG₁)
    with y₂ ⟨hord, hmem₂, -, -, hout₂⟩
  have hord' : y₂.regs cOrd = if V[l] ⬝ᵥ u < V[l] ⬝ᵥ V[l] then 0
      else if V[l] ⬝ᵥ u = V[l] ⬝ᵥ V[l] then 1 else 2 := hord
  have k₂ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ t → r ≠ s → r ≠ frontier → y₂.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => by
      rw [hout₂ r (natBank_ne _ (by omega)), g₂ r hr h₃, k₁ r hr, g₁ r hr h₁ h₂]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide), yone]
  have y₂vl : y₂.regs vl = l := by rw [k₂ vl (by decide) (by decide) (by decide) (by decide), hlv]
  have y₂fr : y₂.regs frontier = G₁ := by
    rw [hout₂ frontier (natBank_ne _ (by decide)), x₂fr]
  have hm₂ : ∀ a < G, y₂.mem a = x₀.mem a := fun a ha => by
    rw [hmem₂, em₂, hmy₁ a (by omega), hmem a ha]
  have hla : digitLen w (V[l] ⬝ᵥ u).natAbs ≤ b + 1 :=
    digitLen_le_of_lt_pow hw (natAbs_dot_lt hvb hub)
  have hlb : digitLen w (V[l] ⬝ᵥ V[l]).natAbs ≤ b :=
    digitLen_le_of_lt_pow hw (natAbs_dot_self_lt hvb)
  have hall := all_take_succ V (fun v => decide (v ⬝ᵥ u < v ⬝ᵥ v)) hlV
  obtain ⟨o, hov⟩ : ∃ o, y₂.regs cOrd = o := ⟨_, rfl⟩
  by_cases hlt : V[l] ⬝ᵥ u < V[l] ⬝ᵥ V[l]
  · -- the comparison holds: the flag is kept
    have ho : o < 1 := by rw [← hov, hord', ite_eq_left hlt]; omega
    have y₂flag : y₂.regs flag = y.regs flag :=
      k₂ flag (by decide) (by decide) (by decide) (by decide)
    wram_exec [hov, y₂one, y₂vl]
    refine ⟨by unfold testBodyTime cmpTime IntCmp.time; omega,
      ⟨fun r hr h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_, fun a ha => ?_, ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₂ r hr h₃ h₄ h₅, hfr r hr h₁ h₂ h₃ h₄ h₅]
    · wram_simp; rw [y₂fr]; omega
    · wram_simp; rw [y₂fr]; omega
    · wram_simp; exact hm₂ a ha
    · wram_simp; rw [y₂flag, hflag, hall]; simp [hlt]
  · -- the comparison fails: the flag is cleared
    have ho : ¬o < 1 := by
      rw [← hov, hord', ite_eq_right hlt]; split_ifs <;> omega
    wram_exec [hov, y₂one, y₂vl]
    refine ⟨by unfold testBodyTime cmpTime IntCmp.time; omega,
      ⟨fun r hr h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_, fun a ha => ?_, ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₂ r hr h₃ h₄ h₅, hfr r hr h₁ h₂ h₃ h₄ h₅]
    · wram_simp; rw [y₂fr]; omega
    · wram_simp; rw [y₂fr]; omega
    · wram_simp; exact hm₂ a ha
    · wram_simp; rw [hall]; simp [hlt]

/-- **The test on the word RAM.** For the list `V` at `pv` (`|V| = n` in `nv`), the vector `u`
at `pvu` and the integer `0` at `pz`, below the frontier `G`, the program leaves
`if testF V u then 1 else 0` in `flag`, within `testTime m n b` instructions and
`n LLLVec.alloc m (b + 2)` cells. Memory below `G` is unchanged, and so are the registers from
`80` on other than `flag`, `vl`, `t`, `s`, `frontier`. -/
theorem test_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {m Lv n Pw Pz G b : ℕ}
    {V : List (Fin m → ℤ)} {u : Fin m → ℤ}
    (hpv : x.regs pv = Lv) (hnv : x.regs nv = n) (hpvu : x.regs pvu = Pw)
    (hpz : x.regs pz = Pz) (hlen : x.regs len = m) (hbeta : x.regs beta = radix w)
    (hone : x.regs one = 1) (hfr : x.regs frontier = G) (hn : V.length = n)
    (hV : VNListAt w x.mem Lv V G) (hu : PVecAt w x.mem Pw u G) (hz : IntAt w x.mem Pz 0 G)
    (hVb : ∀ v ∈ V, v ⬝ᵥ v < 2 ^ b) (hub : u ⬝ᵥ u < 2 ^ b)
    (hfit : Fits w (G + n * LLLVec.alloc m (b + 2))) :
    ∃ y, ExecWithin w test x y (testTime m n b) ∧ y.regs flag = (if testF V u then 1 else 0) ∧
      G ≤ y.regs frontier ∧ y.regs frontier ≤ G + n * LLLVec.alloc m (b + 2) ∧
      (∀ a < G, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, 80 ≤ r.val → r ≠ flag → r ≠ vl → r ≠ t → r ≠ s → r ≠ frontier →
        y.regs r = x.regs r := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold test
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hl0 : x₁.regs vl = 0 := by subst hx₁; wram_simp
  have hI : TestInv x V u G (LLLVec.alloc m (b + 2)) (x₁.regs vl) x₁ := by
    rw [hl0]
    refine ⟨fun r hr h₁ h₂ h₃ h₄ h₅ => by subst hx₁; wram_simp,
      by subst hx₁; wram_simp [hfr]; omega, by subst hx₁; wram_simp [hfr]; omega,
      fun a _ => by subst hx₁; rfl, ?_⟩
    rw [List.take_zero, List.all_nil]
    subst hx₁; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := vl) (limit := nv) (N := n)
    (T := testBodyTime m b) (body := testBody) (TestInv x V u G (LLLVec.alloc m (b + 2)))
    (fun y hy => by
      rw [hy.1 nv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hnv])
    (fun y hy hl => testBody_step hw hpv hpvu hpz hlen hbeta hone hn hV hu hz hVb hub hfit y hy hl)
    (by omega) hI
  rw [hl0, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfr', hGy, hyG, hmem, hflag⟩ := hyI
  refine ⟨by unfold testTime; omega, ?_, hGy, hyG, hmem, hfr'⟩
  rw [hflag, List.take_of_length_le (by omega)]
  rfl

/-! ### The filter -/

/-- The invariant of the filter after `k` steps: the registers of the interface, the sorted list
`S` at `ps` (length in `ns`), and a list of `(S.take k).foldl foldStep []` at `pv` (length in `nv`)
below the frontier, which has advanced by at most `k A` cells beyond `G₀`; memory below `G₀` is
that of `M₀`. -/
def FoldInv (w : ℕ) (M₀ : ℕ → ℕ) {m : ℕ} (S : List (Fin m → ℤ)) (Pu N Pz Ls G₀ A : ℕ) (k : ℕ)
    (y : Data 160) : Prop :=
  y.regs pu = Pu ∧ y.regs nu = N ∧ y.regs pz = Pz ∧ y.regs len = m ∧
    y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs ps = Ls ∧ y.regs ns = S.length ∧
    y.regs nv = ((S.take k).foldl foldStep []).length ∧
    VNListAt w y.mem (y.regs pv) ((S.take k).foldl foldStep []) (y.regs frontier) ∧
    G₀ ≤ y.regs frontier ∧ y.regs frontier ≤ G₀ + k * A ∧ ∀ a < G₀, y.mem a = M₀ a

/-- **One step** of the filter keeps the invariant. -/
theorem foldBody_step {w : ℕ} (hw : 2 ≤ w) {M₀ : ℕ → ℕ} {m Pu N Pz Ls G₀ b : ℕ}
    {S : List (Fin m → ℤ)} (hS : VNListAt w M₀ Ls S G₀) (hz : IntAt w M₀ Pz 0 G₀)
    (hSb : ∀ v ∈ S, v ⬝ᵥ v < 2 ^ b) (hSN : S.length ≤ N)
    (hfit : Fits w (G₀ + S.length * foldAlloc m N b))
    (y : Data 160) (hy : FoldInv w M₀ S Pu N Pz Ls G₀ (foldAlloc m N b) (y.regs sk) y)
    (hk : y.regs sk < S.length) :
    ∃ z, ExecWithin w foldBody y z (foldBodyTime m N b) ∧
      FoldInv w M₀ S Pu N Pz Ls G₀ (foldAlloc m N b) (y.regs sk + 1) z ∧
      z.regs sk = y.regs sk + 1 := by
  obtain ⟨ypu, ynu, ypz, ylen, ybeta, yone, yps, yns, ynv, hVl, hGy, hyG, hmem⟩ := hy
  obtain ⟨k, hkv⟩ : ∃ k, y.regs sk = k := ⟨_, rfl⟩
  rw [hkv] at ynv hVl hyG hk ⊢
  obtain ⟨Gy, hGyv⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Lv, hLvv⟩ : ∃ L, y.regs pv = L := ⟨_, rfl⟩
  rw [hGyv, hLvv] at hVl
  rw [hGyv] at hGy hyG
  obtain ⟨V, hVdef⟩ : ∃ V, (S.take k).foldl foldStep [] = V := ⟨_, rfl⟩
  rw [hVdef] at ynv hVl
  have hstep : (S.take (k + 1)).foldl foldStep [] = foldStep V S[k] := by
    rw [foldl_foldStep_take_succ S hk, hVdef]
  have hVk : V.length ≤ k := by
    have h := length_foldl_foldStep_le (S.take k) []
    rw [hVdef] at h
    have := List.length_take_le k S
    simp only [List.length_nil, zero_add] at h
    omega
  have hVb : ∀ v ∈ V, v ⬝ᵥ v < 2 ^ b := by
    intro v hv
    rw [← hVdef] at hv
    rcases mem_foldl_foldStep (S.take k) [] v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact hSb v (List.mem_of_mem_take h)
  have hkFA : (k + 1) * foldAlloc m N b ≤ S.length * foldAlloc m N b :=
    Nat.mul_le_mul_right _ hk
  have hsucc : (k + 1) * foldAlloc m N b = k * foldAlloc m N b + foldAlloc m N b :=
    Nat.succ_mul _ _
  have hVA : V.length * LLLVec.alloc m (b + 2) ≤ N * LLLVec.alloc m (b + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hFAe : foldAlloc m N b = N * LLLVec.alloc m (b + 2) + N := rfl
  have hfGy : Fits w Gy := hfit.of_le (by omega)
  have hLsG : Ls + S.length ≤ G₀ := hS.1
  have hSy : VNListAt w y.mem Ls S Gy := (hS.mono_mem hmem).mono hGy
  obtain ⟨Rc, hRv⟩ : ∃ R, y.mem (Ls + k) = R := ⟨_, rfl⟩
  have hR : VNAt w y.mem Rc S[k] Gy := hRv ▸ hSy.get hk
  obtain ⟨Pw, hPwv⟩ : ∃ P, y.mem Rc = P := ⟨_, rfl⟩
  have hPw : PVecAt w y.mem Pw S[k] Gy := hPwv ▸ hR.2.1
  have hzy : IntAt w y.mem Pz 0 Gy := (hz.mono_mem hmem).mono hGy
  have hub : S[k] ⬝ᵥ S[k] < 2 ^ b := hSb _ (List.getElem_mem hk)
  have hfLs : Fits w (Ls + k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold foldBody
  wram_exec [yps, hkv, hRv, hPwv]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁rcd : x₁.regs rcd = Rc := by subst hx₁; wram_simp
  have x₁pvu : x₁.regs pvu = Pw := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ rcd → r ≠ pvu → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂; subst hx₁; wram_simp
  refine WP.of_spec (test_exec hw x₁ (Lv := Lv) (n := V.length) (Pw := Pw) (Pz := Pz) (G := Gy)
    (b := b) (V := V) (u := S[k])
    (by rw [g₁ pv (by decide) (by decide) (by decide), hLvv])
    (by rw [g₁ nv (by decide) (by decide) (by decide), ynv]) x₁pvu
    (by rw [g₁ pz (by decide) (by decide) (by decide), ypz])
    (by rw [g₁ len (by decide) (by decide) (by decide), ylen])
    (by rw [g₁ beta (by decide) (by decide) (by decide), ybeta])
    (by rw [g₁ one (by decide) (by decide) (by decide), yone])
    (by rw [g₁ frontier (by decide) (by decide) (by decide), hGyv]) rfl
    (by rw [em₁]; exact hVl) (by rw [em₁]; exact hPw) (by rw [em₁]; exact hzy) hVb hub
    (hfit.of_le (by omega))) ?_
  rintro y₂ ⟨hflag₂, hG₂, hG₂', hmem₂, hfr₂⟩
  obtain ⟨G₂, hG₂v⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
  rw [hG₂v] at hG₂ hG₂'
  have k₂ : ∀ r : Fin 160, 80 ≤ r.val → r ≠ flag → r ≠ vl → r ≠ t → r ≠ s → r ≠ frontier →
      r ≠ rcd → r ≠ pvu → y₂.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by rw [hfr₂ r hr h₁ h₂ h₃ h₄ h₅, g₁ r hr h₆ h₇]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), yone]
  have y₂sk : y₂.regs sk = k := by
    rw [k₂ sk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hkv]
  have hm₂ : ∀ a < Gy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have htt := testTime_mono (m := m) (b := b) (show V.length ≤ N by omega)
  by_cases htest : testF V S[k] = true
  · -- the test holds: append the record of `S[k]`
    have hfl : y₂.regs flag = 1 := by rw [hflag₂, ite_eq_left htest]
    have hV' : foldStep V S[k] = V ++ [S[k]] := by rw [foldStep, ite_eq_left htest]
    have y₂pv : y₂.regs pv = Lv := by
      rw [k₂ pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hLvv]
    have y₂nv : y₂.regs nv = V.length := by
      rw [k₂ nv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), ynv]
    have y₂rcd : y₂.regs rcd = Rc := by
      rw [hfr₂ rcd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        x₁rcd]
    have hLvGy : Lv + V.length ≤ Gy := hVl.1
    have hfG₂ : Fits w (G₂ + V.length + 1) := hfit.of_le (by omega)
    wram_exec [hfl, y₂one, y₂pv, y₂nv, y₂rcd, hG₂v]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin 160, 80 ≤ r.val → x₃.regs r = y₂.regs r := by
      intro r hr
      have n₁ : r ≠ aPl := reg_ne hr (by decide)
      have n₂ : r ≠ aN := reg_ne hr (by decide)
      have n₃ : r ≠ aVal := reg_ne hr (by decide)
      have n₄ : r ≠ aFrontier := reg_ne hr (by decide)
      subst hx₃; wram_simp
    wram_call (AppendW.exec_rename (natBank (k := 16) (n := 160) (by norm_num))
      (natBank_injective _) x₃ (L := Lv) (N := V.length) (V := Rc) (F := G₂)
      (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
      (by subst hx₃; wram_simp) (by omega) hfG₂)
      with y₃ ⟨hres₃, hc₃, hlast₃, hfr₃, hm₃, -, -, -, hout₃⟩
    have hres₃' : y₃.regs aRes = G₂ := hres₃
    have hfr₃' : y₃.regs aFrontier = G₂ + V.length + 1 := hfr₃
    have k₃ : ∀ r : Fin 160, 80 ≤ r.val → y₃.regs r = y₂.regs r :=
      fun r hr => by rw [hout₃ r (natBank_ne _ (by omega)), g₃ r hr]
    have y₃nv : y₃.regs nv = V.length := by rw [k₃ nv (by decide), y₂nv]
    have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide), y₂one]
    have y₃sk : y₃.regs sk = k := by rw [k₃ sk (by decide), y₂sk]
    have hfV1 : Fits w (V.length + 1) := hfit.of_le (by omega)
    wram_exec [hres₃', hfr₃', y₃nv, y₃one, y₃sk]
    refine ⟨by unfold foldBodyTime AppendW.time at *; omega, ?_, by wram_simp⟩
    unfold FoldInv
    rw [hstep, hV']
    have reg : ∀ r : Fin 160, 80 ≤ r.val → r ≠ flag → r ≠ vl → r ≠ t → r ≠ s →
        r ≠ frontier → r ≠ rcd → r ≠ pvu → r ≠ pv → r ≠ nv → r ≠ sk →
        ((((y₃.set pv G₂).set frontier (G₂ + V.length + 1)).set nv (V.length + 1)).set sk
          (k + 1)).regs r = y.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      wram_simp
      rw [k₃ r hr, k₂ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [reg pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ypu]
    · rw [reg nu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ynu]
    · rw [reg pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ypz]
    · rw [reg len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ylen]
    · rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ybeta]
    · rw [reg one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), yone]
    · rw [reg ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), yps]
    · rw [reg ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), yns]
    · wram_simp; rw [List.length_append, List.length_singleton]
    · wram_simp
      refine VNListAt.append (mem := y₂.mem) (L := Lv) (R := Rc) ?_ ?_ (fun i hi => ?_) ?_ ?_
      · exact (hVl.mono_mem hm₂).mono hG₂
      · exact (hR.mono_mem hm₂).mono hG₂
      · rw [hc₃ i hi, em₃]
      · rw [hlast₃]
      · intro a ha; rw [hm₃ a ha, em₃]
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; rw [hm₃ a (by omega), em₃, hm₂ a (by omega)]; exact hmem a ha
  · -- the test fails: `V` is kept
    have hfl : y₂.regs flag ≠ 1 := by
      rw [hflag₂, ite_eq_right htest]; omega
    have hV' : foldStep V S[k] = V := by rw [foldStep, ite_eq_right htest]
    wram_exec [y₂one, y₂sk]
    refine ⟨by unfold foldBodyTime at *; omega, ?_, by wram_simp⟩
    unfold FoldInv
    rw [hstep, hV']
    have reg : ∀ r : Fin 160, 80 ≤ r.val → r ≠ flag → r ≠ vl → r ≠ t → r ≠ s →
        r ≠ frontier → r ≠ rcd → r ≠ pvu → r ≠ sk →
        (((y₂.set t (y₂.regs t)).set sk (k + 1)).regs r) = y.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      wram_simp
      exact k₂ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    · rw [reg pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ypu]
    · rw [reg nu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ynu]
    · rw [reg pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ypz]
    · rw [reg len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ylen]
    · rw [reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ybeta]
    · rw [reg one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), yone]
    · rw [reg ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), yps]
    · rw [reg ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), yns]
    · rw [reg nv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), ynv]
    · rw [reg pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hLvv]
      wram_simp
      rw [hG₂v]
      exact (hVl.mono_mem hm₂).mono hG₂
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; rw [hm₂ a (by omega)]; exact hmem a ha

/-! ### The program -/

/-- An inner product allocates at most its instruction bound. -/
theorem lllAlloc_le_time (m K : ℕ) : LLLVec.alloc m K ≤ LLLVec.time m K := by
  unfold LLLVec.alloc LLLVec.time LLLVec.cellAlloc LLLVec.cellTime
  have h : 5 * (K + 1) ≤ 150 * (K + 1) ^ 2 + 5 := by nlinarith
  have := Nat.mul_le_mul_left m h
  omega

/-- The cells of one step of the filter are within its instruction bound. -/
theorem foldAlloc_le (m N b : ℕ) : foldAlloc m N b ≤ foldBodyTime m N b + 2 := by
  unfold foldAlloc foldBodyTime testTime testBodyTime
  have h1 := lllAlloc_le_time m (b + 2)
  have h2 : N * LLLVec.alloc m (b + 2) ≤ N * (LLLVec.time m (b + 2) + cmpTime b + 20 + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The cells of one step of the sort (at most `|U|`) are within its instruction bound. -/
theorem le_sortBodyTime (N b : ℕ) : N ≤ sortBodyTime N b + 2 := by
  unfold sortBodyTime insTime
  omega

/-- **`VFilter` on the word RAM** ([MV13, Algorithm 3]). For the list `U` of records at `pu`
(`VNListAt`, `|U|` in `nu`), the integer `0` at `pz` and the length `m` in `len`, below the
frontier `F`, with squared norms below `2 ^ b`, the program leaves in `res` a list of records of
`MV13.vFilterZ U` (the records of `U`, shared) and its length in `nres`, within
`time m |U| b` instructions and cells. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {m F b Pu Pz : ℕ} {U : List (Fin m → ℤ)}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpu : x.regs pu = Pu)
    (hnu : x.regs nu = U.length) (hpz : x.regs pz = Pz) (hlen : x.regs len = m)
    (hU : VNListAt w x.mem Pu U F) (hz : IntAt w x.mem Pz 0 F)
    (hUb : ∀ u ∈ U, u ⬝ᵥ u < 2 ^ b)
    (hfit : Fits w (F + time m U.length b)) :
    ∃ y, ExecWithin w program x y (time m U.length b) ∧
      VNListAt w y.mem (y.regs res) (MV13.vFilterZ U) (y.regs frontier) ∧
      y.regs nres = (MV13.vFilterZ U).length ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time m U.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pu = Pu ∧
      y.regs nu = U.length ∧ y.regs pz = Pz ∧ y.regs len = m := by
  have hNN : U.length * U.length ≤ U.length * (sortBodyTime U.length b + 2) :=
    Nat.mul_le_mul_left _ (le_sortBodyTime _ _)
  have hNF : U.length * foldAlloc m U.length b ≤
      U.length * (foldBodyTime m U.length b + 2) :=
    Nat.mul_le_mul_left _ (foldAlloc_le _ _ _)
  have ht : time m U.length b = U.length * (sortBodyTime U.length b + 2) +
      U.length * (foldBodyTime m U.length b + 2) + 20 := rfl
  have hfitA : Fits w (F + U.length * U.length) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- the sort
  have hui0 : x₁.regs ui = 0 := by subst hx₁; wram_simp
  have hI : SortInv w x.mem U Pu Pz F (x₁.regs ui) x₁ := by
    rw [hui0]
    unfold SortInv
    rw [List.take_zero, show sortF ([] : List (Fin m → ℤ)) = [] from rfl]
    subst hx₁
    refine ⟨by wram_simp [hpu], by wram_simp [hnu], by wram_simp [hpz], by wram_simp [hlen],
      by wram_simp [hbeta], by wram_simp, by wram_simp, by wram_simp; rfl, ?_,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a _ => rfl⟩
    wram_simp [hf]
    exact VNListAt.nil le_rfl
  obtain ⟨y₁, hy₁, hyI₁, -⟩ := ExecWithin.loop_count (index := ui) (limit := nu)
    (N := U.length) (T := sortBodyTime U.length b) (body := sortBody)
    (SortInv w x.mem U Pu Pz F) (fun y hy => hy.2.1)
    (fun y hy hi => sortBody_step hw hU hz hUb hfitA y hy hi) (by omega) hI
  rw [hui0, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨ypu, ynu, ypz, ylen, ybeta, yone, -, yns, hSl, hFG, hGF, hmem⟩ := hyI₁
  rw [List.take_of_length_le (le_refl _)] at yns hSl
  obtain ⟨G₀, hG₀⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Ls, hLs⟩ : ∃ L, y₁.regs ps = L := ⟨_, rfl⟩
  rw [hG₀, hLs] at hSl
  rw [hG₀] at hFG hGF
  -- the filter
  wram_exec [hG₀]
  refine WP.name fun x₂ hx₂ => ?_
  have hsk0 : x₂.regs sk = 0 := by subst hx₂; wram_simp
  have hz₁ : IntAt w y₁.mem Pz 0 G₀ := (hz.mono_mem hmem).mono hFG
  have hSb : ∀ v ∈ sortF U, v ⬝ᵥ v < 2 ^ b := fun v hv => hUb v (mem_sortF hv)
  have hSN : (sortF U).length ≤ U.length := length_sortF_le U
  have hSF : (sortF U).length * foldAlloc m U.length b ≤ U.length * foldAlloc m U.length b :=
    Nat.mul_le_mul_right _ hSN
  have hSF' : (sortF U).length * (foldBodyTime m U.length b + 2) ≤
      U.length * (foldBodyTime m U.length b + 2) := Nat.mul_le_mul_right _ hSN
  have hfitB : Fits w (G₀ + (sortF U).length * foldAlloc m U.length b) :=
    hfit.of_le (by omega)
  have hJ : FoldInv w y₁.mem (sortF U) Pu U.length Pz Ls G₀ (foldAlloc m U.length b)
      (x₂.regs sk) x₂ := by
    rw [hsk0]
    unfold FoldInv
    rw [List.take_zero, List.foldl_nil]
    subst hx₂
    refine ⟨by wram_simp [ypu], by wram_simp [ynu], by wram_simp [ypz], by wram_simp [ylen],
      by wram_simp [ybeta], by wram_simp [yone], by wram_simp [hLs], by wram_simp [yns],
      by wram_simp; rfl, ?_, by wram_simp [hG₀]; omega, by wram_simp [hG₀]; omega,
      fun a _ => rfl⟩
    wram_simp [hG₀]
    exact VNListAt.nil le_rfl
  obtain ⟨y₂, hy₂, hyI₂, -⟩ := ExecWithin.loop_count (index := sk) (limit := ns)
    (N := (sortF U).length) (T := foldBodyTime m U.length b) (body := foldBody)
    (FoldInv w y₁.mem (sortF U) Pu U.length Pz Ls G₀ (foldAlloc m U.length b))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (fun y hy hk => foldBody_step hw hSl hz₁ hSb hSN hfitB y hy hk) (by omega) hJ
  rw [hsk0, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨zpu, znu, zpz, zlen, zbeta, -, -, -, znv, hVl, hGz, hzG, hmemz⟩ := hyI₂
  rw [List.take_of_length_le (le_refl _), ← vFilterZ_eq] at znv hVl
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hVl
  · wram_simp; exact znv
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hmemz a (by omega)]; exact hmem a ha
  · wram_simp; exact zbeta
  · wram_simp; exact zpu
  · wram_simp; exact znu
  · wram_simp; exact zpz
  · wram_simp; exact zlen

/-- `VFilterW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 160 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {m F b Pu Pz : ℕ} {U : List (Fin m → ℤ)}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpu : x.regs (g pu) = Pu) (hnu : x.regs (g nu) = U.length)
    (hpz : x.regs (g pz) = Pz) (hlen : x.regs (g len) = m)
    (hU : VNListAt w x.mem Pu U F) (hz : IntAt w x.mem Pz 0 F)
    (hUb : ∀ u ∈ U, u ⬝ᵥ u < 2 ^ b) (hfit : Fits w (F + time m U.length b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m U.length b) ∧
      VNListAt w y.mem (y.regs (g res)) (MV13.vFilterZ U) (y.regs (g frontier)) ∧
      y.regs (g nres) = (MV13.vFilterZ U).length ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time m U.length b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pu) = Pu ∧
      y.regs (g nu) = U.length ∧ y.regs (g pz) = Pz ∧ y.regs (g len) = m ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpu hnu hpz hlen hU hz hUb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! ### The cost bound -/

/-- The instruction bound is monotone in each argument. -/
theorem time_mono {m N b m' N' b' : ℕ} (hm : m ≤ m') (hN : N ≤ N') (hb : b ≤ b') :
    time m N b ≤ time m' N' b' := by
  unfold time sortBodyTime insTime scanTime foldBodyTime testTime testBodyTime cmpTime
    LLLVec.time LLLVec.cellTime
  gcongr

/-- **The closed form** of the instruction bound: `O(|U|² m b²)`. -/
theorem time_le (m N b : ℕ) : time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4 := by
  obtain ⟨n, hn⟩ : ∃ n, n = N + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = m + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b + 1 := ⟨_, rfl⟩
  rw [← hn, ← hM, ← hB]
  have hB1 : 1 ≤ B := by omega
  have hM1 : 1 ≤ M := by omega
  have hNn : N ≤ n := by omega
  have hs : sortBodyTime N b + 2 ≤ 200 * (n * B) := by
    unfold sortBodyTime insTime scanTime cmpTime
    subst hn hB
    nlinarith [Nat.zero_le (N * b)]
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hX : B ^ 2 ≤ M * B ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hl : LLLVec.time m (b + 2) ≤ 1400 * (M * B ^ 2) := by
    unfold LLLVec.time LLLVec.cellTime
    subst hM hB
    nlinarith [Nat.zero_le (m * b ^ 2), Nat.zero_le (m * b), Nat.zero_le (b ^ 2)]
  have htb : testBodyTime m b + 2 ≤ 1500 * (M * B ^ 2) := by
    unfold testBodyTime cmpTime
    omega
  have hfb : foldBodyTime m N b + 2 ≤ 1600 * (n * (M * B ^ 2)) := by
    unfold foldBodyTime testTime
    have h1 : N * (testBodyTime m b + 2) ≤ n * (1500 * (M * B ^ 2)) := Nat.mul_le_mul hNn htb
    have h2 : n ≤ n * (M * B ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : M * B ^ 2 ≤ n * (M * B ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
    have e2 : n * (1500 * (M * B ^ 2)) = 1500 * (n * (M * B ^ 2)) := by ring
    omega
  have hY1 : n ^ 2 * B ≤ n ^ 2 * M * B ^ 4 := by
    have e : n ^ 2 * M * B ^ 4 = n ^ 2 * B * (M * B ^ 3) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by subst hM hB; positivity)
  have hY2 : n ^ 2 * (M * B ^ 2) ≤ n ^ 2 * M * B ^ 4 := by
    have e : n ^ 2 * M * B ^ 4 = n ^ 2 * (M * B ^ 2) * B ^ 2 := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by subst hB; positivity)
  have hY3 : 1 ≤ n ^ 2 * M * B ^ 4 :=
    Nat.one_le_iff_ne_zero.mpr (by subst hn hM hB; positivity)
  calc time m N b = N * (sortBodyTime N b + 2) + N * (foldBodyTime m N b + 2) + 20 := rfl
    _ ≤ n * (200 * (n * B)) + n * (1600 * (n * (M * B ^ 2))) + 20 := by
        have := Nat.mul_le_mul hNn hs
        have := Nat.mul_le_mul hNn hfb
        omega
    _ ≤ 2 ^ 40 * n ^ 2 * M * B ^ 4 := by
        have e1 : n * (200 * (n * B)) = 200 * (n ^ 2 * B) := by ring
        have e2 : n * (1600 * (n * (M * B ^ 2))) = 1600 * (n ^ 2 * (M * B ^ 2)) := by ring
        have e3 : 2 ^ 40 * n ^ 2 * M * B ^ 4 = 1099511627776 * (n ^ 2 * M * B ^ 4) := by
          norm_num [mul_assoc]
        rw [e1, e2, e3]
        omega

end VFilterW

end ShortestVectorLIP.WordRAM.MV13W
