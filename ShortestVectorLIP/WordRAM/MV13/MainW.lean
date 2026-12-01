import ShortestVectorLIP.WordRAM.MV13.LevelsW
import ShortestVectorLIP.WordRAM.MV13.V1W
import ShortestVectorLIP.WordRAM.MV13.OutW
import ShortestVectorLIP.WordRAM.LLL.LLLW12

/-!
# [MV13] on the word RAM, XIV: `VoronoiCell` on linearly independent rows

`VoronoiCell` ([MV13, Algorithm 3]; `MV13.voronoiCellZ B = voronoiLevels (lllInt B) k`) on a
basis `B` of `k ≥ 1` linearly independent rows, given as an integer table:

1. `Preprocess`: the reduced basis `B' = lllInt B` (`LLLIntW.program`);
2. the Gram determinants `d_l = gsDet B' l`, `l ≤ k`: the setup of `LLLIntW` run on `B'`
   (`LLLIntW.setup`, the tables of `iInit B'`, whose `d` vector is `gsDet B'` by
   `LLL.sim_iInit`);
3. the integers `0`, `1`, `−1` and the zero vector (`ConstsW`), and `V₁ = [b'₁, −b'₁]` (`V1W`);
4. the levels `2, …, k` (`LevelsW`), with the codes `S : CvppSpec` and `VS : VFilterSpec`;
5. the output table of `V_k` (`OutW`).

It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (toK gsDet lllInt maxNormSq iInit lllFuel lllBits)

variable {m : ℕ}

/-- The rows of an integer table at `p` are vectors (`PVecAt`) at `p + 2 + i l`. -/
theorem pvecAt_rows_of_table {w : ℕ} {mem : ℕ → ℕ} {p F k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℤ} (h : IntMatTableAt w mem p M F) {i : ℕ} (hi : i < k) :
    PVecAt w mem (p + 2 + i * l) (rowsOf M i) F := by
  obtain ⟨T, ⟨-, hsz, -, -, he⟩, hr, hc, hT⟩ := h
  refine ⟨?_, fun c => ?_⟩
  · have : i * l + l ≤ k * l := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [hr, hc] at hsz
    omega
  · have := he i (by omega) c (by rw [hc]; exact c.2)
    rw [hc, hT ⟨i, hi⟩ c] at this
    rw [rowsOf_of_lt M hi, show p + 2 + i * l + c = p + 2 + (i * l + c) by ring]
    exact this

/-- **The setup of `LLLIntW` on renamed registers**: the tables of `iInit z`, from which the Gram
determinants `(iInit z).d l` (`l ≤ n`) are read at the pointers `Pd + 1 + l`. -/
theorem lllSetup_exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n m : ℕ} {z : Fin n → Fin m → ℤ} (hz : LinearIndependent ℤ z) {pT f : ℕ}
    (hbeta : x.regs (g LLLIntW.beta) = radix w) (hhalf : x.regs (g LLLIntW.half) = w / 2)
    (hf : x.regs (g LLLIntW.frontier) = f) (hpT : x.regs (g LLLIntW.ptab) = pT)
    (htab : IntMatTableAt w x.mem pT z f)
    (hfit : Fits w (f + LLLIntW.tablesAlloc n m +
      LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) +
      LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)))
    (hL : Fits w (Nat.log 2 (maxNormSq z) + 1)) (hN : Fits w (lllFuel n (maxNormSq z))) :
    ∃ y, ExecWithin w (LLLIntW.setup.rename g) x y
        (LLLIntW.tablesTime n m + LLLIntW.boundTime n m (Nat.log 2 (maxNormSq z) + 1) +
          LLLInitW.time n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 12) ∧
      (∀ l ≤ n, IntOut w y.mem (y.mem (f + 9 + n * m + n * n + 1 + l)) ((iInit z).d l) (f + 5)
        (f + LLLIntW.tablesAlloc n m) (y.regs (g LLLIntW.frontier))) ∧
      f + LLLIntW.tablesAlloc n m ≤ y.regs (g LLLIntW.frontier) ∧
      y.regs (g LLLIntW.frontier) ≤ f + LLLIntW.tablesAlloc n m +
        LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) +
        LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g LLLIntW.pdx) = f + 9 + n * m + n * n + 1 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, -, -, -, -, h₅, -, -, -, -, -, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hg (LLLIntW.setup_exec hw (x.comap g) hz hbeta hhalf hf hpT htab hfit
      hL hN)
  exact ⟨y, hy, fun l hl => h₁.d l hl, h₂, h₃, h₄, h₅, hframe⟩

namespace MainW

/-! ### Registers -/

/-- `LLLIntW.ptab` in the bank. -/
abbrev lPtab : Fin 360 := 130
/-- `LLLIntW.beta` in the bank. -/
abbrev lBeta : Fin 360 := 131
/-- `LLLIntW.half` in the bank. -/
abbrev lHalf : Fin 360 := 132
/-- `LLLIntW.res` in the bank. -/
abbrev lRes : Fin 360 := 133
/-- `LLLIntW.frontier` in the bank. -/
abbrev lFrontier : Fin 360 := 134
/-- `LLLIntW.pdx` in the bank. -/
abbrev lPdx : Fin 360 := 154
/-- `ConstsW.len` in the bank. -/
abbrev cLen : Fin 360 := 80
/-- `ConstsW.frontier` in the bank. -/
abbrev cFrontier : Fin 360 := 81
/-- `ConstsW.pz` in the bank. -/
abbrev cPz : Fin 360 := 82
/-- `ConstsW.p1` in the bank. -/
abbrev cP1 : Fin 360 := 83
/-- `ConstsW.pm1` in the bank. -/
abbrev cPm1 : Fin 360 := 84
/-- `ConstsW.pzv` in the bank. -/
abbrev cPzv : Fin 360 := 85
/-- `V1W.pb` in the bank. -/
abbrev iPb : Fin 360 := 100
/-- `V1W.pz` in the bank. -/
abbrev iPz : Fin 360 := 101
/-- `V1W.pzv` in the bank. -/
abbrev iPzv : Fin 360 := 102
/-- `V1W.p1` in the bank. -/
abbrev iP1 : Fin 360 := 103
/-- `V1W.len` in the bank. -/
abbrev iLen : Fin 360 := 104
/-- `V1W.beta` in the bank. -/
abbrev iBeta : Fin 360 := 105
/-- `V1W.frontier` in the bank. -/
abbrev iFrontier : Fin 360 := 106
/-- `V1W.pv` in the bank. -/
abbrev iPv : Fin 360 := 111
/-- `LevelsW.pb` in the bank. -/
abbrev vPb : Fin 360 := 300
/-- `LevelsW.kk1` in the bank. -/
abbrev vKk1 : Fin 360 := 301
/-- `LevelsW.pdv` in the bank. -/
abbrev vPdv : Fin 360 := 302
/-- `LevelsW.pz` in the bank. -/
abbrev vPz : Fin 360 := 303
/-- `LevelsW.pzv` in the bank. -/
abbrev vPzv : Fin 360 := 304
/-- `LevelsW.p1` in the bank. -/
abbrev vP1 : Fin 360 := 305
/-- `LevelsW.pm1` in the bank. -/
abbrev vPm1 : Fin 360 := 306
/-- `LevelsW.len` in the bank. -/
abbrev vLen : Fin 360 := 307
/-- `LevelsW.beta` in the bank. -/
abbrev vBeta : Fin 360 := 308
/-- `LevelsW.half` in the bank. -/
abbrev vHalf : Fin 360 := 309
/-- `LevelsW.frontier` in the bank. -/
abbrev vFrontier : Fin 360 := 310
/-- `LevelsW.pv` in the bank. -/
abbrev vPv : Fin 360 := 311
/-- `LevelsW.nv` in the bank. -/
abbrev vNv : Fin 360 := 312
/-- `LevelsW.nn` in the bank. -/
abbrev vNn : Fin 360 := 313
/-- `LevelsW.pow2` in the bank. -/
abbrev vPow : Fin 360 := 314
/-- `OutW.pl` in the bank. -/
abbrev oPl : Fin 360 := 30
/-- `OutW.nl` in the bank. -/
abbrev oNl : Fin 360 := 31
/-- `OutW.len` in the bank. -/
abbrev oLen : Fin 360 := 32
/-- `OutW.frontier` in the bank. -/
abbrev oFrontier : Fin 360 := 33
/-- `OutW.res` in the bank. -/
abbrev oRes : Fin 360 := 34
/-- Input: the basis table (preserved). -/
abbrev pa : Fin 360 := 330
/-- The radix (preserved). -/
abbrev beta : Fin 360 := 331
/-- `w / 2` (preserved). -/
abbrev half : Fin 360 := 332
/-- The frontier. -/
abbrev frontier : Fin 360 := 333
/-- Output: the table of the relevant vectors. -/
abbrev res : Fin 360 := 334
/-- Input: the number `k` of rows (preserved). -/
abbrev kk : Fin 360 := 335
/-- Input: the number `m` of columns (preserved). -/
abbrev mm : Fin 360 := 336
/-- The table of `B' = lllInt B`. -/
abbrev pB : Fin 360 := 337
/-- The address of the pointer to `d_0`. -/
abbrev pdv : Fin 360 := 338
/-- The address of the first row of `B'`. -/
abbrev pb : Fin 360 := 339
/-- The integer `0`. -/
abbrev pz : Fin 360 := 340
/-- The integer `1`. -/
abbrev p1 : Fin 360 := 341
/-- The integer `−1`. -/
abbrev pm1 : Fin 360 := 342
/-- The zero vector. -/
abbrev pzv : Fin 360 := 343
/-- The list `V_n`. -/
abbrev pv : Fin 360 := 344
/-- Its length. -/
abbrev nv : Fin 360 := 345
/-- Constant one. -/
abbrev one : Fin 360 := 346
/-- Constant two. -/
abbrev two : Fin 360 := 347
/-- `k + 1`. -/
abbrev kk1 : Fin 360 := 348

/-- A register of the program (`≥ 330`) is not in the bank. -/
theorem bank_ne {q : Fin 360} (hq : 330 ≤ q.val) :
    q ≠ lPtab ∧ q ≠ lBeta ∧ q ≠ lHalf ∧ q ≠ lFrontier ∧ q ≠ cLen ∧ q ≠ cFrontier ∧ q ≠ iPb ∧
      q ≠ iPz ∧ q ≠ iPzv ∧ q ≠ iP1 ∧ q ≠ iLen ∧ q ≠ iBeta ∧ q ≠ iFrontier ∧ q ≠ vPb ∧ q ≠ vKk1 ∧
      q ≠ vPdv ∧ q ≠ vPz ∧ q ≠ vPzv ∧ q ≠ vP1 ∧ q ≠ vPm1 ∧ q ≠ vLen ∧ q ≠ vBeta ∧ q ≠ vHalf ∧
      q ≠ vFrontier ∧ q ≠ vPv ∧ q ≠ vNv ∧ q ≠ vNn ∧ q ≠ vPow ∧ q ≠ oPl ∧ q ≠ oNl ∧ q ≠ oLen ∧
      q ≠ oFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The program -/

/-- **`VoronoiCell` on linearly independent rows.** -/
def program (S : CvppSpec) (VS : VFilterSpec) : Code .standard 360 := ram[
  one ← #1; two ← #2;
  lPtab ← pa; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LLLIntW.program.rename (natBank (by norm_num))⟫;
  frontier ← lFrontier; pB ← lRes;
  lPtab ← pB; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LLLIntW.setup.rename (natBank (by norm_num))⟫;
  frontier ← lFrontier; pdv ← lPdx;
  cLen ← mm; cFrontier ← frontier;
  ⟪ConstsW.program.rename (natBank (by norm_num))⟫;
  frontier ← cFrontier; pz ← cPz; p1 ← cP1; pm1 ← cPm1; pzv ← cPzv;
  pb ← pB + two;
  iPb ← pb; iPz ← pz; iPzv ← pzv; iP1 ← p1; iLen ← mm; iBeta ← beta; iFrontier ← frontier;
  ⟪V1W.program.rename (natBank (by norm_num))⟫;
  frontier ← iFrontier; pv ← iPv;
  kk1 ← kk + one;
  vPb ← pb; vKk1 ← kk1; vPdv ← pdv; vPz ← pz; vPzv ← pzv; vP1 ← p1; vPm1 ← pm1; vLen ← mm;
  vBeta ← beta; vHalf ← half; vFrontier ← frontier; vPv ← pv; vNv ← two; vNn ← two; vPow ← two;
  ⟪(LevelsW.program S VS).rename (natBank (by norm_num))⟫;
  frontier ← vFrontier; pv ← vPv; nv ← vNv;
  oPl ← pv; oNl ← nv; oLen ← mm; oFrontier ← frontier;
  ⟪OutW.program.rename (natBank (by norm_num))⟫;
  frontier ← oFrontier; res ← oRes ]

/-- The registers written by the program (besides the bank). -/
def allRegs : List (Fin 360) :=
  [one, two, frontier, pB, pdv, pz, p1, pm1, pzv, pb, pv, kk1, nv, res]

/-- The instruction bound of the setup of `LLLIntW` on `k × m` rows with `L' = ⌊log₂ N'⌋ + 1`. -/
def setupTime (k m L' : ℕ) : ℕ :=
  LLLIntW.tablesTime k m + LLLIntW.boundTime k m L' + LLLInitW.time k m L' (4 * k * L') + 12

/-- The cells allocated by the setup of `LLLIntW`. -/
def setupAlloc (k m L' : ℕ) : ℕ :=
  LLLIntW.tablesAlloc k m + LLLMaxNormW.alloc k m L' + LLLInitW.alloc k m L' (4 * k * L')

/-- **The instruction bound**, for `k` rows, `m` columns, `L = ⌊log₂ N⌋ + 1` and
`L' = ⌊log₂ N'⌋ + 1` (`N`, `N'` the largest squared row norms of `B` and `B'`), the bit bound `K`
and `NV = |V_k|`. -/
def time (S : CvppSpec) (VS : VFilterSpec) (k m L L' K NV : ℕ) : ℕ :=
  LLLIntW.time k m L + setupTime k m L' + ConstsW.time m + V1W.time m K + LevelsW.time S VS m k K +
    OutW.time NV m + 100

/-- **The cells allocated** (with a slack term for the number of passes of the setup). -/
def alloc (S : CvppSpec) (VS : VFilterSpec) (k m L L' K NV : ℕ) : ℕ :=
  LLLIntW.alloc k m L + setupAlloc k m L' + (k + 3 * (k * (k - 1)) * L') + (m + 10) +
    V1W.alloc m K + LevelsW.alloc S VS m k K + OutW.time NV m

/-- `voronoiLevels B 1 = [b₁, −b₁]` for the first row `b₁ = rowsOf B 0`. -/
theorem voronoiLevels_one {k : ℕ} (B : Fin k → Fin m → ℤ) :
    voronoiLevels B 1 = [rowsOf B 0, -rowsOf B 0] := by
  have : prefixZ B 1 0 = rowsOf B 0 := rfl
  rw [voronoiLevels, this]

/-- The Gram determinants of the reduced basis are the `d` vector of `iInit`. -/
theorem iInit_d_eq {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    ∀ l ≤ k, (((iInit (lllInt B)).d l : ℤ) : ℚ) =
      gsDet (toK (lllInt B) : Fin k → Fin m → ℚ) l := fun l hl =>
  (ShortestVectorLIP.LLL.sim_iInit (K := ℚ) (lllInt B)
    (ShortestVectorLIP.LLL.linearIndependent_toK_rat (linearIndependent_lllInt hB))).2.d_eq l hl

set_option maxHeartbeats 8000000 in
/-- **`VoronoiCell` on linearly independent rows, on the word RAM.** For a basis `B` of `k ≥ 1`
linearly independent rows given as an integer table at `pa` (`IntMatTableAt`), with `k`, `m` in
`kk`, `mm`, the codes `S`, `VS` and a bit bound `K` with `2 Qbd k N < 2 ^ K` (`N = maxNormSq B`),
the program leaves in `res` an integer table of the list `voronoiLevels (lllInt B) k` of
[MV13, Algorithm 3], within `time` instructions and `alloc` cells. Memory below the frontier and
the registers `≥ 330` outside `allRegs` are unchanged. -/
theorem exec (S : CvppSpec) (VS : VFilterSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 360) {F K k : ℕ}
    {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) (hk : 1 ≤ k)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hkk : x.regs kk = k) (hmm : x.regs mm = m) (hpa : IntMatTableAt w x.mem (x.regs pa) B F)
    (hK : 2 * Qbd k (maxNormSq B) < 2 ^ K)
    (hfit : Fits w (F + alloc S VS k m (Nat.log 2 (maxNormSq B) + 1)
      (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length)) :
    ∃ y, ExecWithin w (program S VS) x y (time S VS k m (Nat.log 2 (maxNormSq B) + 1)
        (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length) ∧
      IntVecListAt w y.mem (y.regs res) (voronoiLevels (lllInt B) k) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc S VS k m (Nat.log 2 (maxNormSq B) + 1)
        (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 360, 330 ≤ q.val → q ∉ allRegs → y.regs q = x.regs q := by
  have hB' : LinearIndependent ℤ (lllInt B) := linearIndependent_lllInt hB
  have hN1 : 1 ≤ maxNormSq B := ShortestVectorLIP.LLL.one_le_maxNormSq B
  have hal : alloc S VS k m (Nat.log 2 (maxNormSq B) + 1) (Nat.log 2 (maxNormSq (lllInt B)) + 1)
      K (voronoiLevels (lllInt B) k).length =
      LLLIntW.alloc k m (Nat.log 2 (maxNormSq B) + 1) +
        setupAlloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1) +
        (k + 3 * (k * (k - 1)) * (Nat.log 2 (maxNormSq (lllInt B)) + 1)) + (m + 10) +
        V1W.alloc m K + LevelsW.alloc S VS m k K +
        OutW.time (voronoiLevels (lllInt B) k).length m :=
    rfl
  have hbits : lllBits (lllInt B) = 4 * k * (Nat.log 2 (maxNormSq (lllInt B)) + 1) := rfl
  have hsal : setupAlloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1) =
      LLLIntW.tablesAlloc k m + LLLMaxNormW.alloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1) +
        LLLInitW.alloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1)
          (4 * k * (Nat.log 2 (maxNormSq (lllInt B)) + 1)) := rfl
  have hLi := LLLIntW.le_initAlloc (m := m) (L := Nat.log 2 (maxNormSq (lllInt B)) + 1) hk
  have hfuel : lllFuel k (maxNormSq (lllInt B)) =
      k + 3 * (k * (k - 1)) * (Nat.log 2 (maxNormSq (lllInt B)) + 1) := rfl
  have hta : LLLIntW.tablesAlloc k m = k * m + k * k + k + 11 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hKQ := pow_le_Qbd (k := k) hN1
  have hK1 : 1 ≤ K := by
    by_contra hK0
    push Not at hK0
    have : K = 0 := by omega
    rw [this] at hK
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  unfold program
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- `Preprocess`: the reduced basis
  wram_call (LLLIntW.exec_rename (natBank (k := 160) (n := 360) (by norm_num))
    (natBank_injective _) hw y₁ (z := B) (f := F) hB (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp; exact hpa)
    (hfit.of_le (by omega)))
    with y₂ ⟨hT₂, hF₂lo, hF₂hi, hm₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs lFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₂.regs lRes = p := ⟨_, rfl⟩
  have hT₂' : IntMatTableAt w y₂.mem PB (lllInt B) F₂ := by
    have h : IntMatTableAt w y₂.mem (y₂.regs lRes) (lllInt B) (y₂.regs lFrontier) := hT₂
    rw [hPB, hF₂e] at h; exact h
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + LLLIntW.alloc k m (Nat.log 2 (maxNormSq B) + 1) := hF₂e ▸ hF₂hi
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have hPB2 : PB + 2 + k * m ≤ F₂ := by
    obtain ⟨T, ⟨-, hsz, -, -, -⟩, hr, hc, -⟩ := hT₂'
    rw [hr, hc] at hsz; exact hsz
  have k₂ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ one → q ≠ two → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
      wram_simp
  have k₂one : y₂.regs one = 1 := by
    rw [hout₂ one (natBank_ne _ (by decide))]; subst hy₁; wram_simp
  have k₂two : y₂.regs two = 2 := by
    rw [hout₂ two (natBank_ne _ (by decide))]; subst hy₁; wram_simp
  wram_exec [hF₂e, hPB, k₂ beta (by decide) (by decide) (by decide), hbeta,
    k₂ half (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- the Gram determinants of `B'`
  wram_call (lllSetup_exec_rename (natBank (k := 160) (n := 360) (by norm_num))
    (natBank_injective _) hw y₃ (z := lllInt B) (pT := PB) (f := F₂) hB'
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by rw [em₃]; exact hT₂')
    (hfit.of_le (by rw [hbits]; omega)) (hfit.of_le (by omega))
    (hfit.of_le (by rw [hfuel]; omega)))
    with y₄ ⟨hd₄, hF₄lo, hF₄hi, hm₄, hpdx₄, hout₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs lFrontier = F' := ⟨_, rfl⟩
  replace hF₄lo : F₂ + LLLIntW.tablesAlloc k m ≤ F₄ := hF₄e ▸ hF₄lo
  replace hF₄hi : F₄ ≤ F₂ + LLLIntW.tablesAlloc k m +
      LLLMaxNormW.alloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1) +
      LLLInitW.alloc k m (Nat.log 2 (maxNormSq (lllInt B)) + 1) (lllBits (lllInt B)) :=
    hF₄e ▸ hF₄hi
  rw [hbits] at hF₄hi
  replace hpdx₄ : y₄.regs lPdx = F₂ + 9 + k * m + k * k + 1 := hpdx₄
  have hd₄' : ∀ l ≤ k, IntAt w y₄.mem (y₄.mem (F₂ + 9 + k * m + k * k + 1 + l))
      ((iInit (lllInt B)).d l) F₄ := fun l hl => by
    have hlo : F₂ + 5 ≤ y₄.regs lFrontier := by rw [hF₄e]; omega
    have h : IntAt w y₄.mem (y₄.mem (F₂ + 9 + k * m + k * k + 1 + l)) ((iInit (lllInt B)).d l)
        (y₄.regs lFrontier) := (hd₄ l hl).intAt hlo
    rw [hF₄e] at h; exact h
  have hm₄' : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have k₄ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ frontier → q ≠ pB → y₄.regs q = y₂.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
      wram_simp
  have k₄pB : y₄.regs pB = PB := by
    rw [hout₄ pB (natBank_ne _ (by decide))]; subst hy₃; wram_simp
  have k₄mm : y₄.regs mm = m := by
    rw [k₄ mm (by decide) (by decide) (by decide), k₂ mm (by decide) (by decide) (by decide), hmm]
  wram_exec [hF₄e, hpdx₄, k₄mm]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- the constants
  wram_call (ConstsW.exec_rename (natBank (k := 90) (n := 360) (by norm_num))
    (natBank_injective _) hw y₅ (F := F₄) (m := m) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (hfit.of_le (by omega)))
    with y₆ ⟨hpz₆, hp1₆, hpm1₆, hpzv₆, -, hF₆, hzA₆, h1A₆, hm1A₆, hzvA₆, -, hm₆, -, hout₆⟩
  replace hpz₆ : y₆.regs cPz = F₄ := hpz₆
  replace hp1₆ : y₆.regs cP1 = F₄ + 2 := hp1₆
  replace hpm1₆ : y₆.regs cPm1 = F₄ + 5 := hpm1₆
  replace hpzv₆ : y₆.regs cPzv = F₄ + 8 := hpzv₆
  replace hF₆ : y₆.regs cFrontier = F₄ + m + 10 := hF₆
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ frontier → q ≠ pdv → y₆.regs q = y₄.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₆ q (natBank_ne _ (by omega))]; subst hy₅
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
      wram_simp
  have k₆pdv : y₆.regs pdv = F₂ + 9 + k * m + k * k + 1 := by
    rw [hout₆ pdv (natBank_ne _ (by decide))]; subst hy₅; wram_simp
  have k₆two : y₆.regs two = 2 := by
    rw [k₆ two (by decide) (by decide) (by decide), k₄ two (by decide) (by decide) (by decide),
      k₂two]
  have k₆one : y₆.regs one = 1 := by
    rw [k₆ one (by decide) (by decide) (by decide), k₄ one (by decide) (by decide) (by decide),
      k₂one]
  have k₆pB : y₆.regs pB = PB := by
    rw [k₆ pB (by decide) (by decide) (by decide), k₄pB]
  have k₆mm : y₆.regs mm = m := by
    rw [k₆ mm (by decide) (by decide) (by decide), k₄mm]
  have k₆beta : y₆.regs beta = radix w := by
    rw [k₆ beta (by decide) (by decide) (by decide), k₄ beta (by decide) (by decide) (by decide),
      k₂ beta (by decide) (by decide) (by decide), hbeta]
  have hfPB : Fits w (PB + 2) := hfit.of_le (by omega)
  wram_exec [hF₆, hpz₆, hp1₆, hpm1₆, hpzv₆, k₆pB, k₆two, k₆mm, k₆beta]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  -- the first level `V₁ = [b'₁, −b'₁]`
  have hmem₇₂ : ∀ a < F₂, y₇.mem a = y₂.mem a := fun a ha => by
    rw [em₇, hm₆' a (by omega), hm₄' a ha]
  have hrow0 : PVecAt w y₇.mem (PB + 2) (rowsOf (lllInt B) 0) (F₄ + m + 10) := by
    have h := pvecAt_rows_of_table hT₂' (i := 0) hk
    rw [Nat.zero_mul, Nat.add_zero] at h
    exact (h.mono_mem hmem₇₂).mono (by omega)
  have hrow0X : rowsOf (lllInt B) 0 ⬝ᵥ rowsOf (lllInt B) 0 ≤ (Qbd k (maxNormSq B) : ℤ) := by
    rw [rowsOf_of_lt _ hk]
    have h1 := lllInt_dot_le hB ⟨0, hk⟩
    have h2 : ((Ebd k (maxNormSq B) : ℕ) : ℤ) ≤ (Qbd k (maxNormSq B) : ℤ) := by
      exact_mod_cast Ebd_le_Qbd hN1
    have h3 : ((Ebd k (maxNormSq B) : ℕ) : ℤ) = 2 ^ (k - 1) * (maxNormSq B : ℤ) := by
      unfold Ebd; push_cast; ring
    linarith
  wram_call (V1W.exec_rename (natBank (k := 120) (n := 360) (by norm_num))
    (natBank_injective _) hw y₇ (F := F₄ + m + 10) (K := K) (X := Qbd k (maxNormSq B))
    (Pb := PB + 2) (Pz := F₄) (Pzv := F₄ + 8) (P1 := F₄ + 2) (v := rowsOf (lllInt B) 0)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) hrow0 (by rw [em₇]; exact hzA₆) (by rw [em₇]; exact hzvA₆)
    (by rw [em₇]; exact h1A₆) hrow0X hK hK1 (hfit.of_le (by omega)))
    with y₈ ⟨hV₈, hF₈lo, hF₈hi, hm₈, -, hout₈⟩
  obtain ⟨F₈, hF₈e⟩ : ∃ F', y₈.regs iFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ p, y₈.regs iPv = p := ⟨_, rfl⟩
  have hV₈' : VNListAt w y₈.mem PV (voronoiLevels (lllInt B) 1) F₈ := by
    have h : VNListAt w y₈.mem (y₈.regs iPv) [rowsOf (lllInt B) 0, -rowsOf (lllInt B) 0]
        (y₈.regs iFrontier) := hV₈
    rw [hPV, hF₈e] at h; rw [voronoiLevels_one]; exact h
  replace hF₈lo : F₄ + m + 10 ≤ F₈ := hF₈e ▸ hF₈lo
  replace hF₈hi : F₈ ≤ F₄ + m + 10 + V1W.alloc m K := hF₈e ▸ hF₈hi
  have hm₈' : ∀ a < F₄ + m + 10, y₈.mem a = y₆.mem a := fun a ha => by rw [hm₈ a ha, em₇]
  have k₈ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ frontier → q ≠ pz → q ≠ p1 → q ≠ pm1 → q ≠ pzv →
      q ≠ pb → y₈.regs q = y₆.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hout₈ q (natBank_ne _ (by omega))]; subst hy₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
    wram_simp
  have k₈v : y₈.regs pb = PB + 2 ∧ y₈.regs pz = F₄ ∧ y₈.regs p1 = F₄ + 2 ∧
      y₈.regs pm1 = F₄ + 5 ∧ y₈.regs pzv = F₄ + 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hout₈ _ (natBank_ne _ (by decide))]; subst hy₇; wram_simp)
  obtain ⟨k₈pb, k₈pz, k₈p1, k₈pm1, k₈pzv⟩ := k₈v
  have k₈kk : y₈.regs kk = k := by
    rw [k₈ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₆ kk (by decide) (by decide) (by decide), k₄ kk (by decide) (by decide) (by decide),
      k₂ kk (by decide) (by decide) (by decide), hkk]
  have k₈one : y₈.regs one = 1 := by
    rw [k₈ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆one]
  have k₈two : y₈.regs two = 2 := by
    rw [k₈ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆two]
  have k₈pdv : y₈.regs pdv = F₂ + 9 + k * m + k * k + 1 := by
    rw [k₈ pdv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆pdv]
  have k₈mm : y₈.regs mm = m := by
    rw [k₈ mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆mm]
  have k₈beta : y₈.regs beta = radix w := by
    rw [k₈ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆beta]
  have k₈half : y₈.regs half = w / 2 := by
    rw [k₈ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₆ half (by decide) (by decide) (by decide),
      k₄ half (by decide) (by decide) (by decide), k₂ half (by decide) (by decide) (by decide),
      hhalf]
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [hF₈e, hPV, k₈kk, k₈one, k₈pb, k₈pdv, k₈pz, k₈pzv, k₈p1, k₈pm1, k₈mm, k₈beta, k₈half,
    k₈two]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  -- the levels
  have hmem₉₂ : ∀ a < F₂, y₉.mem a = y₂.mem a := fun a ha => by
    rw [em₉, hm₈' a (by omega), hm₆' a (by omega), hm₄' a ha]
  have hmem₉₄ : ∀ a < F₄, y₉.mem a = y₄.mem a := fun a ha => by
    rw [em₉, hm₈' a (by omega), hm₆' a ha]
  have hmem₉₆ : ∀ a < F₄ + m + 10, y₉.mem a = y₆.mem a := fun a ha => by
    rw [em₉, hm₈' a ha]
  wram_call (LevelsW.exec_rename S VS (natBank (k := 330) (n := 360) (by norm_num))
    (natBank_injective _) hw y₉ (F := F₈) (K := K) (k := k) (B₀ := B) hB hk (Pb := PB + 2)
    (Pdv := F₂ + 9 + k * m + k * k + 1) (Pz := F₄) (Pzv := F₄ + 8) (P1 := F₄ + 2)
    (Pm1 := F₄ + 5) (Pv := PV) (dv := fun l => (iInit (lllInt B)).d l) (iInit_d_eq hB)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp [voronoiLevels_one]; rfl) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp)
    (fun i hi => by
      have h := pvecAt_rows_of_table hT₂' hi
      exact (h.mono_mem hmem₉₂).mono (by omega))
    (fun l hl => by
      rw [hmem₉₄ _ (by omega)]
      exact ((hd₄' l hl).mono_mem hmem₉₄).mono (by omega))
    (by omega) (by rw [em₉]; exact hV₈')
    ((hzA₆.mono_mem hmem₉₆).mono (by omega)) ((hzvA₆.mono_mem hmem₉₆).mono (by omega))
    ((h1A₆.mono_mem hmem₉₆).mono (by omega)) ((hm1A₆.mono_mem hmem₉₆).mono (by omega)) hK
    (hfit.of_le (by omega)))
    with y₁₀ ⟨hV₁₀, hnv₁₀, hF₁₀lo, hF₁₀hi, hm₁₀, -, hout₁₀⟩
  obtain ⟨F₁₀, hF₁₀e⟩ : ∃ F', y₁₀.regs vFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PV', hPV'⟩ : ∃ p, y₁₀.regs vPv = p := ⟨_, rfl⟩
  have hV₁₀' : VNListAt w y₁₀.mem PV' (voronoiLevels (lllInt B) k) F₁₀ := by
    have h : VNListAt w y₁₀.mem (y₁₀.regs vPv) (voronoiLevels (lllInt B) k)
        (y₁₀.regs vFrontier) := hV₁₀
    rw [hPV', hF₁₀e] at h; exact h
  replace hnv₁₀ : y₁₀.regs vNv = (voronoiLevels (lllInt B) k).length := hnv₁₀
  replace hF₁₀lo : F₈ ≤ F₁₀ := hF₁₀e ▸ hF₁₀lo
  replace hF₁₀hi : F₁₀ ≤ F₈ + LevelsW.alloc S VS m k K := hF₁₀e ▸ hF₁₀hi
  have hm₁₀' : ∀ a < F₈, y₁₀.mem a = y₈.mem a := fun a ha => by rw [hm₁₀ a ha, em₉]
  have k₁₀ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ frontier → q ≠ pv → q ≠ kk1 →
      y₁₀.regs q = y₈.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hout₁₀ q (natBank_ne _ (by omega))]; subst hy₉
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
    wram_simp
  have k₁₀mm : y₁₀.regs mm = m := by
    rw [k₁₀ mm (by decide) (by decide) (by decide) (by decide), k₈mm]
  wram_exec [hF₁₀e, hPV', hnv₁₀, k₁₀mm]
  refine WP.name fun y₁₁ hy₁₁ => ?_
  have em₁₁ : y₁₁.mem = y₁₀.mem := by subst hy₁₁; rfl
  -- the output table
  wram_call (OutW.exec_rename (natBank (k := 40) (n := 360) (by norm_num)) (natBank_injective _)
    y₁₁ (m := m) (F := F₁₀) (P := PV') (V := voronoiLevels (lllInt B) k)
    (by subst hy₁₁; wram_simp) (by subst hy₁₁; wram_simp) (by subst hy₁₁; wram_simp)
    (by subst hy₁₁; wram_simp) (by rw [em₁₁]; exact hV₁₀') (hfit.of_le (by omega)))
    with y₁₂ ⟨hres₁₂, hF₁₂lo, hF₁₂hi, hm₁₂, -, -, -, hout₁₂⟩
  obtain ⟨F₁₂, hF₁₂e⟩ : ∃ F', y₁₂.regs oFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁₂.regs oRes = p := ⟨_, rfl⟩
  have hres₁₂' : IntVecListAt w y₁₂.mem PR (voronoiLevels (lllInt B) k) F₁₂ := by
    have h : IntVecListAt w y₁₂.mem (y₁₂.regs oRes) (voronoiLevels (lllInt B) k)
        (y₁₂.regs oFrontier) := hres₁₂
    rw [hPR, hF₁₂e] at h; exact h
  replace hF₁₂lo : F₁₀ ≤ F₁₂ := hF₁₂e ▸ hF₁₂lo
  replace hF₁₂hi : F₁₂ ≤ F₁₀ + OutW.time (voronoiLevels (lllInt B) k).length m := hF₁₂e ▸ hF₁₂hi
  have k₁₂ : ∀ q : Fin 360, 330 ≤ q.val → q ≠ pv → q ≠ nv → q ≠ frontier →
      y₁₂.regs q = y₁₀.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hout₁₂ q (natBank_ne _ (by omega))]; subst hy₁₁
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂⟩ := bank_ne hq
    wram_simp
  wram_exec [hF₁₂e, hPR]
  refine ⟨by unfold time setupTime; rw [hbits] at *; omega, by wram_simp; exact hres₁₂',
    by wram_simp; omega, by wram_simp; rw [hal, hsal]; omega, fun a ha => ?_,
    fun q hq hn => ?_⟩
  · wram_simp
    rw [hm₁₂ a (by omega), em₁₁, hm₁₀' a (by omega), hm₈' a (by omega), hm₆' a (by omega),
      hm₄' a (by omega), hm₂' a ha]
  · have hn' := hn
    simp only [allRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄⟩ := hn'
    wram_simp
    rw [k₁₂ q hq n₁₁ n₁₃ n₃, k₁₀ q hq n₃ n₁₁ n₁₂, k₈ q hq n₃ n₆ n₇ n₈ n₉ n₁₀, k₆ q hq n₃ n₅,
      k₄ q hq n₃ n₄, k₂ q hq n₁ n₂]

/-- `MainW.exec` on renamed registers. -/
theorem exec_rename (S : CvppSpec) (VS : VFilterSpec) {r' w : ℕ} (g : Fin 360 → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {F K k : ℕ}
    {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) (hk : 1 ≤ k)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hkk : x.regs (g kk) = k) (hmm : x.regs (g mm) = m)
    (hpa : IntMatTableAt w x.mem (x.regs (g pa)) B F)
    (hK : 2 * Qbd k (maxNormSq B) < 2 ^ K)
    (hfit : Fits w (F + alloc S VS k m (Nat.log 2 (maxNormSq B) + 1)
      (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length)) :
    ∃ y, ExecWithin w ((program S VS).rename g) x y (time S VS k m (Nat.log 2 (maxNormSq B) + 1)
        (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length) ∧
      IntVecListAt w y.mem (y.regs (g res)) (voronoiLevels (lllInt B) k) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ F + alloc S VS k m (Nat.log 2 (maxNormSq B) + 1)
        (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      (∀ q : Fin 360, 330 ≤ q.val → q ∉ allRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S VS hw (x.comap g) hB hk hbeta hhalf hf hkk hmm hpa hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end MainW

end ShortestVectorLIP.WordRAM.MV13W
