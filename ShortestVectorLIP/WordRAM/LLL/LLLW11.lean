import ShortestVectorLIP.WordRAM.LLL.LLLW10

/-!
# The integral reduction algorithm on the word RAM, XI: the program and the main theorem

`LLLIntW.program` (`160` registers) computes exactly the integral basis reduction
`ShortestVectorLIP.LLL.lllInt` of [LLL82, §1]: for a linearly independent `n × m` integer basis
`z` given as an integer table (`IntMatTableAt`) below the frontier `f`, it leaves in `res` the
address of an integer table of `lllInt z`, within `LLLIntW.time n m L` instructions and
`LLLIntW.alloc n m L` cells, `L = ⌊log₂ (maxNormSq z)⌋ + 1` (`LLLIntW.exec`). Memory below `f` is
unchanged. The closed forms of the bounds are in `LLLW12`. It proves no numbered lemma of the
paper.

## The program

1. `tables` (`LLLW9`): the integers `0` and `1` and the tables of `initTables z 0` at the frontier
   (the memory layout is described in `LLLW9`);
2. `bound` (`LLLW9`): `L` and the number of passes `N = lllFuel n (maxNormSq z)`;
3. `initCall` (`LLLW10`): the tables of `iInit z`; then `k = 2` and no pass run yet (`setup`);
4. `loop` (`LLLW10`): at most `N` passes, stopping as soon as `k > n`;
5. `res ← Pb`: the basis table, an integer table of `(iRun N (iInit z)).b = lllInt z`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.LLL

namespace LLLIntW

/-- The tables of `initTables z 0` and the number of passes. -/
def pre : Code .standard 160 := ram[ ⟪tables⟫; ⟪bound⟫ ]

/-- The tables of `iInit z`, with `k = 2` and no pass run yet. -/
def setup : Code .standard 160 := ram[ ⟪pre⟫; ⟪initCall⟫; kk ← #2; cnt ← #0 ]

/-- **The integral basis reduction algorithm of [LLL82, §1] on the word RAM** (`lllInt`): the
tables of `initTables z 0`, the number of passes, the tables of `iInit z`, at most
`lllFuel n (maxNormSq z)` passes from `k = 2`, and the address of the basis table in `res`. -/
def program : Code .standard 160 := ram[ ⟪setup⟫; ⟪loop⟫; res ← pb ]

/-- **The instruction bound**, for `n` rows, `m` columns and `L = ⌊log₂ (maxNormSq z)⌋ + 1`: the
tables, the number of passes, the initialization with `K = 4 n L`, and `n + 3 n (n − 1) L` passes.
-/
def time (n m L : ℕ) : ℕ :=
  tablesTime n m + boundTime n m L + LLLInitW.time n m L (4 * n * L) +
    (n + 3 * (n * (n - 1)) * L) * (LLLStepW.time n m (4 * n * L) + 17) + 20

/-- **The cells allocated**, for `n` rows, `m` columns and `L = ⌊log₂ (maxNormSq z)⌋ + 1`. -/
def alloc (n m L : ℕ) : ℕ :=
  tablesAlloc n m + LLLMaxNormW.alloc n m L + LLLInitW.alloc n m L (4 * n * L) +
    (n + 3 * (n * (n - 1)) * L) * LLLStepW.alloc n m (4 * n * L)

/-- For `n ≥ 1`, the bit length `L` is at most the cells of the initialization. -/
theorem le_initAlloc {n m L : ℕ} (hn : 1 ≤ n) : L ≤ LLLInitW.alloc n m L (4 * n * L) := by
  unfold LLLInitW.alloc LLLInitW.colAlloc LLLRecW.alloc BareissEntry.alloc
  have h1 : L ≤ 4 * n * L := by
    have : 1 * L ≤ (4 * n) * L := Nat.mul_le_mul_right L (by omega)
    omega
  have h2 : 4 * n * L + 1 ≤ (4 * n * L + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : 25 * (4 * n * L + 1) ^ 2 ≤ n * (25 * (4 * n * L + 1) ^ 2) :=
    Nat.le_mul_of_pos_left _ hn
  have h4 : LLLVec.alloc m L + n * (25 * (4 * n * L + 1) ^ 2) ≤
      (n + 1) * (LLLVec.alloc m L + n * (25 * (4 * n * L + 1) ^ 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h5 : (n + 1) * (LLLVec.alloc m L + n * (25 * (4 * n * L + 1) ^ 2)) ≤
      n * ((n + 1) * (LLLVec.alloc m L + n * (25 * (4 * n * L + 1) ^ 2))) :=
    Nat.le_mul_of_pos_left _ hn
  omega

/-- **The tables of `initTables z 0` and the number of passes** (`tables`, `bound`). -/
theorem pre_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    {pT f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpT : x.regs ptab = pT) (htab : IntMatTableAt w x.mem pT z f)
    (hfit : Fits w (f + tablesAlloc n m + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1)))
    (hL : Fits w (Nat.log 2 (maxNormSq z) + 1)) (hN : Fits w (lllFuel n (maxNormSq z))) :
    ∃ y, ExecWithin w pre x y (tablesTime n m + boundTime n m (Nat.log 2 (maxNormSq z) + 1)) ∧
      TabsAt w y.mem (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) n m (tabAt z)
        (tabAt (initTables z 0).2) (initTables z 0).1 (f + 5) (f + tablesAlloc n m)
        (y.regs frontier) ∧
      IntOut w y.mem (y.regs p0) 0 (f + 5) (f + tablesAlloc n m) (y.regs frontier) ∧
      f + tablesAlloc n m ≤ y.regs frontier ∧
      y.regs frontier ≤ f + tablesAlloc n m + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pbx = f + 5 + 2 ∧ y.regs plx = f + 7 + n * m + 2 ∧
      y.regs pdx = f + 9 + n * m + n * n + 1 ∧ y.regs mm = m ∧ y.regs nn = n ∧
      y.regs n1 = n + 1 ∧ y.regs one = 1 ∧ y.regs fuel = lllFuel n (maxNormSq z) ∧
      y.regs pb = f + 5 ∧ y.regs ptab = pT := by
  obtain ⟨TA, hTA⟩ : ∃ v, tablesAlloc n m = v := ⟨_, rfl⟩
  have hTA' : n * m + n * n + n + 11 = TA := hTA
  rw [hTA] at hfit ⊢
  unfold pre
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (tables_exec hw x hpT hf htab (by rw [hTA]; exact hfit.of_le (by omega)))
    with x₁ ⟨htab₁, hz0₁, hz1₁, hm₁, e₁one, e₁n, e₁m, e₁n1, e₁p0, e₁p1, e₁pb, e₁pbx, e₁plx,
      e₁pdx, e₁f, e₁β, e₁h, e₁pt⟩
  rw [hTA] at htab₁ e₁f
  have hlay : TabsLayout (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) n m (f + 5) (f + TA) :=
    ⟨le_rfl, by omega, by omega, by omega⟩
  wram_call (bound_exec hw x₁ (z := z) (Pb := f + 5) (lo := f + 5) (hi := f + TA) (F := f + TA)
    (by rw [e₁β, hbeta]) (by rw [e₁h, hhalf]) e₁f e₁pbx e₁m e₁n e₁one
    (by rw [e₁p0]; exact Or.inl hz0₁) (by rw [e₁p1]; exact Or.inl hz1₁) (by omega) le_rfl
    (by omega) (by omega) htab₁.b hfit hL hN)
    with x₂ ⟨e₂L, e₂N, hm₂, hF₂, hF₂', hr₂⟩
  have hz0₂ : IntOut w x₂.mem f 0 (f + 5) (f + TA) (x₂.regs frontier) :=
    (IntOut.of_mem (w := w) (Or.inl hz0₁ : IntOut w x₁.mem f 0 (f + 5) (f + TA) (f + TA)) hm₂
      (by omega)).mono hF₂
  refine ⟨by omega, (htab₁.of_mem hlay le_rfl hm₂).mono hF₂, ?_, hF₂, hF₂',
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], ?_⟩
  · rw [hr₂ _ (by decide) (by decide), e₁p0]; exact hz0₂
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e₂N, ?_, ?_⟩ <;>
      (rw [hr₂ _ (by decide) (by decide)]) <;> omega

/-- **The tables of `iInit z`**, with `k = 2` and no pass run yet (`pre`, `initCall`). -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {pT f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hpT : x.regs ptab = pT)
    (htab : IntMatTableAt w x.mem pT z f)
    (hfit : Fits w (f + tablesAlloc n m + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) +
      LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z)))
    (hL : Fits w (Nat.log 2 (maxNormSq z) + 1)) (hN : Fits w (lllFuel n (maxNormSq z))) :
    ∃ y, ExecWithin w setup x y (tablesTime n m + boundTime n m (Nat.log 2 (maxNormSq z) + 1) +
        LLLInitW.time n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 12) ∧
      StAt w y.mem (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) (iInit z) (f + 5)
        (f + tablesAlloc n m) (y.regs frontier) ∧
      f + tablesAlloc n m ≤ y.regs frontier ∧
      y.regs frontier ≤ f + tablesAlloc n m + LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) +
        LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pbx = f + 5 + 2 ∧ y.regs plx = f + 7 + n * m + 2 ∧
      y.regs pdx = f + 9 + n * m + n * n + 1 ∧ y.regs mm = m ∧ y.regs nn = n ∧
      y.regs n1 = n + 1 ∧ y.regs one = 1 ∧ y.regs fuel = lllFuel n (maxNormSq z) ∧
      y.regs cnt = 0 ∧ y.regs kk = 2 ∧ y.regs pb = f + 5 ∧ y.regs ptab = pT := by
  obtain ⟨TA, hTA⟩ : ∃ v, tablesAlloc n m = v := ⟨_, rfl⟩
  have hTA' : n * m + n * n + n + 11 = TA := hTA
  obtain ⟨MA, hMA⟩ : ∃ v, LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) = v := ⟨_, rfl⟩
  obtain ⟨IA, hIA⟩ : ∃ v, LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) = v :=
    ⟨_, rfl⟩
  rw [hTA, hMA, hIA] at hfit ⊢
  have hlay : TabsLayout (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) n m (f + 5) (f + TA) :=
    ⟨le_rfl, by omega, by omega, by omega⟩
  unfold setup
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (pre_exec hw x hbeta hhalf hf hpT htab
    (by rw [hTA, hMA]; exact hfit.of_le (by omega)) hL hN)
    with x₂ ⟨htab₂, hz0₂, hF₂, hF₂', hm₂, k₂β, k₂h, k₂b, k₂l, k₂d, k₂m, k₂n, k₂n1, k₂one, k₂fu,
      k₂pb, k₂pt⟩
  rw [hTA] at htab₂ hz0₂ hF₂ hF₂'
  rw [hMA] at hF₂'
  refine WP.seq ?_
  wram_call (initCall_exec hw x₂ hz (Pb := f + 5) (Pl := f + 7 + n * m)
    (Pd := f + 9 + n * m + n * n) (lo := f + 5) (hi := f + TA) (F := x₂.regs frontier) k₂β k₂h
    rfl k₂b k₂l k₂d k₂m k₂n hz0₂ hlay hF₂ htab₂ (hIA ▸ hfit.of_le (by omega)))
    with x₃ ⟨hst₃, hm₃, hF₃, hF₃', hr₃⟩
  rw [hIA] at hF₃'
  have k₃ : x₃.regs beta = radix w ∧ x₃.regs half = w / 2 ∧ x₃.regs pbx = f + 5 + 2 ∧
      x₃.regs plx = f + 7 + n * m + 2 ∧ x₃.regs pdx = f + 9 + n * m + n * n + 1 ∧
      x₃.regs mm = m ∧ x₃.regs nn = n ∧ x₃.regs n1 = n + 1 ∧ x₃.regs one = 1 ∧
      x₃.regs fuel = lllFuel n (maxNormSq z) ∧ x₃.regs pb = f + 5 ∧ x₃.regs ptab = pT := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rwa [hr₃ _ (by decide) (by decide)])
  obtain ⟨k₃β, k₃h, k₃b, k₃l, k₃d, k₃m, k₃n, k₃n1, k₃one, k₃fu, k₃pb, k₃pt⟩ := k₃
  wram_exec
  refine ⟨by wram_simp; exact hst₃, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₃ a (by omega) (Or.inl (by omega)), hm₂ a ha], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    wram_simp [k₃β, k₃h, k₃b, k₃l, k₃d, k₃m, k₃n, k₃n1, k₃one, k₃fu, k₃pb, k₃pt]

/-- **The integral basis reduction algorithm of [LLL82, §1] on the word RAM.** For a linearly
independent basis `z` of `n` integer vectors of length `m`, given as an integer table at `ptab`
below the frontier `f` (`IntMatTableAt`), with the radix in `beta` and the half width in `half`,
the program leaves in `res` the address of an integer table of `lllInt z` below the new frontier,
within `time n m L` instructions and `alloc n m L` cells, `L = ⌊log₂ (maxNormSq z)⌋ + 1`. Memory
below `f`, the radix, the half width and `ptab` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ} {f : ℕ}
    (hz : LinearIndependent ℤ z) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (htab : IntMatTableAt w x.mem (x.regs ptab) z f)
    (hfit : Fits w (f + alloc n m (Nat.log 2 (maxNormSq z) + 1))) :
    ∃ y, ExecWithin w program x y (time n m (Nat.log 2 (maxNormSq z) + 1)) ∧
      IntMatTableAt w y.mem (y.regs res) (lllInt z) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n m (Nat.log 2 (maxNormSq z) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ptab = x.regs ptab := by
  have hK : lllBits z = 4 * n * (Nat.log 2 (maxNormSq z) + 1) := rfl
  obtain ⟨TA, hTA⟩ : ∃ v, tablesAlloc n m = v := ⟨_, rfl⟩
  obtain ⟨MA, hMA⟩ : ∃ v, LLLMaxNormW.alloc n m (Nat.log 2 (maxNormSq z) + 1) = v := ⟨_, rfl⟩
  obtain ⟨IA, hIA⟩ : ∃ v, LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) = v :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, LLLStepW.alloc n m (lllBits z) = v := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ v, lllFuel n (maxNormSq z) = v := ⟨_, rfl⟩
  obtain ⟨IT, hIT⟩ : ∃ v, LLLInitW.time n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) = v :=
    ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ v, LLLStepW.time n m (lllBits z) = v := ⟨_, rfl⟩
  have halloc : alloc n m (Nat.log 2 (maxNormSq z) + 1) = TA + MA + IA + N * E := by
    subst hTA hMA hIA hE hN; rfl
  have htime : time n m (Nat.log 2 (maxNormSq z) + 1) = tablesTime n m +
      boundTime n m (Nat.log 2 (maxNormSq z) + 1) + IT + N * (ST + 17) + 20 := by
    subst hIT hST hN; rfl
  have hTA' : n * m + n * n + n + 11 = TA := hTA
  rw [halloc] at hfit ⊢
  rw [htime]
  have hE1 : 1 ≤ E := hE ▸ one_le_stepAlloc n m (lllBits z)
  have hNE : N ≤ N * E := Nat.le_mul_of_pos_right _ hE1
  have hLfit : Fits w (Nat.log 2 (maxNormSq z) + 1) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · have h1 : maxNormSq z = 1 := by subst hn0; simp [maxNormSq]
      rw [h1, Nat.log_one_right]
      exact fits_one (by omega)
    · have h := le_initAlloc (m := m) (L := Nat.log 2 (maxNormSq z) + 1) hn0
      rw [← hK, hIA] at h
      exact hfit.of_le (by omega)
  have hNfit : Fits w (lllFuel n (maxNormSq z)) := hN ▸ hfit.of_le (by omega)
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptab = p := ⟨_, rfl⟩
  rw [hpT] at htab ⊢
  have hlay : TabsLayout (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) n m (f + 5) (f + TA) :=
    ⟨le_rfl, by omega, by omega, by omega⟩
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (setup_exec hw x hz hbeta hhalf hf hpT htab
    (by rw [hTA, hMA, hIA]; exact hfit.of_le (by omega)) hLfit hNfit)
    with x₄ ⟨hst₄, hF₄, hF₄', hm₄, e₄β, e₄h, e₄b, e₄l, e₄d, e₄m, e₄n, e₄n1, e₄one, e₄fu, e₄c,
      e₄k, e₄pb, e₄pt⟩
  rw [hTA] at hst₄ hF₄ hF₄'
  rw [hMA, hIA] at hF₄'
  have hI₄ : LoopInv w z (f + 5) (f + 7 + n * m) (f + 9 + n * m + n * n) (f + 5) (f + TA)
      (x₄.regs frontier) (LLLStepW.alloc n m (lllBits z)) (lllFuel n (maxNormSq z)) x₄.mem x₄
      x₄ := by
    refine ⟨by omega, fun _ _ _ => rfl, ?_, ?_, le_rfl, by omega, fun _ _ _ => rfl⟩
    · rw [e₄c]; exact hst₄
    · rw [e₄c, e₄k, show iRun 0 (iInit z) = iInit z from rfl, LLLInitW.iInit_eq]
  refine WP.seq ?_
  wram_call (loop_exec hw hz x₄ e₄β e₄h e₄b e₄l e₄d e₄m e₄n e₄n1 e₄one e₄fu hlay hF₄
    (by rw [hE, hN]; exact hfit.of_le (by omega)) hI₄ e₄c)
    with x₅ ⟨⟨-, hfz₅, hst₅, -, hF₅, hF₅', hm₅⟩, hc₅⟩
  rw [hc₅] at hst₅ hF₅'
  rw [hE, hN] at hF₅'
  have e₅ : x₅.regs pb = f + 5 ∧ x₅.regs beta = radix w ∧ x₅.regs half = w / 2 ∧
      x₅.regs ptab = pT := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rwa [hfz₅ _ (by decide) (by decide)])
  obtain ⟨e₅pb, e₅β, e₅h, e₅pt⟩ := e₅
  wram_exec [e₅pb]
  refine ⟨by rw [← hIT, ← hST, ← hN]; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, by wram_simp [e₅β], by wram_simp [e₅h], by wram_simp [e₅pt]⟩
  · wram_simp
    refine ⟨⟨n, m, Cslib.tabulateTable n m (tabAt (lllInt z))⟩,
      ⟨Cslib.isTableShape_tabulateTable _ _ _, by show f + 5 + 2 + n * m ≤ _; omega,
        hst₅.hdr.1, hst₅.hdr.2.1, fun i hi j hj => ?_⟩, rfl, rfl, fun i j => ?_⟩
    · have hi' : i < n := hi
      have hj' : j < m := hj
      show IntAt w x₅.mem (x₅.mem (f + 5 + 2 + (i * m + j)))
        (Cslib.rowEntry (Cslib.tabulateTable n m (tabAt (lllInt z))) i j) (x₅.regs frontier)
      rw [Cslib.rowEntry_tabulateTable_of_lt _ hi' hj', ← Nat.add_assoc]
      exact (hst₅.b i hi' j hj').intAt (by omega)
    · show Cslib.rowEntry (Cslib.tabulateTable n m (tabAt (lllInt z))) i j = lllInt z i j
      rw [Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, tabAt_fin]
  · wram_simp
    rw [hm₅ a (by omega) (Or.inl (by omega)), hm₄ a ha]

/-- **The algorithm on renamed registers.** `LLLIntW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n m : ℕ} {z : Fin n → Fin m → ℤ} {f : ℕ} (hz : LinearIndependent ℤ z)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (htab : IntMatTableAt w x.mem (x.regs (g ptab)) z f)
    (hfit : Fits w (f + alloc n m (Nat.log 2 (maxNormSq z) + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time n m (Nat.log 2 (maxNormSq z) + 1)) ∧
      IntMatTableAt w y.mem (y.regs (g res)) (lllInt z) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc n m (Nat.log 2 (maxNormSq z) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g ptab) = x.regs (g ptab) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hz hbeta hhalf hf htab hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end LLLIntW

end ShortestVectorLIP.WordRAM
