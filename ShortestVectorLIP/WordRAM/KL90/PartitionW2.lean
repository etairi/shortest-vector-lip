import ShortestVectorLIP.WordRAM.KL90.PartitionW

/-!
# [KL90] toolkit on the word RAM (stage W1): orbits and smallest blocks

Word-RAM (Level W) refinements of `orbitLabels` and `minBlockLabels` of
`Algorithm/KL90/Partition.lean` (Luk93, (3.2)), on top of `BlockLabelsW`: the pairs are written as
two word arrays at the frontier, then the finest invariant partition relating them is computed.
Every program computes its Level-F value exactly. No result of the paper is proved here.

## Programs

* `OrbitLabelsW` (80 registers; `BlockLabelsW` in a bank at `16`): the arrays of `orbitPairs S`
  (`(a, s a)` for every generator `s` and point `a`), then `BlockLabelsW`: **`orbitLabels S`**.
* `MinBlockLabelsW` (80 registers): the one-pair arrays `[x]`, `[y]`, then `BlockLabelsW`:
  **`minBlockLabels S x y`** (the class of `x` is the smallest block through `x` and `y`).

Costs: `OrbitLabelsW.time M |S| = 14 |S| M + BlockLabelsW.time M |S| (|S| M) + 30`, cells
`3 |S| M + M + 1`; `MinBlockLabelsW.time M |S| = BlockLabelsW.time M |S| 1 + 20`, `M + 3` cells.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: the orbit pairs -/

section OrbitF

variable {M : ℕ}

/-- The number of orbit pairs. -/
theorem length_orbitPairs (S : List (Equiv.Perm (Fin M))) :
    (orbitPairs S).length = S.length * M := by
  rw [orbitPairs, length_flatMap_map, List.length_finRange]

/-- The orbit pairs, in coordinates. -/
theorem getElem_orbitPairs (S : List (Equiv.Perm (Fin M))) {j : ℕ}
    (hj : j < (orbitPairs S).length) (hM : 0 < M) (hs : j / M < S.length) :
    (orbitPairs S)[j] = (⟨j % M, Nat.mod_lt _ hM⟩, S[j / M] ⟨j % M, Nat.mod_lt _ hM⟩) := by
  have hl : 0 < (List.finRange M).length := by rw [List.length_finRange]; exact hM
  have hs' : j / (List.finRange M).length < S.length := by rw [List.length_finRange]; exact hs
  refine (getElem_flatMap_map S (List.finRange M) (fun s a => (a, s a)) j hj hl hs').trans ?_
  exact Prod.ext (Fin.ext (by simp)) (by simp)

end OrbitF

/-! ### `OrbitLabelsW` -/

namespace OrbitLabelsW

/-- The bank of `BlockLabelsW`: register `j` is register `16 + j`. -/
def bank (j : Fin 64) : Fin 80 := ⟨16 + j.val, by omega⟩

theorem bank_injective : bank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bank] at this; exact Fin.ext (by omega)

theorem bank_ne (j : Fin 64) (i : Fin 80) (hi : i.val < 16) : bank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bank] at this; omega

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 80 := 0
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 80 := 1
/-- The frontier. -/
abbrev frontier : Fin 80 := 2
/-- Output: the address of the labels. -/
abbrev res : Fin 80 := 3
/-- The number `|S| M` of pairs. -/
abbrev len : Fin 80 := 4
/-- Loop index. -/
abbrev kk : Fin 80 := 5
/-- The generator index `kk / M`. -/
abbrev s : Fin 80 := 6
/-- The point `kk % M`. -/
abbrev a : Fin 80 := 7
/-- The address of the cells of the generator. -/
abbrev sp : Fin 80 := 8
/-- Scratch. -/
abbrev t : Fin 80 := 9
/-- Constant one. -/
abbrev one : Fin 80 := 10
/-- The address of the first points. -/
abbrev pA : Fin 80 := 11
/-- The address of the second points. -/
abbrev pB : Fin 80 := 12
/-- The address of the first pointer of `S`. -/
abbrev q1 : Fin 80 := 13
/-- The point `s a`. -/
abbrev u : Fin 80 := 14
/-- Bank register `BlockLabelsW.pS`. -/
abbrev b0 : Fin 80 := 16
/-- Bank register `BlockLabelsW.pA`. -/
abbrev b1 : Fin 80 := 17
/-- Bank register `BlockLabelsW.pB`. -/
abbrev b2 : Fin 80 := 18
/-- Bank register `BlockLabelsW.np`. -/
abbrev b3 : Fin 80 := 19
/-- Bank register `BlockLabelsW.nn`. -/
abbrev b4 : Fin 80 := 20
/-- Bank register `BlockLabelsW.frontier`. -/
abbrev b5 : Fin 80 := 21
/-- Bank register `BlockLabelsW.res`. -/
abbrev b6 : Fin 80 := 22

/-- One pair: `kk % M` and `S[kk / M] (kk % M)`. -/
def body : Code .standard 80 := ram[
  s ← kk / nn; a ← kk % nn; t ← pA + kk; *t ← a; sp ← q1 + s; sp ← *sp; sp ← sp + one;
  u ← sp + a; u ← *u; t ← pB + kk; *t ← u; kk ← kk + one ]

/-- All pairs. -/
def loop : Code .standard 80 := .loop (.lt kk len) body

/-- **The orbit partition** (`orbitLabels S`). -/
def program : Code .standard 80 := ram[
  one ← #1; len ← *pS; len ← len * nn; q1 ← pS + one; pA ← frontier; pB ← pA + len; kk ← #0;
  ⟪loop⟫; t ← pB + len;
  b0 ← pS; b1 ← pA; b2 ← pB; b3 ← len; b4 ← nn; b5 ← t; ⟪BlockLabelsW.program.rename bank⟫;
  res ← b6; frontier ← b5 ]

/-- The instruction bound for `M` points and `l` generators. -/
def time (M l : ℕ) : ℕ := l * M * 14 + BlockLabelsW.time M l (l * M) + 30

/-- The cells allocated. -/
def alloc (M l : ℕ) : ℕ := 3 * (l * M) + M + 1

private structure OInv (q₀ f M : ℕ) (m₀ : ℕ → ℕ) (S : List (Equiv.Perm (Fin M))) (j : ℕ)
    (y : Data 80) : Prop where
  pS_eq : y.regs pS = q₀
  nn_eq : y.regs nn = M
  len_eq : y.regs len = S.length * M
  one_eq : y.regs one = 1
  q1_eq : y.regs q1 = q₀ + 1
  pA_eq : y.regs pA = f
  pB_eq : y.regs pB = f + S.length * M
  fr_eq : y.regs frontier = f
  cellA : ∀ i < j, y.mem (f + i) = ((orbitPairs S).map fun p => (p.1 : ℕ)).getD i 0
  cellB : ∀ i < j, y.mem (f + S.length * M + i) = ((orbitPairs S).map fun p => (p.2 : ℕ)).getD i 0
  rest : ∀ c, ¬(f ≤ c ∧ c < f + j) → ¬(f + S.length * M ≤ c ∧ c < f + S.length * M + j) →
    y.mem c = m₀ c

set_option maxHeartbeats 2000000 in
private theorem body_step {w q₀ f M : ℕ} {m₀ : ℕ → ℕ} {S : List (Equiv.Perm (Fin M))}
    (hS : PermListAt w m₀ q₀ S f) (hfit : Fits w (f + 2 * (S.length * M))) (y : Data 80)
    (hy : OInv q₀ f M m₀ S (y.regs kk) y) (hlt : y.regs kk < S.length * M) :
    ∃ z, ExecWithin w body y z 12 ∧ OInv q₀ f M m₀ S (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; simp at hlt
  have hs : j / M < S.length := (Nat.div_lt_iff_lt_mul hMpos).2 hlt
  have ham : j % M < M := Nat.mod_lt _ hMpos
  obtain ⟨hSf, -, hSe⟩ := hS
  obtain ⟨hPf, -, hPe⟩ := hSe (j / M) hs
  obtain ⟨P, hP⟩ : ∃ P, m₀ (q₀ + 1 + j / M) = P := ⟨_, rfl⟩
  rw [hP] at hPf hPe
  have eP : y.mem (q₀ + 1 + j / M) = P := by rw [hy.rest _ (by omega) (by omega), hP]
  have eu : y.mem (P + 1 + j % M) = S[j / M] ⟨j % M, ham⟩ := by
    rw [hy.rest _ (by omega) (by omega)]; exact hPe ⟨j % M, ham⟩
  have hjl : j < (orbitPairs S).length := by rw [length_orbitPairs]; exact hlt
  have hpair := getElem_orbitPairs S hjl hMpos hs
  have gA : ((orbitPairs S).map fun p => (p.1 : ℕ)).getD j 0 = j % M := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjl), List.getElem_map, hpair]
  have gB : ((orbitPairs S).map fun p => (p.2 : ℕ)).getD j 0 = S[j / M] ⟨j % M, ham⟩ := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjl), List.getElem_map, hpair]
  have hdj : j / M ≤ j := Nat.div_le_self _ _
  have hmj : j % M ≤ j := Nat.mod_le _ _
  have f1 : Fits w (f + j) := hfit.of_le (by omega)
  have f2 : Fits w (q₀ + 1 + j / M) := hfit.of_le (by omega)
  have f3 : Fits w (P + 1) := hfit.of_le (by omega)
  have f4 : Fits w (P + 1 + j % M) := hfit.of_le (by omega)
  have f5 : Fits w (f + S.length * M + j) := hfit.of_le (by omega)
  have f6 : Fits w (j + 1) := hfit.of_le (by omega)
  have f7 : Fits w (j / M) := hfit.of_le (by omega)
  have f8 : Fits w (j % M) := hfit.of_le (by omega)
  have hne : P + 1 + j % M ≠ f + j := by omega
  unfold body
  wram_exec [hj, hy.nn_eq, hy.pA_eq, hy.q1_eq, hy.one_eq, hy.pB_eq, eP, hne, eu]
  refine ⟨⟨by wram_simp [hy.pS_eq], by wram_simp [hy.nn_eq], by wram_simp [hy.len_eq],
    by wram_simp [hy.one_eq], by wram_simp [hy.q1_eq], by wram_simp [hy.pA_eq],
    by wram_simp [hy.pB_eq], by wram_simp [hy.fr_eq], fun i hi => ?_, fun i hi => ?_,
    fun c hc1 hc2 => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have h1 : f + i ≠ f + S.length * M + j := by omega
      have h2 : f + i ≠ f + j := by omega
      wram_simp [h1, h2]
      exact hy.cellA i hi
    · have h1 : f + i ≠ f + S.length * M + i := by omega
      wram_simp [h1, gA]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have h1 : f + S.length * M + i ≠ f + S.length * M + j := by omega
      have h2 : f + S.length * M + i ≠ f + j := by omega
      wram_simp [h1, h2]
      exact hy.cellB i hi
    · wram_simp [gB]
  · have h1 : c ≠ f + S.length * M + j := by omega
    have h2 : c ≠ f + j := by omega
    wram_simp [h1, h2]
    exact hy.rest c (by omega) (by omega)

set_option maxHeartbeats 4000000 in
/-- **The orbit partition.** With generators `S` (degree `M`, `PermListAt`) at `pS` below the
frontier `f`, `M` in `nn`, and `f + alloc M |S|` fitting a word, the program writes
`orbitLabels S` (`FunAt`) at the address in `res` (at least `f`), within `time M |S|` instructions.
Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 80) {M f : ℕ} {S : List (Equiv.Perm (Fin M))}
    (hf : x.regs frontier = f) (hn : x.regs nn = M) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + alloc M S.length)) :
    ∃ y, ExecWithin w program x y (time M S.length) ∧
      FunAt y.mem (y.regs res) (orbitLabels S) (y.regs frontier) ∧ f ≤ y.regs res ∧
      y.regs frontier ≤ f + alloc M S.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs nn = M := by
  obtain ⟨L, hL⟩ : ∃ L, S.length * M = L := ⟨_, rfl⟩
  have hal : alloc M S.length = 3 * L + M + 1 := by unfold alloc; rw [hL]
  rw [hal] at hfit
  have hSf := hS.1
  have hSl := hS.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w L := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + L) := hfit.of_le (by omega)
  have f5 : Fits w (f + L + L) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hSl, hn, hf, hL]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hI : OInv (x.regs pS) f M x.mem S (y.regs kk) y := by
    rw [hyk]
    subst hy
    exact ⟨by wram_simp, by wram_simp [hn], by wram_simp; omega, by wram_simp, by wram_simp,
      by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf],
      fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
      fun c _ _ => by wram_simp⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := len) (body := body)
    (OInv (x.regs pS) f M x.mem S) (fun y hy => hy.len_eq)
    (body_step hS (hfit.of_le (by omega))) (by omega) hI
  rw [hyk, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hlen : (orbitPairs S).length = L := by rw [length_orbitPairs, hL]
  have hA : WordsAt z.mem f ((orbitPairs S).map fun p => (p.1 : ℕ)) (f + L + L) :=
    ⟨by rw [List.length_map, hlen]; omega, fun i hi => by
      rw [List.length_map, hlen] at hi; exact hIz.cellA i (by omega)⟩
  have hB : WordsAt z.mem (f + L) ((orbitPairs S).map fun p => (p.2 : ℕ)) (f + L + L) :=
    ⟨by rw [List.length_map, hlen], fun i hi => by
      rw [List.length_map, hlen] at hi; have h := hIz.cellB i (by omega); rw [hL] at h; exact h⟩
  have zm : ∀ c < f, z.mem c = x.mem c := fun c hc => hIz.rest c (by omega) (by omega)
  wram_exec [hIz.pB_eq, hIz.len_eq, hIz.pS_eq, hIz.pA_eq, hIz.nn_eq, hL]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = z.mem := by subst hy₁; rfl
  wram_call (BlockLabelsW.exec (y₁.comap bank) (M := M) (f := f + L + L) (S := S)
      (ps := orbitPairs S)
      (by show y₁.regs b5 = f + L + L; subst hy₁; wram_simp)
      (by show y₁.regs b4 = M; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs b0) S (f + L + L); subst hy₁; wram_simp
          exact (hS.mono_mem zm).mono (by omega))
      (by show WordsAt y₁.mem (y₁.regs b1) _ (f + L + L); subst hy₁; wram_simp; exact hA)
      (by show WordsAt y₁.mem (y₁.regs b2) _ (f + L + L); subst hy₁; wram_simp; exact hB)
      (by show y₁.regs b3 = (orbitPairs S).length; subst hy₁; wram_simp [hlen])
      (hfit.of_le (by rw [← hL]; omega)))
    renamed bank_injective with y₂ ⟨⟨hres₂, hL₂, hfr₂, hlo₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 80, r.val < 16 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun j => bank_ne j r hr
  have hres₂' : y₂.regs b6 = f + L + L := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  have hF₂hi : F₂ ≤ f + L + L + 1 + M := by rw [← hF₂]; exact hfr₂
  have hF₂lo : f + L + L + 1 + M ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hBT : BlockLabelsW.time M S.length (orbitPairs S).length =
      BlockLabelsW.time M S.length (S.length * M) := by rw [length_orbitPairs]
  wram_exec [hres₂', hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, ?_, ?_⟩
  · wram_simp
    rw [orbitLabels]
    exact hL₂.mono (by omega)
  · wram_simp
    rw [hmem₂ c (by omega), em₁]
    exact zm c hc
  · wram_simp
    rw [k₂ pS (by decide)]; subst hy₁; wram_simp
    exact hIz.pS_eq
  · wram_simp
    rw [k₂ nn (by decide)]; subst hy₁; wram_simp
    exact hIz.nn_eq

end OrbitLabelsW

/-! ### `MinBlockLabelsW` -/

namespace MinBlockLabelsW

open OrbitLabelsW (bank bank_injective bank_ne)

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 80 := 0
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 80 := 1
/-- The frontier. -/
abbrev frontier : Fin 80 := 2
/-- Output: the address of the labels. -/
abbrev res : Fin 80 := 3
/-- Input: the point `x` (preserved). -/
abbrev rx : Fin 80 := 4
/-- Input: the point `y` (preserved). -/
abbrev ry : Fin 80 := 5
/-- Scratch. -/
abbrev t : Fin 80 := 6
/-- Constant one. -/
abbrev one : Fin 80 := 7
/-- The address of the array `[x]`. -/
abbrev pA : Fin 80 := 8
/-- The address of the array `[y]`. -/
abbrev pB : Fin 80 := 9
/-- Bank register `BlockLabelsW.pS`. -/
abbrev b0 : Fin 80 := 16
/-- Bank register `BlockLabelsW.pA`. -/
abbrev b1 : Fin 80 := 17
/-- Bank register `BlockLabelsW.pB`. -/
abbrev b2 : Fin 80 := 18
/-- Bank register `BlockLabelsW.np`. -/
abbrev b3 : Fin 80 := 19
/-- Bank register `BlockLabelsW.nn`. -/
abbrev b4 : Fin 80 := 20
/-- Bank register `BlockLabelsW.frontier`. -/
abbrev b5 : Fin 80 := 21
/-- Bank register `BlockLabelsW.res`. -/
abbrev b6 : Fin 80 := 22

/-- **The smallest block through two points** (`minBlockLabels S x y = blockLabels S [(x, y)]`). -/
def program : Code .standard 80 := ram[
  one ← #1; pA ← frontier; *pA ← rx; pB ← pA + one; *pB ← ry; t ← pB + one;
  b0 ← pS; b1 ← pA; b2 ← pB; b3 ← one; b4 ← nn; b5 ← t; ⟪BlockLabelsW.program.rename bank⟫;
  res ← b6; frontier ← b5 ]

/-- The instruction bound for `M` points and `l` generators. -/
def time (M l : ℕ) : ℕ := BlockLabelsW.time M l 1 + 20

set_option maxHeartbeats 2000000 in
/-- **The smallest block through two points.** With generators `S` (degree `M`, `PermListAt`) at
`pS` below the frontier `f`, `M` in `nn`, points `p`, `q` in `rx`, `ry`, and `f + 3 + M + |S| M`
fitting a word, the program writes `minBlockLabels S p q` (`FunAt`) at the address in `res` (at
least `f`), within `time M |S|` instructions and at most `M + 3` cells. Memory below `f` and the
inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 80) {M f : ℕ} {S : List (Equiv.Perm (Fin M))} {p q : Fin M}
    (hf : x.regs frontier = f) (hn : x.regs nn = M) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx : x.regs rx = p) (hy : x.regs ry = q) (hfit : Fits w (f + 3 + M + S.length * M)) :
    ∃ y, ExecWithin w program x y (time M S.length) ∧
      FunAt y.mem (y.regs res) (minBlockLabels S p q) (y.regs frontier) ∧ f ≤ y.regs res ∧
      y.regs frontier ≤ f + 3 + M ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧
      y.regs nn = M ∧ y.regs rx = p ∧ y.regs ry = q := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hx, hy, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    have h1 : a ≠ f := by omega
    have h2 : a ≠ f + 1 := by omega
    subst hy₁; wram_simp [h1, h2]
  have hA : WordsAt y₁.mem f ([(p, q)].map fun r => (r.1 : ℕ)) (f + 1 + 1) := by
    refine ⟨by simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have h1 : f ≠ f + 1 := by omega
    subst hy₁; wram_simp [h1]; rfl
  have hB : WordsAt y₁.mem (f + 1) ([(p, q)].map fun r => (r.2 : ℕ)) (f + 1 + 1) := by
    refine ⟨by simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    subst hy₁; wram_simp; rfl
  wram_call (BlockLabelsW.exec (y₁.comap bank) (M := M) (f := f + 1 + 1) (S := S)
      (ps := [(p, q)])
      (by show y₁.regs b5 = f + 1 + 1; subst hy₁; wram_simp)
      (by show y₁.regs b4 = M; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs b0) S (f + 1 + 1); subst hy₁; wram_simp
          exact (hS.mono_mem m₁).mono (by omega))
      (by show WordsAt y₁.mem (y₁.regs b1) _ (f + 1 + 1); subst hy₁; wram_simp; exact hA)
      (by show WordsAt y₁.mem (y₁.regs b2) _ (f + 1 + 1); subst hy₁; wram_simp; exact hB)
      (by show y₁.regs b3 = [(p, q)].length; subst hy₁; wram_simp; rfl)
      (hfit.of_le (by omega)))
    renamed bank_injective with y₂ ⟨⟨hres₂, hL₂, hfr₂, hlo₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 80, r.val < 16 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun j => bank_ne j r hr
  have hres₂' : y₂.regs b6 = f + 1 + 1 := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  have hF₂hi : F₂ ≤ f + 1 + 1 + 1 + M := by rw [← hF₂]; exact hfr₂
  have hF₂lo : f + 1 + 1 + 1 + M ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hBT : BlockLabelsW.time M S.length [(p, q)].length = BlockLabelsW.time M S.length 1 := rfl
  wram_exec [hres₂', hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hL₂.mono (by omega)
  · wram_simp
    rw [hmem₂ a (by omega)]
    exact m₁ a ha
  · wram_simp; rw [k₂ pS (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nn (by decide)]; subst hy₁; wram_simp [hn]
  · wram_simp; rw [k₂ rx (by decide)]; subst hy₁; wram_simp [hx]
  · wram_simp; rw [k₂ ry (by decide)]; subst hy₁; wram_simp [hy]

end MinBlockLabelsW

end ShortestVectorLIP.WordRAM.KL90W
