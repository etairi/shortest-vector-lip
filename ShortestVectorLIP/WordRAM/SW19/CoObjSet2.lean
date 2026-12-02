import ShortestVectorLIP.WordRAM.SW19.CoObjSet

/-!
# [SW19, Theorem 17] on the word RAM: copies and last pairs (M9, W6)

Two helpers of the set case of CL_Object after its entries (`ObjSetFin`). It proves no numbered
statement of [SW19] or of the paper.

* `ObjSetCopyW` (12 registers; `pn 0` the count `n`, `ps 1` the source, `pds 2` its stride,
  `pd 3` the destination, `pdd 4` its stride): the cell `D + DD·i` receives the cell `S + DS·i`
  for `i < n` (all sources below the destination `D`, `DD > 0`); no other cell changes.
  `time n = 7 n + 8`. It builds the list of the second words of a list of pairs
  (`wordListListAt_of_copy`) and the list of pairs of two pointer arrays (`pairListAt_of_copy`).
* `ObjSetLastW` (16 registers; `psc 0` a list of nonempty lists of word pairs
  (`PairListListAt`), `frontier 1`, `res 2`): the array `[n, c₀, c₀, c₁, c₁, …]` at the frontier,
  `cₖ` the first word of the last pair of the list `k`. `time n = 17 n + 12`,
  `alloc n = 2 n + 1`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-- With `w ≥ 2`, the word `2` fits. -/
theorem objSet_fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 := by
  show 2 < 2 ^ w
  have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  omega

/-! ### `ObjSetCopyW`: a strided copy -/

namespace ObjSetCopyW

/-- Input: the count `n` (kept). -/
abbrev pn : Fin 12 := 0
/-- Input: the first source cell (kept). -/
abbrev ps : Fin 12 := 1
/-- Input: the stride of the source (kept). -/
abbrev pds : Fin 12 := 2
/-- Input: the first destination cell (kept). -/
abbrev pd : Fin 12 := 3
/-- Input: the stride of the destination (kept). -/
abbrev pdd : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- The loop counter. -/
abbrev k : Fin 12 := 6
/-- The current source cell. -/
abbrev a : Fin 12 := 7
/-- The current destination cell. -/
abbrev b : Fin 12 := 8
/-- Value scratch. -/
abbrev v : Fin 12 := 9

/-- One cell. -/
def body : Code .standard 12 := ram[ v ← *a; *b ← v; a ← a + pds; b ← b + pdd; k ← k + one ]

/-- All cells. -/
def loop : Code .standard 12 := .loop (.lt k pn) body

/-- **The strided copy.** -/
def program : Code .standard 12 := ram[ one ← #1; k ← #0; a ← ps; b ← pd; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 7 * n + 8

theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

/-- The invariant of the loop after `j` cells. -/
def CInv (z : Data 12) (S DS D DD : ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs a = S + DS * j ∧ y.regs b = D + DD * j ∧
    (∀ i < j, y.mem (D + DD * i) = z.mem (S + DS * i)) ∧
    (∀ c, (∀ i < j, c ≠ D + DD * i) → y.mem c = z.mem c) ∧
    ∀ r : Fin 12, r ≠ v → r ≠ a → r ≠ b → r ≠ k → y.regs r = z.regs r

theorem copy_step {w n S DS D DD : ℕ} {z : Data 12} (hds : z.regs pds = DS)
    (hdd : z.regs pdd = DD) (hone : z.regs one = 1) (hDD : 0 < DD)
    (hsrc : ∀ i < n, S + DS * i < D) (hfs : Fits w (S + DS * n)) (hfd : Fits w (D + DD * n))
    (y : Data 12) (hy : CInv z S DS D DD (y.regs k) y) (hlt : y.regs k < n) :
    ∃ y', ExecWithin w body y y' 5 ∧ CInv z S DS D DD (y.regs k + 1) y' ∧
      y'.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ha, hb, hw, hrest, hregs⟩ := hy
  have yds : y.regs pds = DS := by
    rw [hregs pds (by decide) (by decide) (by decide) (by decide), hds]
  have ydd : y.regs pdd = DD := by
    rw [hregs pdd (by decide) (by decide) (by decide) (by decide), hdd]
  have yone : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have hsj := hsrc j hlt
  have hmulS : DS * (j + 1) ≤ DS * n := Nat.mul_le_mul_left _ hlt
  have hmulD : DD * (j + 1) ≤ DD * n := Nat.mul_le_mul_left _ hlt
  have hjn : j + 1 ≤ DD * n := le_trans hlt (Nat.le_mul_of_pos_left n hDD)
  have hread : y.mem (S + DS * j) = z.mem (S + DS * j) := by
    refine hrest _ fun i hi e => ?_
    have : D ≤ D + DD * i := Nat.le_add_right _ _
    omega
  have f1 : Fits w (S + DS * j + DS) := hfs.of_le (by rw [Nat.mul_succ] at hmulS; omega)
  have f2 : Fits w (D + DD * j + DD) := hfd.of_le (by rw [Nat.mul_succ] at hmulD; omega)
  have f3 : Fits w (j + 1) := hfd.of_le (by omega)
  unfold body
  wram_exec [ha, hb, hread, yds, ydd, yone, hj]
  refine ⟨⟨?_, ?_, fun i hi => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
  · wram_simp; rw [Nat.mul_succ]; omega
  · wram_simp; rw [Nat.mul_succ]; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hlt' : DD * i < DD * j := Nat.mul_lt_mul_of_pos_left hi hDD
      have hne : D + DD * i ≠ D + DD * j := by omega
      wram_simp
      exact hw i hi
    · wram_simp
  · have hne : c ≠ D + DD * j := hc j (Nat.lt_succ_self j)
    wram_simp
    exact hrest c fun i hi => hc i (Nat.lt_succ_of_lt hi)
  · wram_simp
    exact hregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 4000000 in
/-- **The strided copy on the word RAM.** With `n` at `pn`, the source `S` and its stride `DS` at
`ps`, `pds`, the destination `D` and its stride `DD > 0` at `pd`, `pdd`, every source cell
`S + DS·i` (`i < n`) below `D`, the program copies the cell `S + DS·i` to `D + DD·i` for `i < n`,
within `time n` instructions; every other cell is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {n S DS D DD : ℕ} (hn : x.regs pn = n)
    (hs : x.regs ps = S) (hds : x.regs pds = DS) (hd : x.regs pd = D) (hdd : x.regs pdd = DD)
    (hDD : 0 < DD) (hsrc : ∀ i < n, S + DS * i < D) (hfs : Fits w (S + DS * n))
    (hfd : Fits w (D + DD * n)) :
    ∃ y, ExecWithin w program x y (time n) ∧
      (∀ i < n, y.mem (D + DD * i) = x.mem (S + DS * i)) ∧
      ∀ c, (∀ i < n, c ≠ D + DD * i) → y.mem c = x.mem c := by
  have f1 : Fits w 1 := (objSet_fits_two hw).of_le (by omega)
  unfold program
  wram_exec [hs, hd]
  refine WP.name fun z hz => ?_
  have za : z.regs a = S + DS * 0 := by subst hz; wram_simp [hs]; simp
  have zb : z.regs b = D + DD * 0 := by subst hz; wram_simp [hd]; simp
  have zds : z.regs pds = DS := by subst hz; wram_simp [hds]
  have zdd : z.regs pdd = DD := by subst hz; wram_simp [hdd]
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have zk : z.regs k = 0 := by subst hz; wram_simp
  have zpn : z.regs pn = n := by subst hz; wram_simp [hn]
  have zmem : z.mem = x.mem := by subst hz; rfl
  have hI₀ : CInv z S DS D DD (z.regs k) z := by
    rw [zk]
    exact ⟨za, zb, fun i hi => absurd hi (by omega), fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨-, -, hyw, hyrest, -⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := pn) (N := n) (T := 5) (body := body) (CInv z S DS D DD)
    (fun y hy => by rw [hy.2.2.2.2 pn (by decide) (by decide) (by decide) (by decide), zpn])
    (fun y hy hlt => copy_step zds zdd zone hDD hsrc hfs hfd y hy hlt) (by omega) hI₀
  rw [zk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  refine ⟨by unfold time; omega, fun i hi => by rw [hyw i hi, zmem],
    fun c hc => by rw [hyrest c hc, zmem]⟩

/-- `ObjSetCopyW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r)
    {n S DS D DD : ℕ} (hn : x.regs (g pn) = n) (hs : x.regs (g ps) = S)
    (hds : x.regs (g pds) = DS) (hd : x.regs (g pd) = D) (hdd : x.regs (g pdd) = DD)
    (hDD : 0 < DD) (hsrc : ∀ i < n, S + DS * i < D) (hfs : Fits w (S + DS * n))
    (hfd : Fits w (D + DD * n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧
      (∀ i < n, y.mem (D + DD * i) = x.mem (S + DS * i)) ∧
      (∀ c, (∀ i < n, c ≠ D + DD * i) → y.mem c = x.mem c) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hn hs hds hd hdd hDD hsrc hfs hfd)
  exact ⟨y, hy, h₁, h₂, hframe⟩

end ObjSetCopyW

/-! ### Layouts built by copies -/

section CopyLayouts

variable {w : ℕ} {m m' : ℕ → ℕ}

/-- **The second words of a list of pairs**: an array of the second words of the pairs `es` at
`B` (`PairListAt`), each a stored word list `ks[i]`, is the list of word lists `ks`. -/
theorem objSet_wordListListAt_snd {B Q F F' : ℕ} {es : List (ℕ × ℕ)} {ks : List (List ℕ)}
    (he : CoSet.PairListAt w m B es F) (hlen : es.length = ks.length)
    (hk : ∀ i (hi : i < ks.length), WordListAt w m (es[i]'(by omega)).2 ks[i] F)
    (hlow : ∀ a < F, m' a = m a) (hFQ : F ≤ Q) (hQ : Q + 1 + ks.length ≤ F')
    (h0 : m' Q = ks.length) (h1 : ∀ i < ks.length, m' (Q + 1 + i) = m (B + 2 + 2 * i)) :
    WordListListAt w m' Q ks F' := by
  refine ⟨hQ, h0, fun i hi => ?_⟩
  rw [h1 i hi, (he.2.2 i (by omega)).2]
  exact ((hk i hi).mono_mem hlow).mono (by omega)

/-- **The pairs of two arrays**: the array `[t, a₀, b₀, a₁, b₁, …]` of the entries of two arrays
at `A + 1` and `K + 1` is the list of pairs of those entries. -/
theorem objSet_pairListAt_zip {A K E F' t : ℕ} (hE : E + 1 + 2 * t ≤ F') (h0 : m' E = t)
    (h1 : ∀ i < t, m' (E + 1 + 2 * i) = m (A + 1 + i))
    (h2 : ∀ i < t, m' (E + 2 + 2 * i) = m (K + 1 + i)) :
    CoSet.PairListAt w m' E ((List.range t).map fun j => (m (A + 1 + j), m (K + 1 + j))) F' := by
  refine ⟨by rw [List.length_map, List.length_range]; exact hE,
    by rw [List.length_map, List.length_range, h0], fun i hi => ?_⟩
  rw [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range]
  exact ⟨h1 i hi, h2 i hi⟩

end CopyLayouts

/-! ### `ObjSetLastW`: the last pair of each list -/

namespace ObjSetLastW

/-- Input: the lists of pairs (`PairListListAt`; kept). -/
abbrev psc : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- Output: the array. -/
abbrev res : Fin 16 := 2
/-- Constant one. -/
abbrev one : Fin 16 := 3
/-- The number of lists. -/
abbrev n : Fin 16 := 4
/-- The loop counter. -/
abbrev k : Fin 16 := 5
/-- Address scratch. -/
abbrev t : Fin 16 := 6
/-- The current list. -/
abbrev bb : Fin 16 := 7
/-- Its length. -/
abbrev len : Fin 16 := 8
/-- Address scratch. -/
abbrev u : Fin 16 := 9
/-- The first word of the last pair. -/
abbrev c : Fin 16 := 10

/-- The list `k`: the first word of its last pair, twice. -/
def body : Code .standard 16 := ram[
  t ← psc + one; t ← t + k; bb ← *t; len ← *bb; u ← len + len; u ← bb + u; u ← u - one; c ← *u;
  t ← res + one; t ← t + k; t ← t + k; *t ← c; t ← t + one; *t ← c; k ← k + one ]

/-- All lists. -/
def loop : Code .standard 16 := .loop (.lt k n) body

/-- **The last pairs.** -/
def program : Code .standard 16 := ram[
  one ← #1; n ← *psc; res ← frontier; *res ← n; k ← #0; ⟪loop⟫;
  t ← res + one; t ← t + n; t ← t + n; frontier ← t ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 17 * n + 12

/-- The cells written. -/
def alloc (n : ℕ) : ℕ := 2 * n + 1

theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

theorem alloc_mono {n n' : ℕ} (h : n ≤ n') : alloc n ≤ alloc n' := by unfold alloc; omega

/-- The first word of the last pair of a nonempty list of pairs. -/
def lastFst (l : List (ℕ × ℕ)) : ℕ := (l.getLastD (0, 0)).1

/-- The invariant of the loop after `j` lists. -/
def LInv (z : Data 16) (L : List (List (ℕ × ℕ))) (F : ℕ) (j : ℕ) (y : Data 16) : Prop :=
  (∀ i (hi : i < j) (hiL : i < L.length),
      y.mem (F + 1 + 2 * i) = lastFst L[i] ∧ y.mem (F + 2 + 2 * i) = lastFst L[i]) ∧
    (∀ c, (c < F + 1 ∨ F + 1 + 2 * j ≤ c) → y.mem c = z.mem c) ∧
    ∀ r : Fin 16, r ≠ t → r ≠ bb → r ≠ len → r ≠ u → r ≠ c → r ≠ k → y.regs r = z.regs r

set_option maxHeartbeats 4000000 in
theorem last_step {w F P : ℕ} {L : List (List (ℕ × ℕ))} {z : Data 16}
    (hpsc : z.regs psc = P) (hres : z.regs res = F) (hone : z.regs one = 1)
    (hL : CoSet.PairListListAt w z.mem P L F) (hne : ∀ i (hi : i < L.length), L[i] ≠ [])
    (hfit : Fits w (F + alloc L.length)) (y : Data 16) (hy : LInv z L F (y.regs k) y)
    (hlt : y.regs k < L.length) :
    ∃ y', ExecWithin w body y y' 15 ∧ LInv z L F (y.regs k + 1) y' ∧
      y'.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hw, hrest, hregs⟩ := hy
  have ypsc : y.regs psc = P := by
    rw [hregs psc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpsc]
  have yres : y.regs res = F := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have yone : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  obtain ⟨hPF, -, hLk⟩ := hL
  obtain ⟨Bj, hBj⟩ : ∃ p, z.mem (P + 1 + j) = p := ⟨_, rfl⟩
  have hblk := hLk j hlt
  rw [hBj] at hblk
  obtain ⟨hBF, hlen, hpairs⟩ := hblk
  obtain ⟨len', hlen'⟩ : ∃ l, L[j].length = l := ⟨_, rfl⟩
  have hpos : 0 < len' := by
    rw [← hlen']; exact List.length_pos_iff.2 (hne j hlt)
  have hlast := (hpairs (len' - 1) (by omega)).1
  have e1 : y.mem (P + 1 + j) = Bj := by rw [hrest _ (Or.inl (by omega)), hBj]
  have e2 : y.mem Bj = len' := by rw [hrest _ (Or.inl (by omega)), hlen, hlen']
  have e3 : y.mem (Bj + (len' + len') - 1) = lastFst L[j] := by
    rw [hrest _ (Or.inl (by omega)), show Bj + (len' + len') - 1 = Bj + 1 + 2 * (len' - 1) by
      omega, hlast]
    unfold lastFst
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (hne j hlt), Option.getD_some,
      List.getLast_eq_getElem]
    simp only [hlen']
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (len' + len') := hfit.of_le (by omega)
  have f4 : Fits w (Bj + (len' + len')) := hfit.of_le (by omega)
  have f5 : Fits w (F + 1 + j + j + 1) := hfit.of_le (by unfold alloc; omega)
  have f6 : Fits w (j + 1) := hfit.of_le (by unfold alloc; omega)
  have f7 : Fits w (F + 1 + j + j) := hfit.of_le (by unfold alloc; omega)
  have f8 : Fits w (F + 1 + j) := hfit.of_le (by unfold alloc; omega)
  have f9 : Fits w (F + 1) := hfit.of_le (by unfold alloc; omega)
  unfold body
  wram_exec [ypsc, yres, yone, hj, e1, e2, e3]
  refine ⟨⟨fun i hi hiL => ?_, fun c hc => ?_, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hne1 : F + 1 + 2 * i ≠ F + 1 + j + j := by omega
      have hne2 : F + 1 + 2 * i ≠ F + 1 + j + j + 1 := by omega
      have hne3 : F + 2 + 2 * i ≠ F + 1 + j + j := by omega
      have hne4 : F + 2 + 2 * i ≠ F + 1 + j + j + 1 := by omega
      wram_simp
      exact hw i hi hiL
    · rw [show F + 1 + 2 * i = F + 1 + i + i by omega,
        show F + 2 + 2 * i = F + 1 + i + i + 1 by omega]
      have hne : F + 1 + i + i ≠ F + 1 + i + i + 1 := by omega
      constructor <;> wram_simp
  · have hne1 : c ≠ F + 1 + j + j := by omega
    have hne2 : c ≠ F + 1 + j + j + 1 := by omega
    wram_simp
    exact hrest c (by omega)
  · wram_simp
    exact hregs r h₁ h₂ h₃ h₄ h₅ h₆

set_option maxHeartbeats 8000000 in
/-- **The last pairs on the word RAM.** With nonempty lists of word pairs `L` at `psc`
(`PairListListAt`, below the frontier `f`), the program writes at `f` the array
`[|L|, c₀, c₀, c₁, c₁, …]`, `cₖ` the first word of the last pair of `L[k]`, leaves `f` in `res` and
`f + alloc |L|` in `frontier`, within `time |L|` instructions; memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {L : List (List (ℕ × ℕ))} {f : ℕ}
    (hf : x.regs frontier = f) (hL : CoSet.PairListListAt w x.mem (x.regs psc) L f)
    (hne : ∀ i (hi : i < L.length), L[i] ≠ []) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs res = f ∧
      y.regs frontier = f + alloc L.length ∧ y.mem f = L.length ∧
      (∀ i (hi : i < L.length),
        y.mem (f + 1 + 2 * i) = lastFst L[i] ∧ y.mem (f + 2 + 2 * i) = lastFst L[i]) ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs psc = p := ⟨_, rfl⟩
  rw [hP] at hL
  have hn : x.mem P = L.length := hL.2.1
  have f1 : Fits w 1 := (objSet_fits_two hw).of_le (by omega)
  unfold program
  wram_exec [hf, hP, hn]
  refine WP.name fun z hz => ?_
  have zpsc : z.regs psc = P := by subst hz; wram_simp [hP]
  have zres : z.regs res = f := by subst hz; wram_simp [hf]
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have zk : z.regs k = 0 := by subst hz; wram_simp
  have zn : z.regs n = L.length := by subst hz; wram_simp [hP, hn]
  have zlow : ∀ c < f, z.mem c = x.mem c := fun c hc => by subst hz; wram_simp
  have zF : z.mem f = L.length := by subst hz; wram_simp [hP, hn]
  have hLz : CoSet.PairListListAt w z.mem P L f := hL.mono_mem zlow
  have hI₀ : LInv z L f (z.regs k) z := by
    rw [zk]
    exact ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨hyw, hyrest, hyregs⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := n) (N := L.length) (T := 15) (body := body) (LInv z L f)
    (fun y hy => by
      rw [hy.2.2 n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), zn])
    (fun y hy hlt => last_step zpsc zres zone hLz hne hfit y hy hlt) (by omega) hI₀
  rw [zk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  have yres : y.regs res = f := by
    rw [hyregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), zres]
  have yone : y.regs one = 1 := by
    rw [hyregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), zone]
  have yn : y.regs n = L.length := by
    rw [hyregs n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), zn]
  have f2 : Fits w (f + 1 + L.length + L.length) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (f + 1 + L.length) := hfit.of_le (by unfold alloc; omega)
  have f4 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  wram_exec [yres, yone, yn]
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun c hc => ?_⟩
  · unfold time; omega
  · wram_simp; exact yres
  · wram_simp; unfold alloc; omega
  · wram_simp; rw [hyrest f (Or.inl (by omega)), zF]
  · wram_simp; exact hyw i hi hi
  · wram_simp; rw [hyrest c (Or.inl (by omega)), zlow c hc]

/-- `ObjSetLastW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {L : List (List (ℕ × ℕ))} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hL : CoSet.PairListListAt w x.mem (x.regs (g psc)) L f)
    (hne : ∀ i (hi : i < L.length), L[i] ≠ []) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc L.length ∧ y.mem f = L.length ∧
      (∀ i (hi : i < L.length),
        y.mem (f + 1 + 2 * i) = lastFst L[i] ∧ y.mem (f + 2 + 2 * i) = lastFst L[i]) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hL hne hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ObjSetLastW

end ShortestVectorLIP.WordRAM.SW19W
