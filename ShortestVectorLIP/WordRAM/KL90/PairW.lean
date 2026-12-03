import ShortestVectorLIP.WordRAM.Groups.Perm
import ShortestVectorLIP.Algorithm.KL90.NormalClosure

/-!
# [KL90] toolkit on the word RAM (stage W1): pair permutations, restrictions, conjugates

Word-RAM (Level W) refinements of the permutation-level functions of the Level-F toolkit
`Algorithm/KL90/Basic.lean` and `Algorithm/KL90/NormalClosure.lean` that need no membership oracle:
pair permutations and the pair group of an action given on generators (Luk87, Lemma 1.1(8)), the
restrictions of pair permutations to their blocks, the lists of conjugates and of commutators that
the normal-closure algorithm folds in (Luk93, (3.11)–(3.12)), and the triviality test. Every program
computes its Level-F value exactly (same lists, same order). No result of the paper is proved here.

Conventions as in `WordRAM/Groups/Perm.lean`: permutations are `PermAt`, lists of permutations
`PermListAt` (entries may be shared); all programs follow the allocation discipline of
`docs/BIGNUM_BRIEF.md` (nothing below the initial frontier `f` is written, new data lie in
`[f, frontier)`), and have a main theorem `exec` and a form `exec_rename` on injectively renamed
registers.

## Programs

* `BlockW` (16 registers): the block-copy loop `out[i] = src[i] + off - sub` (`loop_exec`), and
  * `BlockW.restr`: the restriction `τ` of a permutation `σ` with `σ (o + i) = o + τ i` (for a pair
    permutation, `fstPerm` with `o = 0` and `sndPerm` with `o = n`: `restr_exec_fst`,
    `restr_exec_snd`); `restrTime k = 9 k + 12`, `alloc k = k + 1`;
  * `BlockW.pair`: `pairPerm n m g h`; `pairTime n m = 9 (n + m) + 25`, `alloc = n + m + 1`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- Raising the instruction bound. -/
private theorem ew_mono {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

/-! ### Values of pair permutations -/

/-- A pair permutation on the first block, in coordinates. -/
theorem val_pairPerm_lt {n m : ℕ} (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin m)) (i : ℕ)
    (hi : i < n) : (pairPerm n m g h ⟨i, by omega⟩ : ℕ) = g ⟨i, hi⟩ := by
  have e : (⟨i, by omega⟩ : Fin (n + m)) = Fin.castAdd m ⟨i, hi⟩ := rfl
  rw [e, pairPerm_castAdd]
  rfl

/-- A pair permutation on the second block, in coordinates. -/
theorem val_pairPerm_add {n m : ℕ} (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin m)) (j : ℕ)
    (hj : j < m) : (pairPerm n m g h ⟨n + j, by omega⟩ : ℕ) = n + h ⟨j, hj⟩ := by
  have e : (⟨n + j, by omega⟩ : Fin (n + m)) = Fin.natAdd n ⟨j, hj⟩ := rfl
  rw [e, pairPerm_natAdd]
  rfl

/-! ### Block copies -/

namespace BlockW

/-- Input: the address of the first permutation (preserved). -/
abbrev pa : Fin 16 := 0
/-- Input: the address of the second permutation (preserved). -/
abbrev pb : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of the result, the initial frontier. -/
abbrev res : Fin 16 := 3
/-- The degree of the first permutation. -/
abbrev nn : Fin 16 := 4
/-- The degree of the second permutation. -/
abbrev mm : Fin 16 := 5
/-- Loop index. -/
abbrev i : Fin 16 := 6
/-- The address of the first copied cell. -/
abbrev src : Fin 16 := 7
/-- The address of the first written cell. -/
abbrev dst : Fin 16 := 8
/-- Address scratch. -/
abbrev addr : Fin 16 := 9
/-- Value scratch. -/
abbrev t : Fin 16 := 10
/-- Constant one. -/
abbrev one : Fin 16 := 11
/-- The added offset. -/
abbrev off : Fin 16 := 12
/-- The subtracted offset (input `o` of `restr`; preserved there). -/
abbrev sub : Fin 16 := 13
/-- The number of copied cells (input `k` of `restr`; preserved there). -/
abbrev lim : Fin 16 := 14
/-- The degree of the pair permutation. -/
abbrev nm : Fin 16 := 15

/-- Copy one cell, shifted: `dst[i] ← src[i] + off - sub`. -/
def body : Code .standard 16 := ram[
  addr ← src + i; t ← *addr; t ← t + off; t ← t - sub; addr ← dst + i; *addr ← t; i ← i + one ]

/-- All cells below `lim`. -/
def loop : Code .standard 16 := .loop (.lt i lim) body

/-- The loop invariant after `j` cells. -/
private def Inv (Sb D Off Sub K : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.regs src = Sb ∧ y.regs dst = D ∧ y.regs off = Off ∧ y.regs sub = Sub ∧ y.regs one = 1 ∧
    y.regs lim = K ∧ (∀ k < j, y.mem (D + k) = m₀ (Sb + k) + Off - Sub) ∧
    ∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = m₀ a

private theorem body_step {w Sb D Off Sub K : ℕ} {m₀ : ℕ → ℕ} (hSD : Sb + K ≤ D)
    (hfD : Fits w (D + K)) (hval : ∀ k < K, Fits w (m₀ (Sb + k) + Off)) (y : Data 16)
    (hy : Inv Sb D Off Sub K m₀ (y.regs i) y) (hlt : y.regs i < K) :
    ∃ z, ExecWithin w body y z 7 ∧ Inv Sb D Off Sub K m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyd, hyo, hysub, hy1, hyl, hdone, hrest⟩ := hy
  have hread : y.mem (Sb + y.regs i) = m₀ (Sb + y.regs i) := hrest _ (by omega)
  have h1 : Fits w (Sb + y.regs i) := hfD.of_le (by omega)
  have h2 : Fits w (m₀ (Sb + y.regs i) + Off) := hval _ hlt
  have h3 : Fits w (D + y.regs i) := hfD.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfD.of_le (by omega)
  obtain ⟨hc', hr'⟩ :=
    prefix_write_step (e := fun k => m₀ (Sb + k) + Off - Sub) hdone hrest rfl
  unfold body
  wram_exec [hys, hyd, hyo, hysub, hy1, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys], by wram_simp [hyd], by wram_simp [hyo], by wram_simp [hysub],
    by wram_simp [hy1], by wram_simp [hyl], hc', hr'⟩

/-- **The block copy.** With `Sb` in `src`, `D` in `dst`, `K` in `lim`, `0` in `i`, the source
`[Sb, Sb + K)` below the destination `[D, D + K)`, the loop writes `src[k] + off - sub` at `D + k`
for `k < K` within `9 K + 2` instructions and changes no other cell. -/
theorem loop_exec {w : ℕ} (y : Data 16) {Sb D Off Sub K : ℕ} (hs : y.regs src = Sb)
    (hd : y.regs dst = D) (ho : y.regs off = Off) (hsub : y.regs sub = Sub) (h1 : y.regs one = 1)
    (hl : y.regs lim = K) (hi : y.regs i = 0) (hSD : Sb + K ≤ D) (hfD : Fits w (D + K))
    (hval : ∀ k < K, Fits w (y.mem (Sb + k) + Off)) :
    ∃ z, ExecWithin w loop y z (9 * K + 2) ∧
      (∀ k < K, z.mem (D + k) = y.mem (Sb + k) + Off - Sub) ∧
      (∀ a, ¬(D ≤ a ∧ a < D + K) → z.mem a = y.mem a) ∧ z.regs i = K := by
  have hP : Inv Sb D Off Sub K y.mem (y.regs i) y := by
    rw [hi]
    exact ⟨hs, hd, ho, hsub, h1, hl, fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, -, -, -, -, -, hdone, hrest⟩, hzi⟩ :=
    ExecWithin.loop_count (index := i) (limit := lim) (body := body)
      (Inv Sb D Off Sub K y.mem) (fun y hy => hy.2.2.2.2.2.1)
      (body_step hSD hfD hval) (by omega) hP
  exact ⟨z, ew_mono hz (by rw [hi]; omega), hdone, hrest, hzi⟩

/-- **Restriction to a block**: write `k` and the cells `σ (o + i) - o` for `i < k` at the
frontier. -/
def restr : Code .standard 16 := ram[
  one ← #1; res ← frontier; *res ← lim; src ← pa + one; src ← src + sub; dst ← res + one;
  off ← #0; i ← #0; ⟪loop⟫; frontier ← dst + lim ]

/-- The instruction bound of `restr` for `k` cells. -/
def restrTime (k : ℕ) : ℕ := 9 * k + 12

/-- **Restriction.** With `σ` (`PermAt`, degree `N`) at `pa` below the frontier `f`, `o` in `sub`,
`k` in `lim`, `o + k ≤ N`, and a permutation `τ` of `Fin k` with `σ (o + i) = o + τ i` (read in
memory), the program writes `τ` at `f` and advances the frontier to `f + k + 1`, within
`9 k + 12` instructions. Memory below `f` and the inputs are unchanged. -/
theorem restr_exec {w : ℕ} (x : Data 16) {N K o f : ℕ} {σ : Equiv.Perm (Fin N)}
    {τ : Equiv.Perm (Fin K)} (hf : x.regs frontier = f) (ho : x.regs sub = o)
    (hk : x.regs lim = K) (hσ : PermAt w x.mem (x.regs pa) σ f) (hoK : o + K ≤ N)
    (hτ : ∀ j : Fin K, x.mem (x.regs pa + 1 + o + j) = o + τ j) (hfit : Fits w (f + (K + 1))) :
    ∃ y, ExecWithin w restr x y (restrTime K) ∧ y.regs res = f ∧
      PermAt w y.mem f τ (y.regs frontier) ∧ y.regs frontier = f + (K + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs sub = o ∧
      y.regs lim = K := by
  obtain ⟨hA, -, -⟩ := hσ
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfa2 : Fits w (x.regs pa + 1 + o) := hfit.of_le (by omega)
  have hff : Fits w (f + 1) := hfit.of_le (by omega)
  unfold restr restrTime
  wram_exec [hf, ho, hk]
  refine WP.name fun y hy => ?_
  have ym : y.mem = Function.update x.mem f K := by subst hy; wram_simp
  have ys : y.regs src = x.regs pa + 1 + o := by subst hy; wram_simp
  have yd : y.regs dst = f + 1 := by subst hy; wram_simp
  have yo : y.regs off = 0 := by subst hy; wram_simp
  have ysub : y.regs sub = o := by subst hy; wram_simp [ho]
  have y1 : y.regs one = 1 := by subst hy; wram_simp
  have yl : y.regs lim = K := by subst hy; wram_simp [hk]
  have yi : y.regs i = 0 := by subst hy; wram_simp
  have ypa : y.regs pa = x.regs pa := by subst hy; wram_simp
  have yres : y.regs res = f := by subst hy; wram_simp [hf]
  have yread : ∀ k (hk : k < K), y.mem (x.regs pa + 1 + o + k) = o + τ ⟨k, hk⟩ := by
    intro k hk'
    rw [ym, Function.update_of_ne (by omega)]
    exact hτ ⟨k, hk'⟩
  obtain ⟨z, hz, hdone, hrest, -⟩ := loop_exec y ys yd yo ysub y1 yl yi (by omega)
    (hfit.of_le (by omega)) (fun k hk' => by
      rw [yread k hk']; exact hfit.of_le (by have := (τ ⟨k, hk'⟩).2; omega))
  have zd : z.regs dst = f + 1 := (hz.regs_eq (by decide)).trans yd
  have zl : z.regs lim = K := (hz.regs_eq (by decide)).trans yl
  have zres : z.regs res = f := (hz.regs_eq (by decide)).trans yres
  have zpa : z.regs pa = x.regs pa := (hz.regs_eq (by decide)).trans ypa
  have zsub : z.regs sub = o := (hz.regs_eq (by decide)).trans ysub
  refine WP.of_execWithin hz ?_
  wram_exec [zd, zl]
  refine ⟨by wram_simp [zres], ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp [zpa],
    by wram_simp [zsub], by wram_simp [zl]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun j => ?_⟩
    · rw [hrest f (by omega), ym, Function.update_self]
    · rw [hdone j j.2, yread j j.2, Nat.add_zero, Nat.add_sub_cancel_left]
  · show z.mem a = x.mem a
    rw [hrest a (by omega), ym, Function.update_of_ne (by omega)]

/-- **`fstPerm` of a pair permutation**: `restr` with `o = 0`, `k = n`. -/
theorem restr_exec_fst {w : ℕ} (x : Data 16) {n m f : ℕ} {g : Equiv.Perm (Fin n)}
    {h : Equiv.Perm (Fin m)} (hf : x.regs frontier = f) (ho : x.regs sub = 0)
    (hk : x.regs lim = n) (hσ : PermAt w x.mem (x.regs pa) (pairPerm n m g h) f)
    (hfit : Fits w (f + (n + 1))) :
    ∃ y, ExecWithin w restr x y (restrTime n) ∧ y.regs res = f ∧
      PermAt w y.mem f (fstPerm (pairPerm n m g h)) (y.regs frontier) ∧
      y.regs frontier = f + (n + 1) ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧
      y.regs sub = 0 ∧ y.regs lim = n := by
  rw [fstPerm_pairPerm]
  refine restr_exec x hf ho hk hσ (by omega) (fun j => ?_) hfit
  rw [Nat.add_zero, Nat.zero_add, hσ.2.2 ⟨j, by omega⟩]
  exact val_pairPerm_lt g h j j.2

/-- **`sndPerm` of a pair permutation**: `restr` with `o = n`, `k = m`. -/
theorem restr_exec_snd {w : ℕ} (x : Data 16) {n m f : ℕ} {g : Equiv.Perm (Fin n)}
    {h : Equiv.Perm (Fin m)} (hf : x.regs frontier = f) (ho : x.regs sub = n)
    (hk : x.regs lim = m) (hσ : PermAt w x.mem (x.regs pa) (pairPerm n m g h) f)
    (hfit : Fits w (f + (m + 1))) :
    ∃ y, ExecWithin w restr x y (restrTime m) ∧ y.regs res = f ∧
      PermAt w y.mem f (sndPerm (pairPerm n m g h)) (y.regs frontier) ∧
      y.regs frontier = f + (m + 1) ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧
      y.regs sub = n ∧ y.regs lim = m := by
  rw [sndPerm_pairPerm]
  refine restr_exec x hf ho hk hσ le_rfl (fun j => ?_) hfit
  rw [Nat.add_assoc, hσ.2.2 ⟨n + j, by omega⟩]
  exact val_pairPerm_add g h j j.2

/-- **Pair permutation**: write `n + m`, the entries of `g` and the entries of `h` shifted by `n`
at the frontier. -/
def pair : Code .standard 16 := ram[
  one ← #1; res ← frontier; nn ← *pa; mm ← *pb; nm ← nn + mm; *res ← nm; dst ← res + one;
  src ← pa + one; off ← #0; sub ← #0; lim ← nn; i ← #0; ⟪loop⟫;
  dst ← dst + nn; src ← pb + one; off ← nn; lim ← mm; i ← #0; ⟪loop⟫; frontier ← dst + mm ]

/-- The instruction bound of `pair` for degrees `n`, `m`. -/
def pairTime (n m : ℕ) : ℕ := 9 * (n + m) + 25

/-- **Pair permutation.** With `g` (degree `n`) at `pa` and `h` (degree `m`) at `pb` below the
frontier `f`, the program writes `pairPerm n m g h` at `f` and advances the frontier to
`f + n + m + 1`, within `9 (n + m) + 25` instructions. Memory below `f` and `pa`, `pb` are
unchanged. -/
theorem pair_exec {w : ℕ} (x : Data 16) {n m f : ℕ} {g : Equiv.Perm (Fin n)}
    {h : Equiv.Perm (Fin m)} (hf : x.regs frontier = f) (hg : PermAt w x.mem (x.regs pa) g f)
    (hh : PermAt w x.mem (x.regs pb) h f) (hfit : Fits w (f + (n + m + 1))) :
    ∃ y, ExecWithin w pair x y (pairTime n m) ∧ y.regs res = f ∧
      PermAt w y.mem f (pairPerm n m g h) (y.regs frontier) ∧
      y.regs frontier = f + (n + m + 1) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨hA, hAn, hAg⟩ := hg
  obtain ⟨hB, hBm, hBh⟩ := hh
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfb : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
  have hff : Fits w (f + 1) := hfit.of_le (by omega)
  have hnm : Fits w (n + m) := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have hfnm : Fits w (f + 1 + n + m) := hfit.of_le (by omega)
  unfold pair pairTime
  wram_exec [hf, hAn, hBm]
  refine WP.name fun y hy => ?_
  have ym : y.mem = Function.update x.mem f (n + m) := by subst hy; wram_simp
  have ys : y.regs src = x.regs pa + 1 := by subst hy; wram_simp
  have yd : y.regs dst = f + 1 := by subst hy; wram_simp
  have yo : y.regs off = 0 := by subst hy; wram_simp
  have ysub : y.regs sub = 0 := by subst hy; wram_simp
  have y1 : y.regs one = 1 := by subst hy; wram_simp
  have yl : y.regs lim = n := by subst hy; wram_simp [hAn]
  have yi : y.regs i = 0 := by subst hy; wram_simp
  have ynn : y.regs nn = n := by subst hy; wram_simp [hAn]
  have ymm : y.regs mm = m := by subst hy; wram_simp [hBm]
  have ypa : y.regs pa = x.regs pa := by subst hy; wram_simp
  have ypb : y.regs pb = x.regs pb := by subst hy; wram_simp
  have yres : y.regs res = f := by subst hy; wram_simp [hf]
  have yreadA : ∀ k (hk : k < n), y.mem (x.regs pa + 1 + k) = g ⟨k, hk⟩ := by
    intro k hk'
    rw [ym, Function.update_of_ne (by omega)]
    exact hAg ⟨k, hk'⟩
  obtain ⟨z, hz, hdone, hrest, -⟩ := loop_exec y ys yd yo ysub y1 yl yi (by omega)
    (hfit.of_le (by omega)) (fun k hk' => by
      rw [yreadA k hk']; exact hfit.of_le (by have := (g ⟨k, hk'⟩).2; omega))
  have zd : z.regs dst = f + 1 := (hz.regs_eq (by decide)).trans yd
  have z1 : z.regs one = 1 := (hz.regs_eq (by decide)).trans y1
  have zsub : z.regs sub = 0 := (hz.regs_eq (by decide)).trans ysub
  have znn : z.regs nn = n := (hz.regs_eq (by decide)).trans ynn
  have zmm : z.regs mm = m := (hz.regs_eq (by decide)).trans ymm
  have zpa : z.regs pa = x.regs pa := (hz.regs_eq (by decide)).trans ypa
  have zpb : z.regs pb = x.regs pb := (hz.regs_eq (by decide)).trans ypb
  have zres : z.regs res = f := (hz.regs_eq (by decide)).trans yres
  refine WP.of_execWithin hz ?_
  wram_exec [zd, znn, zpb, z1, zmm]
  refine WP.name fun y₂ hy₂ => ?_
  have y₂m : y₂.mem = z.mem := by subst hy₂; rfl
  have y₂s : y₂.regs src = x.regs pb + 1 := by subst hy₂; wram_simp [zpb]
  have y₂d : y₂.regs dst = f + 1 + n := by subst hy₂; wram_simp [zd, znn]
  have y₂o : y₂.regs off = n := by subst hy₂; wram_simp [znn]
  have y₂sub : y₂.regs sub = 0 := by subst hy₂; wram_simp [zsub]
  have y₂1 : y₂.regs one = 1 := by subst hy₂; wram_simp [z1]
  have y₂l : y₂.regs lim = m := by subst hy₂; wram_simp [zmm]
  have y₂i : y₂.regs i = 0 := by subst hy₂; wram_simp
  have y₂mm : y₂.regs mm = m := by subst hy₂; wram_simp [zmm]
  have y₂pa : y₂.regs pa = x.regs pa := by subst hy₂; wram_simp [zpa]
  have y₂pb : y₂.regs pb = x.regs pb := by subst hy₂; wram_simp [zpb]
  have y₂res : y₂.regs res = f := by subst hy₂; wram_simp [zres]
  have yreadB : ∀ k (hk : k < m), y₂.mem (x.regs pb + 1 + k) = h ⟨k, hk⟩ := by
    intro k hk'
    rw [y₂m, hrest _ (by omega), ym, Function.update_of_ne (by omega)]
    exact hBh ⟨k, hk'⟩
  obtain ⟨z₂, hz₂, hdone₂, hrest₂, -⟩ := loop_exec y₂ y₂s y₂d y₂o y₂sub y₂1 y₂l y₂i (by omega)
    (hfit.of_le (by omega)) (fun k hk' => by
      rw [yreadB k hk']; exact hfit.of_le (by have := (h ⟨k, hk'⟩).2; omega))
  have z₂d : z₂.regs dst = f + 1 + n := (hz₂.regs_eq (by decide)).trans y₂d
  have z₂mm : z₂.regs mm = m := (hz₂.regs_eq (by decide)).trans y₂mm
  have z₂pa : z₂.regs pa = x.regs pa := (hz₂.regs_eq (by decide)).trans y₂pa
  have z₂pb : z₂.regs pb = x.regs pb := (hz₂.regs_eq (by decide)).trans y₂pb
  have z₂res : z₂.regs res = f := (hz₂.regs_eq (by decide)).trans y₂res
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂d, z₂mm]
  refine ⟨by wram_simp [z₂res], ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp [z₂pa],
    by wram_simp [z₂pb]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun j => ?_⟩
    · rw [hrest₂ f (by omega), y₂m, hrest f (by omega), ym, Function.update_self]
    · by_cases hj : (j : ℕ) < n
      · rw [hrest₂ _ (by omega), y₂m, hdone j hj, yreadA j hj, Nat.add_zero, Nat.sub_zero]
        exact (val_pairPerm_lt g h j hj).symm
      · have e := hdone₂ (j - n) (by omega)
        rw [show f + 1 + n + (j - n) = f + 1 + j by omega, yreadB _ (by omega),
          Nat.sub_zero] at e
        rw [e]
        have ej : j = (⟨n + (j - n), by omega⟩ : Fin (n + m)) := Fin.ext (by simp; omega)
        have e2 := val_pairPerm_add g h (j - n) (by omega)
        rw [← ej] at e2
        rw [e2, Nat.add_comm]
  · show z₂.mem a = x.mem a
    rw [hrest₂ a (by omega), y₂m, hrest a (by omega), ym, Function.update_of_ne (by omega)]

/-- **Restriction on renamed registers.** -/
theorem restr_exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {N K o f : ℕ} {σ : Equiv.Perm (Fin N)} {τ : Equiv.Perm (Fin K)}
    (hf : x.regs (gr frontier) = f) (ho : x.regs (gr sub) = o) (hk : x.regs (gr lim) = K)
    (hσ : PermAt w x.mem (x.regs (gr pa)) σ f) (hoK : o + K ≤ N)
    (hτ : ∀ j : Fin K, x.mem (x.regs (gr pa) + 1 + o + j) = o + τ j)
    (hfit : Fits w (f + (K + 1))) :
    ∃ y, ExecWithin w (restr.rename gr) x y (restrTime K) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f τ (y.regs (gr frontier)) ∧ y.regs (gr frontier) = f + (K + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr sub) = o ∧
      y.regs (gr lim) = K ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (restr_exec (x.comap gr) hf ho hk hσ hoK hτ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- **Pair permutation on renamed registers.** -/
theorem pair_exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n m f : ℕ} {g : Equiv.Perm (Fin n)} {h : Equiv.Perm (Fin m)}
    (hf : x.regs (gr frontier) = f) (hg : PermAt w x.mem (x.regs (gr pa)) g f)
    (hh : PermAt w x.mem (x.regs (gr pb)) h f) (hfit : Fits w (f + (n + m + 1))) :
    ∃ y, ExecWithin w (pair.rename gr) x y (pairTime n m) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f (pairPerm n m g h) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) = f + (n + m + 1) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr pb) = x.regs (gr pb) ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (pair_exec (x.comap gr) hf hg hh hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end BlockW

/-! ### Building a list of permutations entry by entry -/

namespace BuildW

variable {r : ℕ}

/-- One entry: the step (which leaves the address of the new entry in `out`), then the pointer
stored at `res + 1 + kk`. -/
def body (step : Code .standard r) (res kk t one out : Fin r) : Code .standard r := ram[
  ⟪step⟫; t ← res + one; t ← t + kk; *t ← out; kk ← kk + one ]

/-- All entries below `len`. -/
def loop (step : Code .standard r) (res kk t one out len : Fin r) : Code .standard r :=
  .loop (.lt kk len) (body step res kk t one out)

/-- The invariant of the list builder after `j` entries: the kept registers as at the start, the
header `L` at `f`, the pointer cells `f + 1 + k` (`k < j`) pointing above the pointer array to the
entries `F k`. -/
structure Inv (keep : Fin r → Prop) (kk frontier : Fin r) (x : Data r) {N : ℕ}
    (F : ℕ → Equiv.Perm (Fin N)) (w f L A j : ℕ) (y : Data r) : Prop where
  keep_eq : ∀ q, keep q → y.regs q = x.regs q
  kk_eq : y.regs kk = j
  j_le : j ≤ L
  fr_lo : f + 1 + L ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + 1 + L + j * A
  mem_lt : ∀ a < f, y.mem a = x.mem a
  hdr : y.mem f = L
  ptr_lo : ∀ k < j, f + 1 + L ≤ y.mem (f + 1 + k)
  ptr : ∀ k < j, PermAt w y.mem (y.mem (f + 1 + k)) (F k) (y.regs frontier)

/-- The specification of a step at entry `j`: kept registers and `kk` unchanged, the entry `F j`
at the address in `out`, at least the old frontier, at most `A` new cells, memory below the old
frontier unchanged. -/
def StepSpec (step : Code .standard r) (keep : Fin r → Prop) (kk frontier out : Fin r) {N : ℕ}
    (F : ℕ → Equiv.Perm (Fin N)) (w T A j : ℕ) (y : Data r) : Prop :=
  ∃ z, ExecWithin w step y z T ∧ (∀ q, keep q → z.regs q = y.regs q) ∧ z.regs kk = j ∧
    y.regs frontier ≤ z.regs out ∧ PermAt w z.mem (z.regs out) (F j) (z.regs frontier) ∧
    z.regs frontier ≤ y.regs frontier + A ∧ (∀ a < y.regs frontier, z.mem a = y.mem a)

/-- One entry of the builder. -/
theorem body_step {step : Code .standard r} {res kk t one out frontier : Fin r}
    {keep : Fin r → Prop} (x : Data r) {N : ℕ} {F : ℕ → Equiv.Perm (Fin N)} {w f L A T : ℕ}
    (hres : keep res) (hone : keep one) (hkt : ∀ q, keep q → q ≠ t)
    (hkk : ∀ q, keep q → q ≠ kk) (d2 : t ≠ frontier) (d3 : kk ≠ frontier)
    (d4 : out ≠ t) (d5 : kk ≠ t) (d7 : one ≠ t)
    (hxres : x.regs res = f) (hxone : x.regs one = 1)
    (hfit : Fits w (f + 1 + L + L * A))
    (hstep : ∀ j y, Inv keep kk frontier x F w f L A j y → j < L →
      StepSpec step keep kk frontier out F w T A j y)
    (y : Data r) (hy : Inv keep kk frontier x F w f L A (y.regs kk) y) (hlt : y.regs kk < L) :
    ∃ z, ExecWithin w (body step res kk t one out) y z (T + 4) ∧
      Inv keep kk frontier x F w f L A (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨z, hz, hzk, hzkk, hzo, hzF, hzfr, hzm⟩ := hstep j y hy hlt
  have yres : y.regs res = f := (hy.keep_eq res hres).trans hxres
  have yone : y.regs one = 1 := (hy.keep_eq one hone).trans hxone
  have zres : z.regs res = f := (hzk res hres).trans yres
  have zone : z.regs one = 1 := (hzk one hone).trans yone
  have hjA : (j + 1) * A ≤ L * A := Nat.mul_le_mul_right _ hlt
  have hfr := hy.fr_lo
  have hfr2 := hy.fr_hi
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hz ?_)
  wram_exec [zres, zone, hzkk]
  refine ⟨?_, by wram_simp⟩
  have hexp : (j + 1) * A = j * A + A := by ring
  have hzF1 := hzF.1
  refine ⟨fun q hq => ?_, by wram_simp, by omega, ?_, ?_, fun a ha => ?_, ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · have e1 := hkt q hq
    have e2 := hkk q hq
    wram_simp
    exact (hzk q hq).trans (hy.keep_eq q hq)
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hzm a (by omega)]
    exact hy.mem_lt a ha
  · wram_simp
    rw [hzm f (by omega)]
    exact hy.hdr
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · wram_simp
      rw [hzm _ (by omega)]
      exact hy.ptr_lo k hk
    · wram_simp
      omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have hp := hy.ptr k hk
      have hplo := hy.ptr_lo k hk
      wram_simp
      rw [hzm _ (by omega)]
      refine ((hp.mono_mem hzm).frame fun a ha _ => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega)]
    · wram_simp
      refine hzF.frame fun a ha _ => ?_
      rw [Function.update_of_ne (by omega)]

/-- **The list builder.** From data `x` with `f` in `res`, `1` in `one`, `L` in `len`, `0` in `kk`,
the header `L` at `f` and the frontier at `f + 1 + L`, and a step that writes the entry `F j`
(`StepSpec`, at most `A` cells, `T` instructions), the loop leaves the pointers to `F 0, …, F (L - 1)`
at `f + 1, …, f + L` (`Inv` at `L`) within `L (T + 6) + 2` instructions. -/
theorem loop_exec {step : Code .standard r} {res kk t one out len frontier : Fin r}
    {keep : Fin r → Prop} (x : Data r) {N : ℕ} {F : ℕ → Equiv.Perm (Fin N)} {w f L A T : ℕ}
    (hres : keep res) (hone : keep one) (hlen : keep len) (hkt : ∀ q, keep q → q ≠ t)
    (hkk : ∀ q, keep q → q ≠ kk) (d2 : t ≠ frontier) (d3 : kk ≠ frontier)
    (d4 : out ≠ t) (d5 : kk ≠ t) (d7 : one ≠ t)
    (hxres : x.regs res = f) (hxone : x.regs one = 1) (hxlen : x.regs len = L)
    (hxkk : x.regs kk = 0) (hxfr : x.regs frontier = f + 1 + L) (hxhdr : x.mem f = L)
    (hfit : Fits w (f + 1 + L + L * A))
    (hstep : ∀ j y, Inv keep kk frontier x F w f L A j y → j < L →
      StepSpec step keep kk frontier out F w T A j y) :
    ∃ z, ExecWithin w (loop step res kk t one out len) x z (L * (T + 6) + 2) ∧
      Inv keep kk frontier x F w f L A L z := by
  have h0 : Inv keep kk frontier x F w f L A (x.regs kk) x := by
    rw [hxkk]
    exact ⟨fun q _ => rfl, hxkk, Nat.zero_le _, by omega, by omega, fun a _ => rfl, hxhdr,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  obtain ⟨z, hz, hI, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body step res kk t one out)
      (Inv keep kk frontier x F w f L A) (fun y hy => (hy.keep_eq len hlen).trans hxlen)
      (body_step x hres hone hkt hkk d2 d3 d4 d5 d7 hxres hxone hfit hstep) (by omega) h0
  exact ⟨z, ew_mono hz (by rw [hxkk, Nat.sub_zero]), hI⟩

/-- The builder's result as a list of permutations. -/
theorem Inv.permListAt {keep : Fin r → Prop} {kk frontier : Fin r} {x y : Data r} {N : ℕ}
    {F : ℕ → Equiv.Perm (Fin N)} {w f L A : ℕ} (h : Inv keep kk frontier x F w f L A L y)
    {l : List (Equiv.Perm (Fin N))} (hl : l.length = L)
    (hF : ∀ k (hk : k < l.length), l[k] = F k) : PermListAt w y.mem f l (y.regs frontier) :=
  ⟨by have := h.fr_lo; omega, by rw [h.hdr, hl], fun k hk => by
    rw [hF k hk]; exact h.ptr k (by omega)⟩

end BuildW

/-! ### The pair group -/

namespace PairGensW

/-- Input: the generators `S` (`PermListAt`, degree `n`; preserved). -/
abbrev pS : Fin 32 := 0
/-- Input: the images `T` (`PermListAt`, degree `m`; preserved). -/
abbrev pT : Fin 32 := 1
/-- The frontier. -/
abbrev frontier : Fin 32 := 2
/-- Output: the address of `pairGens S T`, the initial frontier. -/
abbrev res : Fin 32 := 3
/-- The length `min |S| |T|`. -/
abbrev len : Fin 32 := 4
/-- Loop index. -/
abbrev kk : Fin 32 := 5
/-- Scratch of the builder. -/
abbrev t : Fin 32 := 6
/-- Scratch. -/
abbrev u : Fin 32 := 7
/-- Constant one. -/
abbrev one : Fin 32 := 8
/-- The address of the new entry. -/
abbrev out : Fin 32 := 9
/-- The length of `S`. -/
abbrev la : Fin 32 := 10
/-- The length of `T`. -/
abbrev lb : Fin 32 := 11

/-- The bank of `BlockW`: register `j` is register `16 + j`. -/
def bank (j : Fin 16) : Fin 32 := ⟨16 + j.val, by omega⟩

theorem bank_injective : bank.Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

theorem bank_ne (j : Fin 16) (i : Fin 32) (hi : i.val < 16) : bank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- Bank register `BlockW.pa`. -/
abbrev bPa : Fin 32 := 16
/-- Bank register `BlockW.pb`. -/
abbrev bPb : Fin 32 := 17
/-- Bank register `BlockW.frontier`. -/
abbrev bFr : Fin 32 := 18
/-- Bank register `BlockW.res`. -/
abbrev bRes : Fin 32 := 19

/-- `len ← min la lb`. -/
def minCode : Code .standard 32 := ram[ len ← la; if lb < la then [ len ← lb ] else [ len ← len ] ]

theorem minCode_exec {w : ℕ} (y : Data 32) :
    ∃ z, ExecWithin w minCode y z 4 ∧ z.regs len = min (y.regs la) (y.regs lb) ∧
      z.mem = y.mem ∧ ∀ q, q ≠ len → z.regs q = y.regs q := by
  unfold minCode
  wram_exec
  · refine ⟨?_, by wram_simp, fun q hq => by wram_simp⟩
    wram_simp
    omega
  · refine ⟨?_, by wram_simp, fun q hq => by wram_simp⟩
    wram_simp
    omega

/-- One entry: the pair permutation of `S[kk]` and `T[kk]`. -/
def step : Code .standard 32 := ram[
  u ← pS + one; u ← u + kk; u ← *u; bPa ← u; u ← pT + one; u ← u + kk; u ← *u; bPb ← u;
  bFr ← frontier; ⟪BlockW.pair.rename bank⟫; out ← bRes; frontier ← bFr ]

/-- **The pair group** `pairGens S T = zipWith (pairPerm n m) S T`. -/
def program : Code .standard 32 := ram[
  one ← #1; res ← frontier; la ← *pS; lb ← *pT; ⟪minCode⟫; *res ← len; t ← res + one;
  frontier ← t + len; kk ← #0; ⟪BuildW.loop step res kk t one out len⟫ ]

/-- The instruction bound of one entry. -/
def stepTime (n m : ℕ) : ℕ := BlockW.pairTime n m + 11

/-- The instruction bound for degrees `n`, `m` and `L = min |S| |T|` entries. -/
def time (n m L : ℕ) : ℕ := L * (stepTime n m + 6) + 14

/-- The cells allocated. -/
def alloc (n m L : ℕ) : ℕ := 1 + L + L * (n + m + 1)

/-- The kept registers of the builder. -/
def keep (q : Fin 32) : Prop := q = pS ∨ q = pT ∨ q = res ∨ q = len ∨ q = one

theorem keep_res : keep res := Or.inr (Or.inr (Or.inl rfl))
theorem keep_len : keep len := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem keep_one : keep one := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
theorem keep_ne_t : ∀ q, keep q → q ≠ t := by
  rintro q (rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_ne_kk : ∀ q, keep q → q ≠ kk := by
  rintro q (rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_lt : ∀ q, keep q → q.val < 16 := by
  rintro q (rfl | rfl | rfl | rfl | rfl) <;> decide

/-- **One entry**: the pair permutation of `S[j]` and `T[j]` at the frontier. -/
theorem step_spec {w : ℕ} (x : Data 32) {n m f L : ℕ} {S : List (Equiv.Perm (Fin n))}
    {T : List (Equiv.Perm (Fin m))} (hS : PermListAt w x.mem (x.regs pS) S f)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hone : x.regs one = 1)
    (hL : L = min S.length T.length) (hfit : Fits w (f + 1 + L + L * (n + m + 1)))
    (j : ℕ) (y : Data 32)
    (hy : BuildW.Inv keep kk frontier x (fun k => pairPerm n m (S.getD k 1) (T.getD k 1)) w f L
      (n + m + 1) j y)
    (hj : j < L) :
    BuildW.StepSpec step keep kk frontier out (fun k => pairPerm n m (S.getD k 1) (T.getD k 1))
      w (stepTime n m) (n + m + 1) j y := by
  have hjS : j < S.length := by omega
  have hjT : j < T.length := by omega
  have ypS : y.regs pS = x.regs pS := hy.keep_eq pS (Or.inl rfl)
  have ypT : y.regs pT = x.regs pT := hy.keep_eq pT (Or.inr (Or.inl rfl))
  have yone : y.regs one = 1 := (hy.keep_eq one keep_one).trans hone
  have ykk : y.regs kk = j := hy.kk_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hFlo : f + 1 + L ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + 1 + L + j * (n + m + 1) := hF ▸ hy.fr_hi
  have hjA : (j + 1) * (n + m + 1) ≤ L * (n + m + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hSf := hS.1
  have hTf := hT.1
  have ePS : y.mem (x.regs pS + 1 + j) = x.mem (x.regs pS + 1 + j) := hy.mem_lt _ (by omega)
  have ePT : y.mem (x.regs pT + 1 + j) = x.mem (x.regs pT + 1 + j) := hy.mem_lt _ (by omega)
  have hPS : PermAt w y.mem (x.mem (x.regs pS + 1 + j)) S[j] F :=
    ((hS.2.2 j hjS).mono_mem hy.mem_lt).mono (by omega)
  have hPT : PermAt w y.mem (x.mem (x.regs pT + 1 + j)) T[j] F :=
    ((hT.2.2 j hjT).mono_mem hy.mem_lt).mono (by omega)
  have f1 : Fits w (x.regs pS + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (x.regs pT + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  have f4 : Fits w (x.regs pT + 1) := hfit.of_le (by omega)
  unfold step stepTime
  refine WP.exists_execWithin ?_
  wram_exec [ypS, ypT, yone, ykk, ePS, ePT, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (BlockW.pair_exec (y₁.comap bank) (f := F) (g := S[j]) (h := T[j])
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) S[j] F; subst hy₁; wram_simp; exact hPS)
      (by show PermAt w y₁.mem (y₁.regs bPb) T[j] F; subst hy₁; wram_simp; exact hPT)
      (hfit.of_le (by omega)))
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 32, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => bank_ne k q hq
  have y₂kk : y₂.regs kk = j := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [ykk]
  have hres₂' : y₂.regs bRes = F := hres₂
  have hfr₂' : y₂.regs bFr = F + (n + m + 1) := hfr₂
  wram_exec [hres₂', hfr₂']
  refine ⟨fun q hq => ?_, by wram_simp [y₂kk], by wram_simp [hF]; omega, ?_,
    by wram_simp [hF]; omega, fun a ha => ?_⟩
  · have e1 : q ≠ out := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have e2 : q ≠ frontier := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have e3 : q ≠ u := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
    have hql := keep_lt q hq
    wram_simp
    rw [k₂ q hql]
    have e4 : q ≠ bPa := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e5 : q ≠ bPb := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e6 : q ≠ bFr := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    subst hy₁
    wram_simp
  · wram_simp
    rw [List.getD_eq_getElem _ _ hjS, List.getD_eq_getElem _ _ hjT, ← hfr₂']
    exact hP₂
  · wram_simp
    rw [hmem₂ a (by rw [← hF]; exact ha), em₁]

/-- **The pair group.** With `S` (degree `n`) at `pS` and `T` (degree `m`) at `pT` below the
frontier `f` (`PermListAt`), the program writes `pairGens S T` (`PermListAt`, degree `n + m`) at `f`,
within `time n m L` instructions and `alloc n m L` cells, `L = min |S| |T|`. Memory below `f` and
`pS`, `pT` are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {n m f : ℕ} {S : List (Equiv.Perm (Fin n))}
    {T : List (Equiv.Perm (Fin m))} (hf : x.regs frontier = f)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + alloc n m (min S.length T.length))) :
    ∃ y, ExecWithin w program x y (time n m (min S.length T.length)) ∧ y.regs res = f ∧
      PermListAt w y.mem f (pairGens S T) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n m (min S.length T.length) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT := by
  obtain ⟨L, hL⟩ : ∃ L, min S.length T.length = L := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  unfold alloc at hfit ⊢
  have hSf := hS.1
  have hTf := hT.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + L) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hS.2.1, hT.2.1]
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨y₁, hm₁, hlen₁, hmem₁, hregs₁⟩ := minCode_exec (w := w) y₀
  have y₁len : y₁.regs len = L := by
    rw [hlen₁, ← hL]; subst hy₀; wram_simp [hS.2.1, hT.2.1]
  have y₁res : y₁.regs res = f := by rw [hregs₁ res (by decide)]; subst hy₀; wram_simp [hf]
  have y₁one : y₁.regs one = 1 := by rw [hregs₁ one (by decide)]; subst hy₀; wram_simp
  have y₁pS : y₁.regs pS = x.regs pS := by rw [hregs₁ pS (by decide)]; subst hy₀; wram_simp
  have y₁pT : y₁.regs pT = x.regs pT := by rw [hregs₁ pT (by decide)]; subst hy₀; wram_simp
  have y₁m : y₁.mem = x.mem := by rw [hmem₁]; subst hy₀; rfl
  refine WP.of_execWithin hm₁ ?_
  wram_exec [y₁len, y₁res, y₁one]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [y₁res]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [y₁one]
  have x₁len : x₁.regs len = L := by subst hx₁; wram_simp [y₁len]
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + 1 + L := by subst hx₁; wram_simp [y₁res, y₁one, y₁len]
  have x₁hdr : x₁.mem f = L := by subst hx₁; wram_simp [y₁res, y₁len]
  have x₁pS : x₁.regs pS = x.regs pS := by subst hx₁; wram_simp [y₁pS]
  have x₁pT : x₁.regs pT = x.regs pT := by subst hx₁; wram_simp [y₁pT]
  have x₁m : ∀ a < f, x₁.mem a = x.mem a := by
    intro a ha; subst hx₁; wram_simp [y₁res]; rw [y₁m]
  have hS₁ : PermListAt w x₁.mem (x₁.regs pS) S f := by rw [x₁pS]; exact hS.mono_mem x₁m
  have hT₁ : PermListAt w x₁.mem (x₁.regs pT) T f := by rw [x₁pT]; exact hT.mono_mem x₁m
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec x₁ (res := res) (kk := kk) (t := t) (one := one)
    (out := out) (len := len) (frontier := frontier) (keep := keep)
    (F := fun k => pairPerm n m (S.getD k 1) (T.getD k 1)) (A := n + m + 1)
    (T := stepTime n m) keep_res keep_one keep_len keep_ne_t keep_ne_kk (by decide) (by decide)
    (by decide) (by decide) (by decide) x₁res x₁one x₁len x₁kk x₁fr x₁hdr
    (hfit.of_le (by omega))
    (fun j y hy hj => step_spec x₁ hS₁ hT₁ x₁one hL.symm (hfit.of_le (by omega)) j y hy hj)
  have zres : z.regs res = f := (hI.keep_eq res keep_res).trans x₁res
  have zpS : z.regs pS = x.regs pS := (hI.keep_eq pS (Or.inl rfl)).trans x₁pS
  have zpT : z.regs pT = x.regs pT := (hI.keep_eq pT (Or.inr (Or.inl rfl))).trans x₁pT
  refine WP.of_execWithin hz ⟨by omega, zres, ?_, by have := hI.fr_hi; omega,
    fun a ha => (hI.mem_lt a ha).trans (x₁m a ha), zpS, zpT⟩
  refine hI.permListAt (by rw [pairGens, List.length_zipWith]; exact hL) fun k hk => ?_
  have hk' : k < min S.length T.length := by rw [pairGens, List.length_zipWith] at hk; exact hk
  simp only [pairGens, List.getElem_zipWith]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- **The pair group on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 32 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n m f : ℕ} {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))}
    (hf : x.regs (gr frontier) = f) (hS : PermListAt w x.mem (x.regs (gr pS)) S f)
    (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hfit : Fits w (f + alloc n m (min S.length T.length))) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n m (min S.length T.length)) ∧
      y.regs (gr res) = f ∧ PermListAt w y.mem f (pairGens S T) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc n m (min S.length T.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pT) = x.regs (gr pT) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hS hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PairGensW

/-! ### Restrictions of a list of pair permutations -/

namespace RestrListW

open PairGensW (bank bank_injective bank_ne)

/-- Input: the list `L` (`PermListAt`; preserved). -/
abbrev pL : Fin 32 := 0
/-- The frontier. -/
abbrev frontier : Fin 32 := 2
/-- Output: the address of the restrictions, the initial frontier. -/
abbrev res : Fin 32 := 3
/-- The length of `L`. -/
abbrev len : Fin 32 := 4
/-- Loop index. -/
abbrev kk : Fin 32 := 5
/-- Scratch of the builder. -/
abbrev t : Fin 32 := 6
/-- Scratch. -/
abbrev u : Fin 32 := 7
/-- Constant one. -/
abbrev one : Fin 32 := 8
/-- The address of the new entry. -/
abbrev out : Fin 32 := 9
/-- Input: the offset `o` of the block (preserved). -/
abbrev oo : Fin 32 := 10
/-- Input: the size `k` of the block (preserved). -/
abbrev kv : Fin 32 := 11
/-- Bank register `BlockW.pa`. -/
abbrev bPa : Fin 32 := 16
/-- Bank register `BlockW.frontier`. -/
abbrev bFr : Fin 32 := 18
/-- Bank register `BlockW.res`. -/
abbrev bRes : Fin 32 := 19
/-- Bank register `BlockW.sub`. -/
abbrev bSub : Fin 32 := 29
/-- Bank register `BlockW.lim`. -/
abbrev bLim : Fin 32 := 30

/-- One entry: the restriction of `L[kk]`. -/
def step : Code .standard 32 := ram[
  u ← pL + one; u ← u + kk; u ← *u; bPa ← u; bSub ← oo; bLim ← kv; bFr ← frontier;
  ⟪BlockW.restr.rename bank⟫; out ← bRes; frontier ← bFr ]

/-- **Restrictions** of the entries of `L` to the block `[o, o + k)`. -/
def program : Code .standard 32 := ram[
  one ← #1; res ← frontier; len ← *pL; *res ← len; t ← res + one; frontier ← t + len; kk ← #0;
  ⟪BuildW.loop step res kk t one out len⟫ ]

/-- The instruction bound of one entry. -/
def stepTime (k : ℕ) : ℕ := BlockW.restrTime k + 10

/-- The instruction bound for blocks of size `k` and `l` entries. -/
def time (k l : ℕ) : ℕ := l * (stepTime k + 6) + 10

/-- The cells allocated. -/
def alloc (k l : ℕ) : ℕ := 1 + l + l * (k + 1)

/-- The kept registers of the builder. -/
def keep (q : Fin 32) : Prop := q = pL ∨ q = oo ∨ q = kv ∨ q = res ∨ q = len ∨ q = one

theorem keep_res : keep res := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
theorem keep_len : keep len := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem keep_one : keep one := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
theorem keep_ne_t : ∀ q, keep q → q ≠ t := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_ne_kk : ∀ q, keep q → q ≠ kk := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_ne_out : ∀ q, keep q → q ≠ out := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_ne_frontier : ∀ q, keep q → q ≠ frontier := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_ne_u : ∀ q, keep q → q ≠ u := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
theorem keep_lt : ∀ q, keep q → q.val < 16 := by
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- **One entry**: the restriction of `L[j]`. -/
theorem step_spec {w : ℕ} (x : Data 32) {N K o f : ℕ} {L : List (Equiv.Perm (Fin N))}
    {ρ : Equiv.Perm (Fin N) → Equiv.Perm (Fin K)} (hL : PermListAt w x.mem (x.regs pL) L f)
    (hone : x.regs one = 1) (hoo : x.regs oo = o) (hkv : x.regs kv = K) (hoK : o + K ≤ N)
    (hρ : ∀ σ ∈ L, ∀ j : Fin K, (σ ⟨o + j, by omega⟩ : ℕ) = o + ρ σ j)
    (hfit : Fits w (f + 1 + L.length + L.length * (K + 1)))
    (j : ℕ) (y : Data 32)
    (hy : BuildW.Inv keep kk frontier x (fun k => ρ (L.getD k 1)) w f L.length (K + 1) j y)
    (hj : j < L.length) :
    BuildW.StepSpec step keep kk frontier out (fun k => ρ (L.getD k 1)) w (stepTime K) (K + 1)
      j y := by
  have ypL : y.regs pL = x.regs pL := hy.keep_eq pL (Or.inl rfl)
  have yoo : y.regs oo = o := (hy.keep_eq oo (Or.inr (Or.inl rfl))).trans hoo
  have ykv : y.regs kv = K := (hy.keep_eq kv (Or.inr (Or.inr (Or.inl rfl)))).trans hkv
  have yone : y.regs one = 1 := (hy.keep_eq one keep_one).trans hone
  have ykk : y.regs kk = j := hy.kk_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hFlo : f + 1 + L.length ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + 1 + L.length + j * (K + 1) := hF ▸ hy.fr_hi
  have hjA : (j + 1) * (K + 1) ≤ L.length * (K + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hLf := hL.1
  have eP : y.mem (x.regs pL + 1 + j) = x.mem (x.regs pL + 1 + j) := hy.mem_lt _ (by omega)
  have hP : PermAt w y.mem (x.mem (x.regs pL + 1 + j)) L[j] F :=
    ((hL.2.2 j hj).mono_mem hy.mem_lt).mono (by omega)
  have hval : ∀ i : Fin K, y.mem (x.mem (x.regs pL + 1 + j) + 1 + o + i) = o + ρ L[j] i := by
    intro i
    rw [Nat.add_assoc _ o, hP.2.2 ⟨o + i, by omega⟩]
    exact hρ _ (List.getElem_mem hj) i
  have f1 : Fits w (x.regs pL + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pL + 1) := hfit.of_le (by omega)
  unfold step stepTime
  refine WP.exists_execWithin ?_
  wram_exec [ypL, yone, ykk, eP, hF, yoo, ykv]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (BlockW.restr_exec (y₁.comap bank) (f := F) (o := o) (K := K) (σ := L[j])
      (τ := ρ L[j])
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show y₁.regs bSub = o; subst hy₁; wram_simp)
      (by show y₁.regs bLim = K; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) L[j] F; subst hy₁; wram_simp; exact hP)
      hoK
      (by
        show ∀ i : Fin K, y₁.mem (y₁.regs bPa + 1 + o + i) = o + ρ L[j] i
        subst hy₁; wram_simp; exact hval)
      (hfit.of_le (by omega)))
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 32, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => bank_ne k q hq
  have y₂kk : y₂.regs kk = j := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [ykk]
  have hres₂' : y₂.regs bRes = F := hres₂
  have hfr₂' : y₂.regs bFr = F + (K + 1) := hfr₂
  wram_exec [hres₂', hfr₂']
  refine ⟨fun q hq => ?_, by wram_simp [y₂kk], by wram_simp [hF]; omega, ?_,
    by wram_simp [hF]; omega, fun a ha => ?_⟩
  · have e1 := keep_ne_out q hq
    have e2 := keep_ne_frontier q hq
    have e3 := keep_ne_u q hq
    have hql := keep_lt q hq
    wram_simp
    rw [k₂ q hql]
    have e4 : q ≠ bPa := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e5 : q ≠ bSub := Fin.ne_of_val_ne (by show q.val ≠ 29; omega)
    have e6 : q ≠ bFr := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e7 : q ≠ bLim := Fin.ne_of_val_ne (by show q.val ≠ 30; omega)
    subst hy₁
    wram_simp
  · wram_simp
    rw [List.getD_eq_getElem _ _ hj, ← hfr₂']
    exact hP₂
  · wram_simp
    rw [hmem₂ a (by rw [← hF]; exact ha), em₁]

/-- **Restrictions of a list.** With `L` (`PermListAt`, degree `N`) at `pL` below the frontier
`f`, `o` in `oo`, `k` in `kv`, `o + k ≤ N`, and `ρ` with `σ (o + j) = o + ρ σ j` for the entries
`σ` of `L`, the program writes `L.map ρ` at `f`, within `time k |L|` instructions and
`alloc k |L|` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {N K o f : ℕ} {L : List (Equiv.Perm (Fin N))}
    {ρ : Equiv.Perm (Fin N) → Equiv.Perm (Fin K)} (hf : x.regs frontier = f)
    (hL : PermListAt w x.mem (x.regs pL) L f) (hoo : x.regs oo = o) (hkv : x.regs kv = K)
    (hoK : o + K ≤ N) (hρ : ∀ σ ∈ L, ∀ j : Fin K, (σ ⟨o + j, by omega⟩ : ℕ) = o + ρ σ j)
    (hfit : Fits w (f + alloc K L.length)) :
    ∃ y, ExecWithin w program x y (time K L.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (L.map ρ) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc K L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pL = x.regs pL ∧ y.regs oo = o ∧ y.regs kv = K := by
  unfold alloc at hfit ⊢
  have hLf := hL.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + L.length) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hL.2.1]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁len : x₁.regs len = L.length := by subst hx₁; wram_simp [hL.2.1]
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + 1 + L.length := by subst hx₁; wram_simp [hf, hL.2.1]
  have x₁hdr : x₁.mem f = L.length := by subst hx₁; wram_simp [hf, hL.2.1]
  have x₁pL : x₁.regs pL = x.regs pL := by subst hx₁; wram_simp
  have x₁oo : x₁.regs oo = o := by subst hx₁; wram_simp [hoo]
  have x₁kv : x₁.regs kv = K := by subst hx₁; wram_simp [hkv]
  have x₁m : ∀ a < f, x₁.mem a = x.mem a := by
    intro a ha; subst hx₁; wram_simp [hf]
  have hL₁ : PermListAt w x₁.mem (x₁.regs pL) L f := by rw [x₁pL]; exact hL.mono_mem x₁m
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec x₁ (res := res) (kk := kk) (t := t) (one := one)
    (out := out) (len := len) (frontier := frontier) (keep := keep)
    (F := fun k => ρ (L.getD k 1)) (A := K + 1)
    (T := stepTime K) keep_res keep_one keep_len keep_ne_t keep_ne_kk (by decide) (by decide)
    (by decide) (by decide) (by decide) x₁res x₁one x₁len x₁kk x₁fr x₁hdr
    (hfit.of_le (by omega))
    (fun j y hy hj => step_spec x₁ hL₁ x₁one x₁oo x₁kv hoK hρ (hfit.of_le (by omega)) j y hy hj)
  have zres : z.regs res = f := (hI.keep_eq res keep_res).trans x₁res
  have zpL : z.regs pL = x.regs pL := (hI.keep_eq pL (Or.inl rfl)).trans x₁pL
  have zoo : z.regs oo = o := (hI.keep_eq oo (Or.inr (Or.inl rfl))).trans x₁oo
  have zkv : z.regs kv = K := (hI.keep_eq kv (Or.inr (Or.inr (Or.inl rfl)))).trans x₁kv
  refine WP.of_execWithin hz ⟨by omega, zres, ?_, by have := hI.fr_hi; omega,
    fun a ha => (hI.mem_lt a ha).trans (x₁m a ha), zpL, zoo, zkv⟩
  refine hI.permListAt (List.length_map _) fun k hk => ?_
  rw [List.length_map] at hk
  rw [List.getElem_map, List.getD_eq_getElem _ _ hk]

/-- **`fstPerm` of a list of pair permutations** (`o = 0`, `k = n`). -/
theorem exec_fst {w : ℕ} (x : Data 32) {n m f : ℕ} {L : List (Equiv.Perm (Fin (n + m)))}
    (hf : x.regs frontier = f) (hL : PermListAt w x.mem (x.regs pL) L f) (hoo : x.regs oo = 0)
    (hkv : x.regs kv = n) (hpair : ∀ σ ∈ L, ∃ g h, σ = pairPerm n m g h)
    (hfit : Fits w (f + alloc n L.length)) :
    ∃ y, ExecWithin w program x y (time n L.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (L.map fstPerm) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pL = x.regs pL ∧ y.regs oo = 0 ∧ y.regs kv = n := by
  refine exec x hf hL hoo hkv (by omega) (fun σ hσ j => ?_) hfit
  obtain ⟨g, h, rfl⟩ := hpair σ hσ
  rw [fstPerm_pairPerm]
  exact (congrArg (fun i : Fin (n + m) => (pairPerm n m g h i : ℕ)) (Fin.ext (Nat.zero_add _))).trans
    ((val_pairPerm_lt g h j j.2).trans (Nat.zero_add _).symm)

/-- `exec_fst` on renamed registers. -/
theorem exec_fst_rename {r w : ℕ} (gr : Fin 32 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n m f : ℕ} {L : List (Equiv.Perm (Fin (n + m)))}
    (hf : x.regs (gr frontier) = f) (hL : PermListAt w x.mem (x.regs (gr pL)) L f)
    (hoo : x.regs (gr oo) = 0) (hkv : x.regs (gr kv) = n)
    (hpair : ∀ σ ∈ L, ∃ g h, σ = pairPerm n m g h) (hfit : Fits w (f + alloc n L.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n L.length) ∧ y.regs (gr res) = f ∧
      PermListAt w y.mem f (L.map fstPerm) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc n L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pL) = x.regs (gr pL) ∧ y.regs (gr oo) = 0 ∧ y.regs (gr kv) = n ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec_fst (x.comap gr) hf hL hoo hkv hpair hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RestrListW

/-! ### Tables of conjugates and commutators -/

section TableF

/-- The table of conjugates `x y x⁻¹` (`md = 0`) or of commutators `x y x⁻¹ y⁻¹` (`md ≠ 0`) of the
entries `x` of `X` and `y` of `L`, `x` major. -/
def tableF {n : ℕ} (md : ℕ) (X L : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  X.flatMap fun x => L.map fun y => if md = 0 then x * y * x⁻¹ else x * y * x⁻¹ * y⁻¹

/-- The conjugates of `NormalClosure.lean` are the table with `md = 0`. -/
theorem conjugates_eq_tableF {n : ℕ} (X L : List (Equiv.Perm (Fin n))) :
    conjugates X L = tableF 0 X L := by
  simp [conjugates, tableF]

/-- The commutators of `NormalClosure.lean` are the table of `X` with itself, `md = 1`. -/
theorem commGens_eq_tableF {n : ℕ} (X : List (Equiv.Perm (Fin n))) :
    commGens X = tableF 1 X X := by
  simp [commGens, tableF]

/-- The length of a product table. -/
theorem length_flatMap_map {α β γ : Type*} (X : List α) (L : List β) (G : α → β → γ) :
    (X.flatMap fun x => L.map (G x)).length = X.length * L.length := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The entries of a product table: entry `idx` is `G X[idx / |L|] L[idx % |L|]`. -/
theorem getElem_flatMap_map {α β γ : Type*} (X : List α) (L : List β) (G : α → β → γ) (idx : ℕ)
    (h : idx < (X.flatMap fun x => L.map (G x)).length) (hL : 0 < L.length)
    (hX : idx / L.length < X.length) :
    (X.flatMap fun x => L.map (G x))[idx] =
      G X[idx / L.length] (L[idx % L.length]'(Nat.mod_lt _ hL)) := by
  induction X generalizing idx with
  | nil => simp at hX
  | cons x X ih =>
    simp only [List.flatMap_cons]
    by_cases hi : idx < L.length
    · rw [List.getElem_append_left (by rw [List.length_map]; exact hi), List.getElem_map]
      have e1 : idx / L.length = 0 := Nat.div_eq_of_lt hi
      have e2 : idx % L.length = idx := Nat.mod_eq_of_lt hi
      simp only [e1, e2, List.getElem_cons_zero]
    · have hle : L.length ≤ idx := Nat.le_of_not_lt hi
      rw [List.getElem_append_right (by rw [List.length_map]; exact hle)]
      have e1 : idx / L.length = (idx - L.length) / L.length + 1 := Nat.div_eq_sub_div hL hle
      have e2 : idx % L.length = (idx - L.length) % L.length := Nat.mod_eq_sub_mod hle
      have hX' : (idx - L.length) / L.length < X.length := by
        rw [e1, List.length_cons] at hX; omega
      have h' : idx - L.length < (X.flatMap fun x => L.map (G x)).length := by
        rw [length_flatMap_map]
        rw [length_flatMap_map, List.length_cons] at h
        rw [Nat.succ_mul] at h
        omega
      simp only [List.length_map]
      rw [ih (idx - L.length) h' hX']
      simp only [e1, e2, List.getElem_cons_succ]

/-- The length of the table. -/
theorem length_tableF {n : ℕ} (md : ℕ) (X L : List (Equiv.Perm (Fin n))) :
    (tableF md X L).length = X.length * L.length :=
  length_flatMap_map X L _

/-- The entries of the table. -/
theorem getElem_tableF {n : ℕ} (md : ℕ) (X L : List (Equiv.Perm (Fin n))) (idx : ℕ)
    (h : idx < (tableF md X L).length) (hL : 0 < L.length) (hX : idx / L.length < X.length) :
    (tableF md X L)[idx] = if md = 0 then
      X[idx / L.length] * L[idx % L.length]'(Nat.mod_lt _ hL) * (X[idx / L.length])⁻¹
    else X[idx / L.length] * L[idx % L.length]'(Nat.mod_lt _ hL) * (X[idx / L.length])⁻¹ *
      (L[idx % L.length]'(Nat.mod_lt _ hL))⁻¹ :=
  getElem_flatMap_map X L (fun x y => if md = 0 then x * y * x⁻¹ else x * y * x⁻¹ * y⁻¹) idx h hL hX

end TableF

namespace TableW

/-- Input: the list `X` (`PermListAt`; preserved). -/
abbrev pX : Fin 32 := 0
/-- Input: the list `L` (`PermListAt`; preserved). -/
abbrev pL : Fin 32 := 1
/-- The frontier. -/
abbrev frontier : Fin 32 := 2
/-- Output: the address of the table, the initial frontier. -/
abbrev res : Fin 32 := 3
/-- The length `|X| |L|`. -/
abbrev len : Fin 32 := 4
/-- Loop index. -/
abbrev kk : Fin 32 := 5
/-- Scratch of the builder. -/
abbrev t : Fin 32 := 6
/-- The address of `x`. -/
abbrev u : Fin 32 := 7
/-- Constant one. -/
abbrev one : Fin 32 := 8
/-- The address of the new entry (scratch before). -/
abbrev out : Fin 32 := 9
/-- Input: the mode, `0` for conjugates (preserved). -/
abbrev md : Fin 32 := 10
/-- The length of `L`. -/
abbrev nl : Fin 32 := 11
/-- The address of `y`. -/
abbrev v : Fin 32 := 12
/-- The address of `x⁻¹` or `y⁻¹` (scratch before). -/
abbrev xi : Fin 32 := 13
/-- Constant zero. -/
abbrev zero : Fin 32 := 14
/-- The length of `X`. -/
abbrev lx : Fin 32 := 15
/-- Bank register `PermMul.pa`. -/
abbrev bPa : Fin 32 := 16
/-- Bank register `PermMul.pb`. -/
abbrev bPb : Fin 32 := 17
/-- Bank register `PermMul.frontier`. -/
abbrev bFr : Fin 32 := 18
/-- Bank register `PermMul.res`. -/
abbrev bRes : Fin 32 := 19

/-- The bank of `PermMul`, `PermInv`: register `j` is register `16 + j`. -/
def bank (j : Fin 12) : Fin 32 := ⟨16 + j.val, by omega⟩

theorem bank_injective : bank.Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

theorem bank_ne (j : Fin 12) (i : Fin 32) (hi : i.val < 16) : bank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- For the commutator mode, multiply by `y⁻¹`. -/
def tail : Code .standard 32 := ram[
  if md = zero then [ out ← out ] else [
    bPa ← v; ⟪PermInv.program.rename bank⟫; xi ← bRes; bPa ← out; bPb ← xi;
    ⟪PermMul.program.rename bank⟫; out ← bRes ] ]

/-- **The tail**: in mode `0` nothing, otherwise the product with `τ⁻¹` at a fresh address. -/
theorem tail_exec {w : ℕ} (y : Data 32) {n F₀ F M : ℕ} {c τ : Equiv.Perm (Fin n)}
    (hmd : y.regs md = M) (hzero : y.regs zero = 0) (hbF : y.regs bFr = F)
    (hcP : PermAt w y.mem (y.regs out) c F) (hτ : PermAt w y.mem (y.regs v) τ F)
    (hF₀ : F₀ ≤ y.regs out) (hF₀F : F₀ ≤ F) (hfit : Fits w (F + 2 * (n + 1))) :
    ∃ z, ExecWithin w tail y z (PermInv.time n + PermMul.time n + 10) ∧
      PermAt w z.mem (z.regs out) (if M = 0 then c else c * τ⁻¹) (z.regs bFr) ∧
      F₀ ≤ z.regs out ∧ F ≤ z.regs bFr ∧ z.regs bFr ≤ F + 2 * (n + 1) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 32, q.val < 16 → q ≠ out → q ≠ xi → z.regs q = y.regs q := by
  unfold tail
  refine WP.exists_execWithin ?_
  wram_exec [hmd, hzero]
  · refine ⟨?_, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      fun a _ => by wram_simp, fun q _ h1 _ => by wram_simp⟩
    wram_simp
    rw [ite_eq_left hc, hbF]
    exact hcP
  · refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (PermInv.exec (y₁.comap bank) (f := F) (σ := τ)
        (by show y₁.regs bFr = F; subst hy₁; wram_simp [hbF])
        (by show PermAt w y₁.mem (y₁.regs bPa) τ F; subst hy₁; wram_simp; exact hτ)
        (hfit.of_le (by unfold PermInv.alloc; omega)))
      renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs bFr = v := ⟨_, rfl⟩
    have hP₂' : PermAt w y₂.mem F τ⁻¹ F₁ := by rw [← hF₁]; exact hP₂
    have hF₁lo : F + 1 + n ≤ F₁ := hP₂'.1
    have hF₁hi : F₁ ≤ F + (n + 1) := by rw [← hF₁]; exact hfr₂
    have k₂ : ∀ q : Fin 32, q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun k => bank_ne k q hq
    have hres₂' : y₂.regs bRes = F := hres₂
    have y₂out : y₂.regs out = y.regs out := by rw [k₂ out (by decide)]; subst hy₁; wram_simp
    wram_exec [hres₂', y₂out]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hc₃ : PermAt w y₃.mem (y.regs out) c F₁ := by
      rw [em₃]
      exact ((hcP.mono_mem fun a ha => by rw [hmem₂ a ha, em₁]).mono (by omega))
    wram_call (PermMul.exec (y₃.comap bank) (f := F₁) (σ := c) (τ := τ⁻¹)
        (by show y₃.regs bFr = F₁; subst hy₃; wram_simp [hF₁])
        (by show PermAt w y₃.mem (y₃.regs bPa) c F₁; subst hy₃; wram_simp; exact hc₃)
        (by show PermAt w y₃.mem (y₃.regs bPb) τ⁻¹ F₁; subst hy₃; wram_simp; exact hP₂')
        (hfit.of_le (by unfold PermMul.alloc; omega)))
      renamed bank_injective with y₄ ⟨⟨hres₄, hP₄, hfr₄, hmem₄, -, -⟩, hout₄⟩
    have k₄ : ∀ q : Fin 32, q.val < 16 → y₄.regs q = y₃.regs q :=
      fun q hq => hout₄ q fun k => bank_ne k q hq
    have hres₄' : y₄.regs bRes = F₁ := hres₄
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs bFr = v := ⟨_, rfl⟩
    have hP₄' : PermAt w y₄.mem F₁ (c * τ⁻¹) F₂ := by rw [← hF₂]; exact hP₄
    have hF₂hi : F₂ ≤ F₁ + (n + 1) := by rw [← hF₂]; exact hfr₄
    have hF₂lo := hP₄'.1
    wram_exec [hres₄', hF₂]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      fun a ha => ?_, fun q hq h1 h2 => ?_⟩
    · wram_simp
      rw [ite_eq_right hc, hF₂]
      exact hP₄'
    · wram_simp
      rw [hmem₄ a (by omega), em₃, hmem₂ a ha, em₁]
    · have e1 : q ≠ bPa := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have e2 : q ≠ bPb := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      wram_simp
      rw [k₄ q hq]
      subst hy₃
      wram_simp
      rw [k₂ q hq]
      subst hy₁
      wram_simp

/-- One entry: `x = X[kk / |L|]`, `y = L[kk % |L|]`, the conjugate `x y x⁻¹`, then the tail. -/
def step : Code .standard 32 := ram[
  u ← kk / nl; out ← pX + one; u ← out + u; u ← *u;
  v ← kk % nl; xi ← pL + one; v ← xi + v; v ← *v;
  bPa ← u; bFr ← frontier; ⟪PermInv.program.rename bank⟫; xi ← bRes;
  bPa ← u; bPb ← v; ⟪PermMul.program.rename bank⟫; bPa ← bRes; bPb ← xi;
  ⟪PermMul.program.rename bank⟫; out ← bRes; ⟪tail⟫; frontier ← bFr ]

/-- **The table** `tableF md X L` of conjugates (`md = 0`) or commutators. -/
def program : Code .standard 32 := ram[
  one ← #1; zero ← #0; res ← frontier; lx ← *pX; nl ← *pL; len ← lx * nl; *res ← len;
  t ← res + one; frontier ← t + len; kk ← #0; ⟪BuildW.loop step res kk t one out len⟫ ]

/-- The instruction bound of one entry. -/
def stepTime (n : ℕ) : ℕ := 2 * PermInv.time n + 3 * PermMul.time n + 30

/-- The instruction bound for degree `n` and `L = |X| |L|` entries. -/
def time (n L : ℕ) : ℕ := L * (stepTime n + 6) + 14

/-- The cells allocated. -/
def alloc (n L : ℕ) : ℕ := 1 + L + L * (5 * (n + 1))

/-- The kept registers of the builder. -/
def keep (q : Fin 32) : Prop :=
  q = pX ∨ q = pL ∨ q = md ∨ q = nl ∨ q = zero ∨ q = res ∨ q = len ∨ q = one

theorem keep_res : keep res := by unfold keep; decide
theorem keep_len : keep len := by unfold keep; decide
theorem keep_one : keep one := by unfold keep; decide
theorem keep_pX : keep pX := by unfold keep; decide
theorem keep_pL : keep pL := by unfold keep; decide
theorem keep_md : keep md := by unfold keep; decide
theorem keep_nl : keep nl := by unfold keep; decide
theorem keep_zero : keep zero := by unfold keep; decide

/-- The kept registers are own registers outside the scratch of a step. -/
theorem keep_regs : ∀ q, keep q → q.val < 16 ∧ q ≠ t ∧ q ≠ kk ∧ q ≠ out ∧ q ≠ frontier ∧
    q ≠ u ∧ q ≠ v ∧ q ≠ xi := by
  unfold keep
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

set_option maxHeartbeats 1600000 in
/-- **One entry** of the table. -/
theorem step_spec {w : ℕ} (x : Data 32) {n f M : ℕ} {X L : List (Equiv.Perm (Fin n))}
    (hX : PermListAt w x.mem (x.regs pX) X f) (hL : PermListAt w x.mem (x.regs pL) L f)
    (hone : x.regs one = 1) (hmd : x.regs md = M) (hnl : x.regs nl = L.length)
    (hzero : x.regs zero = 0)
    (hfit : Fits w (f + 1 + X.length * L.length + X.length * L.length * (5 * (n + 1))))
    (j : ℕ) (y : Data 32)
    (hy : BuildW.Inv keep kk frontier x (fun k => (tableF M X L).getD k 1) w f
      (X.length * L.length) (5 * (n + 1)) j y)
    (hj : j < X.length * L.length) :
    BuildW.StepSpec step keep kk frontier out (fun k => (tableF M X L).getD k 1) w
      (stepTime n) (5 * (n + 1)) j y := by
  have hLpos : 0 < L.length := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hj; omega
  have ha : j / L.length < X.length := (Nat.div_lt_iff_lt_mul hLpos).2 hj
  have hb : j % L.length < L.length := Nat.mod_lt _ hLpos
  have ypX : y.regs pX = x.regs pX := hy.keep_eq pX keep_pX
  have ypL : y.regs pL = x.regs pL := hy.keep_eq pL keep_pL
  have yone : y.regs one = 1 := (hy.keep_eq one keep_one).trans hone
  have ymd : y.regs md = M := (hy.keep_eq md keep_md).trans hmd
  have ynl : y.regs nl = L.length := (hy.keep_eq nl keep_nl).trans hnl
  have yzero : y.regs zero = 0 := (hy.keep_eq zero keep_zero).trans hzero
  have ykk : y.regs kk = j := hy.kk_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hFlo : f + 1 + X.length * L.length ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + 1 + X.length * L.length + j * (5 * (n + 1)) := hF ▸ hy.fr_hi
  have hjA : (j + 1) * (5 * (n + 1)) ≤ X.length * L.length * (5 * (n + 1)) :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hXf := hX.1
  have hLf := hL.1
  obtain ⟨a, hadef⟩ : ∃ a, j / L.length = a := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, j % L.length = b := ⟨_, rfl⟩
  rw [hadef] at ha
  rw [hbdef] at hb
  have ePX : y.mem (x.regs pX + 1 + a) = x.mem (x.regs pX + 1 + a) := hy.mem_lt _ (by omega)
  have ePL : y.mem (x.regs pL + 1 + b) = x.mem (x.regs pL + 1 + b) := hy.mem_lt _ (by omega)
  have hPX : PermAt w y.mem (x.mem (x.regs pX + 1 + a)) X[a] F :=
    ((hX.2.2 a ha).mono_mem hy.mem_lt).mono (by omega)
  have hPL : PermAt w y.mem (x.mem (x.regs pL + 1 + b)) L[b] F :=
    ((hL.2.2 b hb).mono_mem hy.mem_lt).mono (by omega)
  have f1 : Fits w (x.regs pX + 1 + a) := hfit.of_le (by omega)
  have f2 : Fits w (x.regs pL + 1 + b) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pX + 1) := hfit.of_le (by omega)
  have f4 : Fits w (x.regs pL + 1) := hfit.of_le (by omega)
  unfold step stepTime
  refine WP.exists_execWithin ?_
  wram_exec [ypX, ypL, yone, ykk, ynl, hadef, hbdef, ePX, ePL, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermInv.exec (y₁.comap bank) (f := F) (σ := X[a])
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) X[a] F; subst hy₁; wram_simp; exact hPX)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs bFr = v := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F X[a]⁻¹ F₁ := by rw [← hF₁]; exact hP₂
  have hF₁lo : F + 1 + n ≤ F₁ := hP₂'.1
  have hF₁hi : F₁ ≤ F + (n + 1) := by rw [← hF₁]; exact hfr₂
  have k₂ : ∀ q : Fin 32, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => bank_ne k q hq
  have hres₂' : y₂.regs bRes = F := hres₂
  have y₂u : y₂.regs u = x.mem (x.regs pX + 1 + a) := by
    rw [k₂ u (by decide)]; subst hy₁; wram_simp
  have y₂v : y₂.regs v = x.mem (x.regs pL + 1 + b) := by
    rw [k₂ v (by decide)]; subst hy₁; wram_simp
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  wram_exec [hres₂', y₂u, y₂v]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (PermMul.exec (y₃.comap bank) (f := F₁) (σ := X[a]) (τ := L[b])
      (by show y₃.regs bFr = F₁; subst hy₃; wram_simp [hF₁])
      (by show PermAt w y₃.mem (y₃.regs bPa) X[a] F₁; subst hy₃; wram_simp
          exact (hPX.mono_mem m₂).mono (by omega))
      (by show PermAt w y₃.mem (y₃.regs bPb) L[b] F₁; subst hy₃; wram_simp
          exact (hPL.mono_mem m₂).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc; omega)))
    renamed bank_injective with y₄ ⟨⟨hres₄, hP₄, hfr₄, hmem₄, -, -⟩, hout₄⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs bFr = v := ⟨_, rfl⟩
  have hP₄' : PermAt w y₄.mem F₁ (X[a] * L[b]) F₂ := by rw [← hF₂]; exact hP₄
  have hF₂lo : F₁ + 1 + n ≤ F₂ := hP₄'.1
  have hF₂hi : F₂ ≤ F₁ + (n + 1) := by rw [← hF₂]; exact hfr₄
  have k₄ : ∀ q : Fin 32, q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => bank_ne k q hq
  have hres₄' : y₄.regs bRes = F₁ := hres₄
  have y₄xi : y₄.regs xi = F := by rw [k₄ xi (by decide)]; subst hy₃; wram_simp
  have m₄ : ∀ c < F₁, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  wram_exec [hres₄', y₄xi]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PermMul.exec (y₅.comap bank) (f := F₂) (σ := X[a] * L[b]) (τ := X[a]⁻¹)
      (by show y₅.regs bFr = F₂; subst hy₅; wram_simp [hF₂])
      (by show PermAt w y₅.mem (y₅.regs bPa) (X[a] * L[b]) F₂; subst hy₅; wram_simp; exact hP₄')
      (by show PermAt w y₅.mem (y₅.regs bPb) X[a]⁻¹ F₂; subst hy₅; wram_simp
          exact (hP₂'.mono_mem m₄).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc; omega)))
    renamed bank_injective with y₆ ⟨⟨hres₆, hP₆, hfr₆, hmem₆, -, -⟩, hout₆⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs bFr = v := ⟨_, rfl⟩
  have hP₆' : PermAt w y₆.mem F₂ (X[a] * L[b] * X[a]⁻¹) F₃ := by rw [← hF₃]; exact hP₆
  have hF₃lo : F₂ + 1 + n ≤ F₃ := hP₆'.1
  have hF₃hi : F₃ ≤ F₂ + (n + 1) := by rw [← hF₃]; exact hfr₆
  have k₆ : ∀ q : Fin 32, q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => bank_ne k q hq
  have hres₆' : y₆.regs bRes = F₂ := hres₆
  have m₆ : ∀ c < F₂, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  wram_exec [hres₆']
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have k₇ : ∀ q : Fin 32, q ≠ out → y₇.regs q = y₆.regs q := fun q hq => by subst hy₇; wram_simp
  have y₇v : y₇.regs v = x.mem (x.regs pL + 1 + b) := by
    rw [k₇ v (by decide), k₆ v (by decide)]; subst hy₅; wram_simp
    rw [k₄ v (by decide)]; subst hy₃; wram_simp [y₂v]
  have hPL₇ : PermAt w y₇.mem (y₇.regs v) L[b] F₃ := by
    rw [y₇v, em₇]
    refine (hPL.mono_mem fun c hc => ?_).mono (by omega)
    rw [m₆ c (by omega), m₄ c (by omega), m₂ c (by omega)]
  have y₇out : y₇.regs out = F₂ := by subst hy₇; wram_simp
  have hc₇ : PermAt w y₇.mem (y₇.regs out) (X[a] * L[b] * X[a]⁻¹) F₃ := by
    rw [y₇out, em₇]; exact hP₆'
  have y₇md : y₇.regs md = M := by
    rw [k₇ md (by decide), k₆ md (by decide)]; subst hy₅; wram_simp
    rw [k₄ md (by decide)]; subst hy₃; wram_simp
    rw [k₂ md (by decide)]; subst hy₁; wram_simp [ymd]
  have y₇zero : y₇.regs zero = 0 := by
    rw [k₇ zero (by decide), k₆ zero (by decide)]; subst hy₅; wram_simp
    rw [k₄ zero (by decide)]; subst hy₃; wram_simp
    rw [k₂ zero (by decide)]; subst hy₁; wram_simp [yzero]
  have y₇bF : y₇.regs bFr = F₃ := by rw [k₇ bFr (by decide), hF₃]
  obtain ⟨z, hz, hPz, hoz, hFz, hFz2, hmz, hkz⟩ := tail_exec y₇ (F₀ := F) y₇md y₇zero y₇bF
    hc₇ hPL₇ (by omega) (by omega) (hfit.of_le (by omega))
  refine WP.of_execWithin hz ?_
  obtain ⟨F₄, hF₄⟩ : ∃ v, z.regs bFr = v := ⟨_, rfl⟩
  wram_exec [hF₄]
  have hkeep : ∀ q, keep q → y₇.regs q = y.regs q := by
    intro q hq
    obtain ⟨hq16, -, -, hqo, hqf, hqu, hqv, hqx⟩ := keep_regs q hq
    have e1 : q ≠ bPa := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e2 : q ≠ bPb := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e3 : q ≠ bFr := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    rw [k₇ q hqo, k₆ q hq16]; subst hy₅; wram_simp
    rw [k₄ q hq16]; subst hy₃; wram_simp
    rw [k₂ q hq16]; subst hy₁; wram_simp
  refine ⟨fun q hq => ?_, ?_, by wram_simp; omega, ?_, by wram_simp; omega,
    fun c hc => ?_⟩
  · obtain ⟨hq16, -, -, hqo, hqf, -, -, hqx⟩ := keep_regs q hq
    wram_simp
    rw [hkz q hq16 hqo hqx, hkeep q hq]
  · have hk := hkz kk (by decide) (by decide) (by decide)
    wram_simp
    rw [hk, k₇ kk (by decide), k₆ kk (by decide)]; subst hy₅; wram_simp
    rw [k₄ kk (by decide)]; subst hy₃; wram_simp
    rw [k₂ kk (by decide)]; subst hy₁; wram_simp [ykk]
  · wram_simp
    rw [← hF₄]
    have e : (tableF M X L).getD j 1 = if M = 0 then X[a] * L[b] * X[a]⁻¹
        else X[a] * L[b] * X[a]⁻¹ * L[b]⁻¹ := by
      rw [List.getD_eq_getElem _ _ (by rw [length_tableF]; exact hj),
        getElem_tableF M X L j _ hLpos (by rw [hadef]; exact ha)]
      simp only [hadef, hbdef]
    rw [e]
    exact hPz
  · wram_simp
    rw [hmz c (by omega), em₇, m₆ c (by omega), m₄ c (by omega), m₂ c (by omega)]

/-- **The table.** With `X`, `L` (`PermListAt`, degree `n`) at `pX`, `pL` below the frontier `f`
and the mode `M` in `md`, the program writes `tableF M X L` (the conjugates for `M = 0`, the
commutators otherwise) at `f`, within `time n (|X| |L|)` instructions and `alloc n (|X| |L|)`
cells. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {n f M : ℕ} {X L : List (Equiv.Perm (Fin n))}
    (hf : x.regs frontier = f) (hX : PermListAt w x.mem (x.regs pX) X f)
    (hL : PermListAt w x.mem (x.regs pL) L f) (hmd : x.regs md = M)
    (hfit : Fits w (f + alloc n (X.length * L.length))) :
    ∃ y, ExecWithin w program x y (time n (X.length * L.length)) ∧ y.regs res = f ∧
      PermListAt w y.mem f (tableF M X L) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n (X.length * L.length) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pX = x.regs pX ∧ y.regs pL = x.regs pL ∧ y.regs md = M := by
  unfold alloc at hfit ⊢
  have hXf := hX.1
  have hLf := hL.1
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + X.length * L.length) := hfit.of_le (by omega)
  have f3 : Fits w (X.length * L.length) := hfit.of_le (by omega)
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hX.2.1, hL.2.1]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁len : x₁.regs len = X.length * L.length := by subst hx₁; wram_simp [hX.2.1, hL.2.1]
  have x₁nl : x₁.regs nl = L.length := by subst hx₁; wram_simp [hL.2.1]
  have x₁kk : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + 1 + X.length * L.length := by
    subst hx₁; wram_simp [hf, hX.2.1, hL.2.1]
  have x₁hdr : x₁.mem f = X.length * L.length := by subst hx₁; wram_simp [hf, hX.2.1, hL.2.1]
  have x₁pX : x₁.regs pX = x.regs pX := by subst hx₁; wram_simp
  have x₁pL : x₁.regs pL = x.regs pL := by subst hx₁; wram_simp
  have x₁md : x₁.regs md = M := by subst hx₁; wram_simp [hmd]
  have x₁m : ∀ a < f, x₁.mem a = x.mem a := by
    intro a ha; subst hx₁; wram_simp [hf]
  have hX₁ : PermListAt w x₁.mem (x₁.regs pX) X f := by rw [x₁pX]; exact hX.mono_mem x₁m
  have hL₁ : PermListAt w x₁.mem (x₁.regs pL) L f := by rw [x₁pL]; exact hL.mono_mem x₁m
  obtain ⟨z, hz, hI⟩ := BuildW.loop_exec x₁ (res := res) (kk := kk) (t := t) (one := one)
    (out := out) (len := len) (frontier := frontier) (keep := keep)
    (F := fun k => (tableF M X L).getD k 1) (A := 5 * (n + 1))
    (T := stepTime n) keep_res keep_one keep_len (fun q hq => (keep_regs q hq).2.1)
    (fun q hq => (keep_regs q hq).2.2.1) (by decide) (by decide)
    (by decide) (by decide) (by decide) x₁res x₁one x₁len x₁kk x₁fr x₁hdr
    (hfit.of_le (by omega))
    (fun j y hy hj => step_spec x₁ hX₁ hL₁ x₁one x₁md x₁nl x₁zero (hfit.of_le (by omega)) j y
      hy hj)
  have zres : z.regs res = f := (hI.keep_eq res keep_res).trans x₁res
  have zpX : z.regs pX = x.regs pX := (hI.keep_eq pX keep_pX).trans x₁pX
  have zpL : z.regs pL = x.regs pL := (hI.keep_eq pL keep_pL).trans x₁pL
  have zmd : z.regs md = M := (hI.keep_eq md keep_md).trans x₁md
  refine WP.of_execWithin hz ⟨by omega, zres, ?_, by have := hI.fr_hi; omega,
    fun a ha => (hI.mem_lt a ha).trans (x₁m a ha), zpX, zpL, zmd⟩
  refine hI.permListAt (length_tableF M X L) fun k hk => ?_
  rw [List.getD_eq_getElem _ _ hk]

/-- **The table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 32 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n f M : ℕ} {X L : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hX : PermListAt w x.mem (x.regs (gr pX)) X f)
    (hL : PermListAt w x.mem (x.regs (gr pL)) L f) (hmd : x.regs (gr md) = M)
    (hfit : Fits w (f + alloc n (X.length * L.length))) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n (X.length * L.length)) ∧
      y.regs (gr res) = f ∧ PermListAt w y.mem f (tableF M X L) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc n (X.length * L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pX) = x.regs (gr pX) ∧
      y.regs (gr pL) = x.regs (gr pL) ∧ y.regs (gr md) = M ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hX hL hmd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end TableW

/-! ### The triviality test -/

namespace TrivBW

/-- Input: the list `L` (`PermListAt`; preserved). -/
abbrev pL : Fin 16 := 0
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 16 := 1
/-- Output: `1` iff every entry of `L` is the identity. -/
abbrev flag : Fin 16 := 2
/-- The number `|L| N` of cells. -/
abbrev len : Fin 16 := 3
/-- Loop index. -/
abbrev kk : Fin 16 := 4
/-- The entry index `kk / N`. -/
abbrev a : Fin 16 := 5
/-- The point `kk % N`. -/
abbrev i : Fin 16 := 6
/-- Value scratch. -/
abbrev t : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Constant zero. -/
abbrev zero : Fin 16 := 9
/-- Address scratch. -/
abbrev p : Fin 16 := 10

/-- Compare the image of the point `kk % N` under the entry `kk / N` with the point. -/
def body : Code .standard 16 := ram[
  a ← kk / nn; i ← kk % nn; p ← pL + one; p ← p + a; p ← *p; p ← p + one; p ← p + i; t ← *p;
  if t = i then [ t ← t ] else [ flag ← zero ]; kk ← kk + one ]

/-- All cells. -/
def loop : Code .standard 16 := .loop (.lt kk len) body

/-- **Triviality test** (`trivB`). -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; flag ← #1; len ← *pL; len ← len * nn; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `l` entries of degree `N`. -/
def time (N l : ℕ) : ℕ := l * N * 14 + 10

/-- The cell compared at index `k`. -/
private def cell (m : ℕ → ℕ) (q N k : ℕ) : ℕ := m (m (q + 1 + k / N) + 1 + k % N)

private def Inv (q N K : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.regs pL = q ∧ y.regs nn = N ∧ y.regs len = K ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.mem = m ∧ y.regs flag = if ∀ k < j, cell m q N k = k % N then 1 else 0

private theorem body_step {w q N K f : ℕ} {m : ℕ → ℕ} (hN : ∀ k < K, 0 < N)
    (hfa : ∀ k < K, q + 1 + k / N < f) (hfb : ∀ k < K, m (q + 1 + k / N) + 1 + k % N < f)
    (hfit : Fits w (f + K)) (y : Data 16) (hy : Inv q N K m (y.regs kk) y) (hlt : y.regs kk < K) :
    ∃ z, ExecWithin w body y z 12 ∧ Inv q N K m (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hyq, hyn, hyl, hy1, hy0, hym, hfl⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hfl hlt ⊢
  have hNp := hN j hlt
  have hA := hfa j hlt
  have hB := hfb j hlt
  obtain ⟨d, hd⟩ : ∃ d, j / N = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, j % N = e := ⟨_, rfl⟩
  rw [hd] at hA hB
  rw [he] at hB
  have h1 : Fits w (q + 1) := hfit.of_le (by omega)
  have h2 : Fits w (q + 1 + j / N) := by rw [hd]; exact hfit.of_le (by omega)
  have h3 : Fits w (m (q + 1 + j / N) + 1) := by rw [hd]; exact hfit.of_le (by omega)
  have h4 : Fits w (m (q + 1 + j / N) + 1 + j % N) := by
    rw [hd, he]; exact hfit.of_le (by omega)
  have h5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hiff : (∀ k < j + 1, cell m q N k = k % N) ↔
      (∀ k < j, cell m q N k = k % N) ∧ cell m q N j = j % N := Nat.forall_lt_succ_right
  unfold body
  wram_exec [hyq, hyn, hy1, hy0, hym, hj]
  · refine ⟨⟨by wram_simp [hyq], by wram_simp [hyn], by wram_simp [hyl], by wram_simp [hy1],
      by wram_simp [hy0], by wram_simp [hym], ?_⟩, by wram_simp⟩
    wram_simp [hfl]
    have hcj : cell m q N j = j % N := hc
    by_cases hall : ∀ k < j, cell m q N k = k % N
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, hcj⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · refine ⟨⟨by wram_simp [hyq], by wram_simp [hyn], by wram_simp [hyl], by wram_simp [hy1],
      by wram_simp [hy0], by wram_simp [hym], ?_⟩, by wram_simp⟩
    wram_simp [hy0]
    have hcj : ¬cell m q N j = j % N := hc
    rw [ite_eq_right fun h => hcj (hiff.1 h).2]

/-- **Triviality test.** With `L` (`PermListAt`, degree `N`) at `pL` below `f`, `N` in `nn`, and
`f` fitting a word, the program sets `flag` to `1` if `trivB L` and to `0` otherwise, within
`14 |L| N + 10` instructions. Memory and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N f : ℕ} {L : List (Equiv.Perm (Fin N))}
    (hL : PermListAt w x.mem (x.regs pL) L f) (hn : x.regs nn = N) (hfit : Fits w (f + L.length * N)) :
    ∃ y, ExecWithin w program x y (time N L.length) ∧
      y.regs flag = (if trivB L = true then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs pL = x.regs pL ∧ y.regs nn = N := by
  obtain ⟨hLf, hLlen, hLe⟩ := hL
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfl : Fits w L.length := hfit.of_le (by omega)
  have hfln : Fits w (L.length * N) := hfit.of_le (by omega)
  have hNpos : ∀ k < L.length * N, 0 < N := fun k hk => Nat.pos_of_ne_zero fun h => by
    have h0 : L.length * N = 0 := Nat.mul_eq_zero.2 (Or.inr h)
    omega
  have hdiv : ∀ k < L.length * N, k / N < L.length := fun k hk =>
    (Nat.div_lt_iff_lt_mul (hNpos k hk)).2 hk
  unfold program time
  wram_exec [hLlen, hn]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pL) N (L.length * N) x.mem (y.regs kk) y := by
    rw [hyk]
    subst hy
    refine ⟨by wram_simp, by wram_simp [hn], by wram_simp [hLlen, hn], by wram_simp,
      by wram_simp, rfl, ?_⟩
    wram_simp
    rw [ite_eq_left fun k hk => absurd hk (Nat.not_lt_zero k)]
  obtain ⟨z, hz, ⟨-, -, -, -, -, hzm, hzfl⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body)
      (Inv (x.regs pL) N (L.length * N) x.mem) (fun y hy => hy.2.2.1)
      (body_step (f := f) hNpos (fun k hk => by have := hdiv k hk; omega)
        (fun k hk => by
          have hp := hLe (k / N) (hdiv k hk)
          have := hp.1
          have := Nat.mod_lt k (hNpos k hk)
          omega)
        hfit) (by omega) hP
  have hza : z.regs pL = y.regs pL := hz.regs_eq (by decide)
  have hzn : z.regs nn = y.regs nn := hz.regs_eq (by decide)
  rw [hyk] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ?_, by rw [hzm], by rw [hza]; wram_simp,
    by rw [hzn]; wram_simp [hn]⟩
  have hiff : (∀ k < L.length * N, cell x.mem (x.regs pL) N k = k % N) ↔ trivB L = true := by
    rw [trivB, List.all_eq_true]
    constructor
    · intro h g hg
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hg
      refine decide_eq_true (Equiv.ext fun i => Fin.ext ?_)
      have hk : c * N + i < L.length * N := by
        have := i.2
        calc c * N + i < c * N + N := by omega
          _ = (c + 1) * N := by ring
          _ ≤ L.length * N := Nat.mul_le_mul_right _ hc
      have e := h _ hk
      have hNp : 0 < N := hNpos _ hk
      have e1 : (c * N + i) / N = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNp, Nat.div_eq_of_lt i.2, Nat.zero_add]
      have e2 : (c * N + i) % N = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      unfold cell at e
      rw [e1, e2, (hLe c hc).2.2 i] at e
      rw [e, Equiv.Perm.one_apply]
    · intro h k hk
      have hc := hdiv k hk
      have hNp := hNpos k hk
      have e := of_decide_eq_true (h _ (List.getElem_mem hc))
      unfold cell
      rw [(hLe (k / N) hc).2.2 ⟨k % N, Nat.mod_lt k hNp⟩, e, Equiv.Perm.one_apply]
  rw [hzfl]
  by_cases h : trivB L = true
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-- **Triviality test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 16 → Fin r) (hgr : gr.Injective) (x : Data r)
    {N f : ℕ} {L : List (Equiv.Perm (Fin N))} (hL : PermListAt w x.mem (x.regs (gr pL)) L f)
    (hn : x.regs (gr nn) = N) (hfit : Fits w (f + L.length * N)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time N L.length) ∧
      y.regs (gr flag) = (if trivB L = true then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (gr pL) = x.regs (gr pL) ∧ y.regs (gr nn) = N ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hL hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end TrivBW

/-! ### Monotonicity of the costs -/

/-- `RestrListW.time` is monotone. -/
theorem RestrListW.time_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') :
    RestrListW.time k l ≤ RestrListW.time k' l' := by
  unfold RestrListW.time RestrListW.stepTime BlockW.restrTime; gcongr

/-- `RestrListW.alloc` is monotone. -/
theorem RestrListW.alloc_mono {k k' l l' : ℕ} (hk : k ≤ k') (hl : l ≤ l') :
    RestrListW.alloc k l ≤ RestrListW.alloc k' l' := by
  unfold RestrListW.alloc; gcongr

/-- `PairGensW.time` is monotone. -/
theorem PairGensW.time_mono {n n' m m' L L' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hL : L ≤ L') :
    PairGensW.time n m L ≤ PairGensW.time n' m' L' := by
  unfold PairGensW.time PairGensW.stepTime BlockW.pairTime; gcongr

/-- `PairGensW.alloc` is monotone. -/
theorem PairGensW.alloc_mono {n n' m m' L L' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hL : L ≤ L') :
    PairGensW.alloc n m L ≤ PairGensW.alloc n' m' L' := by
  unfold PairGensW.alloc; gcongr

/-- `TableW.time` is monotone. -/
theorem TableW.time_mono {n n' L L' : ℕ} (hn : n ≤ n') (hL : L ≤ L') :
    TableW.time n L ≤ TableW.time n' L' := by
  unfold TableW.time TableW.stepTime PermInv.time PermMul.time; gcongr

/-- `TableW.alloc` is monotone. -/
theorem TableW.alloc_mono {n n' L L' : ℕ} (hn : n ≤ n') (hL : L ≤ L') :
    TableW.alloc n L ≤ TableW.alloc n' L' := by
  unfold TableW.alloc; gcongr

/-- `TrivBW.time` is monotone. -/
theorem TrivBW.time_mono {N N' l l' : ℕ} (hN : N ≤ N') (hl : l ≤ l') :
    TrivBW.time N l ≤ TrivBW.time N' l' := by
  unfold TrivBW.time; gcongr

end ShortestVectorLIP.WordRAM.KL90W
