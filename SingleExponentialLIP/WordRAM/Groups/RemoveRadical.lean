import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5

/-!
# Removing the solvable radical on the word RAM: the top-level composition (Lemma 9)

Lemma 9 of the paper (*Removing the solvable radical*) is implemented at Level F as
`removeRadical O P16 S` (`Algorithm/RadicalRemoval.lean`): the radical `R = ⟨Rg⟩`,
`Rg = radicalGens O P16 S`, the first point `z ∈ D³ × (M/2M)³` of the search space with
`R_z = 1` (`radicalPoint? O Rg`), and then the generators `stabGensAt O S (combPerm Rg) (zPoints z)`
of `H = G_z` and the left transversal `cosetReps O S (combPerm Rg) (zPoints z)` of `G/H`. The
components are refined at Level W in `WordRAM/Groups/RadicalRemoval{,2,3,4,5}.lean`; this file
composes them into one program **`RemoveRadicalW.program CP CM`** (`258 + (CP.r + CM.r)`
registers: own registers `0–31`, every routine in the bank `32 + j`) that computes
`removeRadical O P16 S` exactly, along the plan recorded in the `RadicalRemoval5` entry of
`docs/BIGNUM_BRIEF.md`:

1. **Stage 1**: `PowsW` (`3^d`, `2^d` and the degree `3^d + (3^d + 2^d)` of the combined action),
   `PermOf3ListW` and `PermOf2ListW` (`S.map permOf3`, `S.map permOf2`).
2. **Stage 2**: `RadicalGensW` ([KL90, P16(i)] on `S.map permOf3` with trivial `K`, constructive
   membership for each output, the programs evaluated on `S.map permOf2`): the images
   `Rg.map permOf3` and `Rg.map permOf2` (the integer matrices of `Rg` are not needed).
3. **Stage 3**: `Mat3ListW` (`Socle.mod3List Rg`), `SocleFiltrationW` with no further matrices
   (`hs = []`; the stored chain and `basisInv`), and `CombListW` twice (`Rg.map (combPerm Rg)` and
   `S.map (combPerm Rg)`).
4. **Stage 4**: `SearchW` (`radicalPoint? O Rg`: a flag and the index `zidx`).
5. **Stage 5**, only after a successful search: `SixPtsW` writes the six points
   `zPoints (searchAt d zidx)` as a word array (`zPoints_searchAt_map_val`, the form of
   `RadicalF.zPoints_searchAt_val` used here), `ChainRepsW` with `f = combPerm Rg` computes the
   generators of `H` and the transversal (`GLPairListAt`, matrices with inverses), and
   `PairFstListW` gives the same two lists by their matrices (`GLListAt`, the matrix tables shared).

## Main results

* **`RemoveRadicalW.exec`**: for generators `S` (`GLListAt`), entries of the generators within
  `2^b` and a digit bound `L` for the entries of every element of `⟨S⟩`, the program leaves
  `flag = 0` if `removeRadical O P16 S = none`, and otherwise `flag = 1` with `H` at `resH` and the
  transversal at `resT` (`GLPairListAt`) and at `resHL`, `resTL` (`GLListAt`), all fresh above the
  initial frontier, within `time CP CM d |S| L b` instructions and `alloc CP CM d |S| L b` cells;
  `exec_rename` on renamed registers.
* Small routines: `PowsW`, `SixPtsW`, `PairFstListW` (each with `exec` and `exec_rename`), and the
  renamed forms `searchW_exec_rename`, `chainRepsW_exec_rename` of the existing `SearchW` and
  `ChainRepsW`.
* Costs: `time` and `alloc` are the sums of the stage bounds `s1Time`, `RadicalGensW.time`,
  `s3aTime`, `s3bTime`, `SearchW.time`, `s5aTime`, `s5bTime` (and the corresponding allocations),
  which are explicit compositions of the library cost functions, polynomial in `3^d`, `2^d`, `d`,
  `|S|`, `L`, `b` and the contract bounds `citedPolyBound CP.c …`, `citedPolyBound CM.c …` (no
  single closed-form monomial is derived). The number of radical generators is bounded by
  `rBound CP d |S| = citedPolyBound CP.c (3^d + |S|)` (`length_radicalGens_le`, from
  `QuotientSolvableRadicalCode.run_size`), through the monotonicity lemmas `mat3ListTime_le`,
  `socleFiltrationTime_le` (via `socleClosureTime_le`, `socleSimpleTime_le`, `socleStepTime_le`,
  `socleChainTime_le`), `combListTime_le`, `searchTime_le` (via `stabTestTime_le`) and their
  `alloc` forms. The lengths of the two outputs are bounded by the allocation of stage 5a.

## Hazard

Cited codes are called only inside `RadicalGensW`, `SearchW` and `ChainRepsW`, which handle
the hazard of `docs/BIGNUM_BRIEF.md` themselves. The glue code of this file writes no memory at
all: every array is produced by a routine at the frontier reached after the preceding calls, and
the outputs are returned in registers, so no reserved cell exists while a cited output is in use.

No numbered result of the paper is proved here; correctness of the outputs is
`removeRadical_spec` and `exists_removeRadical_eq_some` (Level F).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace RemoveRadicalW

/-! ### `PowsW`: the powers `3^d`, `2^d` and the degree `3^d + (3^d + 2^d)` -/

namespace PowsW

/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 8 := 0
/-- Output: `3^d`. -/
abbrev n3 : Fin 8 := 1
/-- Output: `2^d`. -/
abbrev n2 : Fin 8 := 2
/-- Output: the degree `3^d + (3^d + 2^d)` of the combined action. -/
abbrev nn : Fin 8 := 3
/-- Loop index. -/
abbrev i : Fin 8 := 4
/-- Constant two. -/
abbrev two : Fin 8 := 5
/-- Constant three. -/
abbrev three : Fin 8 := 6
/-- Constant one. -/
abbrev one : Fin 8 := 7

/-- `n3 ← 3 n3`, `n2 ← 2 n2`. -/
def body : Code .standard 8 := ram[ n3 ← n3 * three; n2 ← n2 * two; i ← i + one ]

/-- `d` steps. -/
def loop : Code .standard 8 := .loop (.lt i dd) body

/-- **The powers** `3^d`, `2^d` and the degree `3^d + (3^d + 2^d)`. -/
def program : Code .standard 8 := ram[
  one ← #1; two ← #2; three ← #3; n3 ← #1; n2 ← #1; i ← #0; ⟪loop⟫; nn ← n3 + n2;
  nn ← n3 + nn ]

/-- The instruction bound. -/
def time (d : ℕ) : ℕ := 5 * d + 12

/-- **The powers.** With `d` in `dd` and the degree `3^d + (3^d + 2^d)` fitting a word, `program`
leaves `3^d` in `n3`, `2^d` in `n2` and `3^d + (3^d + 2^d)` in `nn` within `time d`
instructions; memory and `dd` are unchanged. -/
theorem exec {w : ℕ} (x : Data 8) {d : ℕ} (hd : x.regs dd = d)
    (hfit : Fits w (3 ^ d + (3 ^ d + 2 ^ d))) :
    ∃ y, ExecWithin w program x y (time d) ∧ y.regs n3 = 3 ^ d ∧ y.regs n2 = 2 ^ d ∧
      y.regs nn = 3 ^ d + (3 ^ d + 2 ^ d) ∧ y.mem = x.mem ∧ y.regs dd = d := by
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have hD : d < 3 ^ d := Nat.lt_pow_self (by norm_num)
  have f₃ : Fits w 3 := hfit.of_le (by omega)
  have f₂ : Fits w 2 := hfit.of_le (by omega)
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  have fd2 : Fits w (3 ^ d + 2 ^ d) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have b₁ : y₁.regs dd = d := by subst hy₁; wram_simp [hd]
  have b₂ : y₁.regs three = 3 := by subst hy₁; wram_simp
  have b₃ : y₁.regs two = 2 := by subst hy₁; wram_simp
  have b₄ : y₁.regs one = 1 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, gm, gr⟩, -⟩ := ExecWithin.loop_count (w := w) (index := i)
    (limit := dd) (body := body) (N := d) (T := 3)
    (fun c y => y.regs n3 = 3 ^ c ∧ y.regs n2 = 2 ^ c ∧ y.mem = x.mem ∧
      ∀ r, r ≠ n3 → r ≠ n2 → r ≠ i → y.regs r = y₁.regs r)
    (fun y hy => (hy.2.2.2 dd (by decide) (by decide) (by decide)).trans b₁)
    (fun y hy hlt => by
      obtain ⟨e₁, e₂, e₇, er⟩ := hy
      have e₄ : y.regs three = 3 := (er three (by decide) (by decide) (by decide)).trans b₂
      have e₅ : y.regs two = 2 := (er two (by decide) (by decide) (by decide)).trans b₃
      have e₆ : y.regs one = 1 := (er one (by decide) (by decide) (by decide)).trans b₄
      obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
      rw [hc] at e₁ e₂ hlt ⊢
      have hp3 : 3 ^ c * 3 ≤ 3 ^ d := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp2 : 2 ^ c * 2 ≤ 2 ^ d := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have fa : Fits w (3 ^ c * 3) := hfit.of_le (by omega)
      have fb : Fits w (2 ^ c * 2) := hfit.of_le (by omega)
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold body
      wram_exec [e₁, e₄, e₂, e₅, hc, e₆]
      refine ⟨⟨by wram_simp; rw [pow_succ], by wram_simp; rw [pow_succ], by wram_simp [e₇],
        fun r h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
      rw [Data.set_regs_of_ne h₃, Data.set_regs_of_ne h₂, Data.set_regs_of_ne h₁]
      exact er r h₁ h₂ h₃)
    (by rw [hy₁i]; exact Nat.zero_le _)
    (by
      rw [hy₁i]
      refine ⟨by subst hy₁; wram_simp; simp, by subst hy₁; wram_simp; simp,
        by subst hy₁; wram_simp, fun r _ _ _ => rfl⟩)
  have q : ∀ r, r ≠ n3 → r ≠ n2 → r ≠ i → y₂.regs r = y₁.regs r := gr
  have a₁ : y₂.regs dd = d := (q dd (by decide) (by decide) (by decide)).trans b₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₁, g₂]
  refine ⟨by unfold time; omega, by wram_simp [g₁], by wram_simp [g₂], by wram_simp [g₁, g₂],
    by wram_simp [gm], by wram_simp [a₁]⟩

/-- `PowsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (x : Data r) {d : ℕ}
    (hd : x.regs (g dd) = d) (hfit : Fits w (3 ^ d + (3 ^ d + 2 ^ d))) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧ y.regs (g n3) = 3 ^ d ∧
      y.regs (g n2) = 2 ^ d ∧ y.regs (g nn) = 3 ^ d + (3 ^ d + 2 ^ d) ∧ y.mem = x.mem ∧
      y.regs (g dd) = d ∧ ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PowsW

/-! ### `SixPtsW`: the six points of a search index as a word array -/

namespace SixPtsW

open Algorithm.RadicalRemoval

/-- Input: the search index `t` (preserved). -/
abbrev tt : Fin 13 := 0
/-- Input: `3^d` (preserved). -/
abbrev n3 : Fin 13 := 1
/-- Input: `2^d` (preserved). -/
abbrev n2 : Fin 13 := 2
/-- The frontier. -/
abbrev frontier : Fin 13 := 3
/-- Output: the address of the six points, the initial frontier. -/
abbrev res : Fin 13 := 4
/-- The first part of the index. -/
abbrev u : Fin 13 := 5
/-- The second part of the index. -/
abbrev v : Fin 13 := 6
/-- The current point. -/
abbrev q : Fin 13 := 7
/-- Address scratch. -/
abbrev a : Fin 13 := 8
/-- `(2^d)³`. -/
abbrev m2 : Fin 13 := 9
/-- `3^d · 3^d`. -/
abbrev s3 : Fin 13 := 10
/-- `2^d · 2^d`. -/
abbrev s2 : Fin 13 := 11
/-- Constant one. -/
abbrev one : Fin 13 := 12

/-- **The six points** `zPoints (searchAt d t)` (as numbers, `zPoints_searchAt_val`), written at
the frontier. -/
def program : Code .standard 13 := ram[
  one ← #1; s3 ← n3 * n3; s2 ← n2 * n2; m2 ← s2 * n2; res ← frontier;
  u ← tt / m2; v ← tt % m2;
  q ← u / s3; q ← q + n3; *res ← q;
  q ← u / n3; q ← q % n3; q ← q + n3; a ← res + one; *a ← q;
  q ← u % n3; q ← q + n3; a ← a + one; *a ← q;
  q ← v / s2; q ← q + n3; q ← q + n3; a ← a + one; *a ← q;
  q ← v / n2; q ← q % n2; q ← q + n3; q ← q + n3; a ← a + one; *a ← q;
  q ← v % n2; q ← q + n3; q ← q + n3; a ← a + one; *a ← q;
  frontier ← a + one ]

/-- The instruction bound. -/
def time : ℕ := 40

/-- The six points of `searchAt d t` as numbers, with `(2^d)³` written as a product. -/
theorem zPoints_searchAt_map_val {d : ℕ} (t : ℕ) (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3) :
    (zPoints (RadicalRemovalW.RadicalF.searchAt d t ht)).map Fin.val =
      [3 ^ d + t / (2 ^ d * 2 ^ d * 2 ^ d) / (3 ^ d * 3 ^ d),
        3 ^ d + t / (2 ^ d * 2 ^ d * 2 ^ d) / 3 ^ d % 3 ^ d,
        3 ^ d + t / (2 ^ d * 2 ^ d * 2 ^ d) % 3 ^ d,
        3 ^ d + 3 ^ d + t % (2 ^ d * 2 ^ d * 2 ^ d) / (2 ^ d * 2 ^ d),
        3 ^ d + 3 ^ d + t % (2 ^ d * 2 ^ d * 2 ^ d) / 2 ^ d % 2 ^ d,
        3 ^ d + 3 ^ d + t % (2 ^ d * 2 ^ d * 2 ^ d) % 2 ^ d] := by
  have hm2e : 2 ^ d * 2 ^ d * 2 ^ d = (2 ^ d) ^ 3 := by ring
  rw [hm2e]
  simp [zPoints, RadicalRemovalW.RadicalF.searchAt, RadicalRemovalW.RadicalF.tripleAt, dPt, mPt]
  omega

/-- **The six points.** With `3^d` in `n3`, `2^d` in `n2`, an index `t < (3^d)³ (2^d)³` in `tt`,
the frontier `f`, and `(3^d)³ (2^d)³`, `3^d + (3^d + 2^d)` and `f + 6` fitting a word, `program`
writes the six numbers of `zPoints (searchAt d t)` at `f` (`WordsAt`), leaves `f` in `res` and
`f + 6` in `frontier`, within `time` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 13) {d t f : ℕ} (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3)
    (htt : x.regs tt = t) (hn3 : x.regs n3 = 3 ^ d) (hn2 : x.regs n2 = 2 ^ d)
    (hf : x.regs frontier = f) (hcnt : Fits w ((3 ^ d) ^ 3 * (2 ^ d) ^ 3))
    (hdeg : Fits w (3 ^ d + (3 ^ d + 2 ^ d))) (hf6 : Fits w (f + 6)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      WordsAt y.mem f ((zPoints (RadicalRemovalW.RadicalF.searchAt d t ht)).map Fin.val)
        (f + 6) ∧
      y.regs frontier = f + 6 ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs tt = t ∧
      y.regs n3 = 3 ^ d ∧ y.regs n2 = 2 ^ d := by
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have e3' : 1 ≤ (3 ^ d) ^ 3 := Nat.one_le_pow _ _ h3
  have e2' : 1 ≤ (2 ^ d) ^ 3 := Nat.one_le_pow _ _ h2
  have ec : (3 ^ d) ^ 3 ≤ (3 ^ d) ^ 3 * (2 ^ d) ^ 3 := Nat.le_mul_of_pos_right _ e2'
  have ec' : (2 ^ d) ^ 3 ≤ (3 ^ d) ^ 3 * (2 ^ d) ^ 3 := Nat.le_mul_of_pos_left _ e3'
  have hs3 : 3 ^ d * 3 ^ d ≤ (3 ^ d) ^ 3 := by nlinarith
  have hs2 : 2 ^ d * 2 ^ d ≤ (2 ^ d) ^ 3 := by nlinarith
  have hm2e : 2 ^ d * 2 ^ d * 2 ^ d = (2 ^ d) ^ 3 := by ring
  have hs3e : 3 ^ d * 3 ^ d * 3 ^ d = (3 ^ d) ^ 3 := by ring
  have f₁ : Fits w 1 := hf6.of_le (by omega)
  have fs3 : Fits w (3 ^ d * 3 ^ d) := hcnt.of_le (by omega)
  have fs2 : Fits w (2 ^ d * 2 ^ d) := hcnt.of_le (by omega)
  have fm2 : Fits w (2 ^ d * 2 ^ d * 2 ^ d) := hcnt.of_le (by omega)
  have hpos : 0 < 2 ^ d * 2 ^ d * 2 ^ d := by positivity
  have hu : t / (2 ^ d * 2 ^ d * 2 ^ d) < 3 ^ d * 3 ^ d * 3 ^ d := by
    rw [hm2e, hs3e]
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hv : t % (2 ^ d * 2 ^ d * 2 ^ d) < 2 ^ d * 2 ^ d * 2 ^ d := Nat.mod_lt _ hpos
  have hU0 : t / (2 ^ d * 2 ^ d * 2 ^ d) / (3 ^ d * 3 ^ d) < 3 ^ d :=
    Nat.div_lt_of_lt_mul hu
  have hU1 : t / (2 ^ d * 2 ^ d * 2 ^ d) / 3 ^ d % 3 ^ d < 3 ^ d := Nat.mod_lt _ h3
  have hU2 : t / (2 ^ d * 2 ^ d * 2 ^ d) % 3 ^ d < 3 ^ d := Nat.mod_lt _ h3
  have hV0 : t % (2 ^ d * 2 ^ d * 2 ^ d) / (2 ^ d * 2 ^ d) < 2 ^ d :=
    Nat.div_lt_of_lt_mul hv
  have hV1 : t % (2 ^ d * 2 ^ d * 2 ^ d) / 2 ^ d % 2 ^ d < 2 ^ d := Nat.mod_lt _ h2
  have hV2 : t % (2 ^ d * 2 ^ d * 2 ^ d) % 2 ^ d < 2 ^ d := Nat.mod_lt _ h2
  have hUle : t / (2 ^ d * 2 ^ d * 2 ^ d) ≤ t := Nat.div_le_self _ _
  have hVle : t % (2 ^ d * 2 ^ d * 2 ^ d) ≤ t := Nat.mod_le _ _
  have hU1le : t / (2 ^ d * 2 ^ d * 2 ^ d) / 3 ^ d ≤ t / (2 ^ d * 2 ^ d * 2 ^ d) :=
    Nat.div_le_self _ _
  have hV1le : t % (2 ^ d * 2 ^ d * 2 ^ d) / 2 ^ d ≤ t % (2 ^ d * 2 ^ d * 2 ^ d) :=
    Nat.div_le_self _ _
  have fu : Fits w (t / (2 ^ d * 2 ^ d * 2 ^ d)) := hcnt.of_le (by omega)
  have fv : Fits w (t % (2 ^ d * 2 ^ d * 2 ^ d)) := hcnt.of_le (by omega)
  have fu' : Fits w (t / (2 ^ d * 2 ^ d * 2 ^ d) / 3 ^ d) := hcnt.of_le (by omega)
  have fv' : Fits w (t % (2 ^ d * 2 ^ d * 2 ^ d) / 2 ^ d) := hcnt.of_le (by omega)
  have fa1 : Fits w (f + 1) := hf6.of_le (by omega)
  have fa2 : Fits w (f + 1 + 1) := hf6.of_le (by omega)
  have fa3 : Fits w (f + 1 + 1 + 1) := hf6.of_le (by omega)
  have fa4 : Fits w (f + 1 + 1 + 1 + 1) := hf6.of_le (by omega)
  have fa5 : Fits w (f + 1 + 1 + 1 + 1 + 1) := hf6.of_le (by omega)
  have fa6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hf6.of_le (by omega)
  have hz := zPoints_searchAt_map_val t ht
  unfold program
  wram_exec [htt, hn3, hn2, hf]
  refine ⟨by wram_simp, ⟨by rw [hz]; simp, fun c hc => ?_⟩, by wram_simp,
    fun c hc => ?_, by wram_simp [htt], by wram_simp [hn3], by wram_simp [hn2]⟩
  · rw [hz] at hc ⊢
    simp only [List.length_cons, List.length_nil] at hc
    interval_cases c
    · wram_simp; simp; omega
    · have : f + 1 ≠ f := by omega
      wram_simp; simp; omega
    · have : f + 2 ≠ f := by omega
      have : f + 2 ≠ f + 1 := by omega
      wram_simp; simp; omega
    · have : f + 3 ≠ f := by omega
      have : f + 3 ≠ f + 1 := by omega
      have : f + 3 ≠ f + 1 + 1 := by omega
      wram_simp; simp; omega
    · have : f + 4 ≠ f := by omega
      have : f + 4 ≠ f + 1 := by omega
      have : f + 4 ≠ f + 1 + 1 := by omega
      have : f + 4 ≠ f + 1 + 1 + 1 := by omega
      wram_simp; simp; omega
    · have : f + 5 ≠ f := by omega
      have : f + 5 ≠ f + 1 := by omega
      have : f + 5 ≠ f + 1 + 1 := by omega
      have : f + 5 ≠ f + 1 + 1 + 1 := by omega
      have : f + 5 ≠ f + 1 + 1 + 1 + 1 := by omega
      wram_simp; simp; omega
  · have n₁ : c ≠ f := by omega
    have n₂ : c ≠ f + 1 := by omega
    have n₃ : c ≠ f + 1 + 1 := by omega
    have n₄ : c ≠ f + 1 + 1 + 1 := by omega
    have n₅ : c ≠ f + 1 + 1 + 1 + 1 := by omega
    have n₆ : c ≠ f + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp

/-- `SixPtsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (x : Data r) {d t f : ℕ}
    (ht : t < (3 ^ d) ^ 3 * (2 ^ d) ^ 3) (htt : x.regs (g tt) = t)
    (hn3 : x.regs (g n3) = 3 ^ d) (hn2 : x.regs (g n2) = 2 ^ d) (hf : x.regs (g frontier) = f)
    (hcnt : Fits w ((3 ^ d) ^ 3 * (2 ^ d) ^ 3)) (hdeg : Fits w (3 ^ d + (3 ^ d + 2 ^ d)))
    (hf6 : Fits w (f + 6)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      WordsAt y.mem f ((zPoints (RadicalRemovalW.RadicalF.searchAt d t ht)).map Fin.val)
        (f + 6) ∧
      y.regs (g frontier) = f + 6 ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g tt) = t ∧
      y.regs (g n3) = 3 ^ d ∧ y.regs (g n2) = 2 ^ d ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) ht htt hn3 hn2 hf hcnt hdeg hf6)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SixPtsW

/-! ### `PairFstListW`: the matrices of a list of matrix pairs -/

namespace PairFstListW

open TupleTransporterW

/-- Input: the list of records (`GLPairListAt`; preserved). -/
abbrev pl : Fin 10 := 0
/-- The frontier. -/
abbrev frontier : Fin 10 := 1
/-- Output: the address of the list of matrices (`GLListAt`), the initial frontier. -/
abbrev res : Fin 10 := 2
/-- The length of the list. -/
abbrev n : Fin 10 := 3
/-- Loop index. -/
abbrev kk : Fin 10 := 4
/-- Scratch. -/
abbrev t : Fin 10 := 5
/-- Address scratch. -/
abbrev a : Fin 10 := 6
/-- Constant one. -/
abbrev one : Fin 10 := 7
/-- The first pointer cell of the input. -/
abbrev pl1 : Fin 10 := 8
/-- The first pointer cell of the output. -/
abbrev res1 : Fin 10 := 9

/-- One entry: the matrix pointer of the record. -/
def body : Code .standard 10 := ram[
  t ← pl1 + kk; t ← *t; t ← *t; a ← res1 + kk; *a ← t; kk ← kk + one ]

/-- All entries. -/
def loop : Code .standard 10 := .loop (.lt kk n) body

/-- **The matrices of a list of records** (`GLPairListAt l` to `GLListAt l`; the matrices are
shared with the input). -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  frontier ← res1 + n; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 8 * n + 12

/-- The cells allocated. -/
def alloc (n : ℕ) : ℕ := 1 + n

/-- **The matrices of a list of records.** With a list `l` at `pl` (`GLPairListAt`) below the
frontier `f` and `f + 1 + |l|` fitting a word, `program` writes the list `l` by its matrices at `f`
(`GLListAt`, the matrix tables shared with the records), leaves `f` in `res` and `f + 1 + |l|` in
`frontier`, within `time |l|` instructions. Memory below `f` and `pl` are unchanged. -/
theorem exec {w : ℕ} (x : Data 10) {d f : ℕ} {l : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hl : GLPairListAt w x.mem (x.regs pl) l f)
    (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f ∧
      GLListAt w y.mem f l (y.regs frontier) ∧ y.regs frontier = f + 1 + l.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pl = x.regs pl := by
  have hal : alloc l.length = 1 + l.length := rfl
  have hlf := hl.1
  have hlen := hl.2.1
  have f₁ : Fits w 1 := hfit.of_le (by omega)
  have fpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  have fn : Fits w (f + 1 + l.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have em₁ : y₁.mem = Function.update x.mem f l.length := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, gmem, gout⟩, -⟩ :=
    ExecWithin.loop_count (w := w) (index := kk) (limit := n) (body := body) (N := l.length)
      (T := 6)
      (fun k y => y.regs pl = x.regs pl ∧ y.regs res = f ∧ y.regs n = l.length ∧
        y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧ y.regs res1 = f + 1 ∧
        y.regs frontier = f + 1 + l.length ∧
        (∀ c, (c < f + 1 ∨ f + 1 + k ≤ c) → y.mem c = y₁.mem c) ∧
        ∀ j (hj : j < l.length), j < k →
          IntMatTableAt w y.mem (y.mem (f + 1 + j)) (l[j]).1 f)
      (fun y hy => hy.2.2.1)
      (fun y hy hlt => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hmem, hrec⟩ := hy
        obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
        rw [hk] at hmem hrec hlt ⊢
        have fk1 : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
        have fk2 : Fits w (f + 1 + k) := hfit.of_le (by omega)
        have fk3 : Fits w (k + 1) := hfit.of_le (by omega)
        have hP := hl.2.2 k hlt
        have hcell : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := by
          rw [hmem _ (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]
        have hP0 : x.mem (x.regs pl + 1 + k) + 1 < f := hP.1
        have hcell2 : y.mem (x.mem (x.regs pl + 1 + k)) = x.mem (x.mem (x.regs pl + 1 + k)) := by
          rw [hmem _ (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]
        unfold body
        wram_exec [h₅, hk, hcell, hcell2, h₆, h₄]
        refine ⟨⟨by wram_simp [h₁], by wram_simp [h₂], by wram_simp [h₃], by wram_simp [h₄],
          by wram_simp [h₅], by wram_simp [h₆], by wram_simp [h₇], fun c hc => ?_,
          fun j hj hjk => ?_⟩, by wram_simp⟩
        · have : c ≠ f + 1 + k := by omega
          wram_simp
          exact hmem c (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk | rfl
          · have : f + 1 + j ≠ f + 1 + k := by omega
            wram_simp
            refine (hrec j hj hjk).mono_mem fun c hc => ?_
            rw [Function.update_of_ne (by omega)]
          · wram_simp
            have hT := hP.2.1
            refine hT.mono_mem fun c hc => ?_
            rw [Function.update_of_ne (by omega), hmem c (Or.inl (by omega)), em₁,
              Function.update_of_ne (by omega)])
      (by rw [hkk₁]; exact Nat.zero_le _)
      (by
        rw [hkk₁]
        subst hy₁
        refine ⟨by wram_simp, by wram_simp [hf], by wram_simp [hlen], by wram_simp,
          by wram_simp, by wram_simp [hf], by wram_simp [hf, hlen], fun c _ => rfl,
          fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩)
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, g₂, ⟨by rw [g₇], ?_, fun k hk => ?_⟩,
    g₇, fun c hc => ?_, g₁⟩
  · rw [gmem f (Or.inl (by omega)), em₁, Function.update_self]
  · rw [g₇]
    exact (gout k hk hk).mono (by omega)
  · rw [gmem c (Or.inl (by omega)), em₁, Function.update_of_ne (by omega)]

/-- `PairFstListW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r) {d f : ℕ}
    {l : List (GL (Fin d) ℤ)} (hf : x.regs (g frontier) = f)
    (hl : GLPairListAt w x.mem (x.regs (g pl)) l f) (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧ y.regs (g res) = f ∧
      GLListAt w y.mem f l (y.regs (g frontier)) ∧ y.regs (g frontier) = f + 1 + l.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PairFstListW

/-! ### Renamed forms of the search and of the chain routine -/

section Renamed

open Algorithm Algorithm.RadicalRemoval TupleTransporterW

variable {O : MembershipOracle}

/-- `RadicalRemovalW.SearchW.exec` on renamed registers. -/
theorem searchW_exec_rename (C : MembershipCode O) {r' w : ℕ}
    (g : Fin (40 + (96 + OrderW.bk C)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {D f : ℕ} {Rg : List (GL (Fin D) ℤ)}
    (hf : x.regs (g RadicalRemovalW.SearchW.frontier) = f)
    (hnd : x.regs (g RadicalRemovalW.SearchW.nd) = D)
    (hbeta : x.regs (g RadicalRemovalW.SearchW.beta) = radix w)
    (hhalf : x.regs (g RadicalRemovalW.SearchW.half) = w / 2)
    (hL : PermListAt w x.mem (x.regs (g RadicalRemovalW.SearchW.pL)) (Rg.map (combPerm Rg)) f)
    (hfit : Fits w (f + RadicalRemovalW.SearchW.alloc C D Rg.length)) :
    ∃ y, ExecWithin w ((RadicalRemovalW.SearchW.program C).rename g) x y
        (RadicalRemovalW.SearchW.time C D Rg.length) ∧
      ((radicalPoint? O Rg = none ∧ y.regs (g RadicalRemovalW.SearchW.found) = 0) ∨
        (∃ hz : y.regs (g RadicalRemovalW.SearchW.zidx) < RadicalRemovalW.SearchW.count D,
          radicalPoint? O Rg =
            some (RadicalRemovalW.RadicalF.searchAt D (y.regs (g RadicalRemovalW.SearchW.zidx))
              hz) ∧
          y.regs (g RadicalRemovalW.SearchW.found) = 1)) ∧
      y.regs (g RadicalRemovalW.SearchW.frontier) = f + 6 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g RadicalRemovalW.SearchW.pL) = x.regs (g RadicalRemovalW.SearchW.pL) ∧
      y.regs (g RadicalRemovalW.SearchW.nd) = D ∧
      y.regs (g RadicalRemovalW.SearchW.beta) = radix w ∧
      y.regs (g RadicalRemovalW.SearchW.half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (RadicalRemovalW.SearchW.exec C hw (x.comap g) hf hnd hbeta hhalf hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `RadicalRemovalW.ChainRepsW.exec` on renamed registers. -/
theorem chainRepsW_exec_rename (C : MembershipCode O) {r' w : ℕ}
    (g : Fin (32 + (178 + OrderW.bk C)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N d L b f P : ℕ} {S : List (GL (Fin d) ℤ)} {fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)}
    {pts' : List (Fin N)}
    (hf : x.regs (g RadicalRemovalW.ChainRepsW.frontier) = f)
    (hnn : x.regs (g RadicalRemovalW.ChainRepsW.nn) = N)
    (hdd : x.regs (g RadicalRemovalW.ChainRepsW.dd) = d)
    (hbeta : x.regs (g RadicalRemovalW.ChainRepsW.beta) = radix w)
    (hhalf : x.regs (g RadicalRemovalW.ChainRepsW.half) = w / 2)
    (hS : GLListAt w x.mem (x.regs (g RadicalRemovalW.ChainRepsW.pS)) S f)
    (hSc : PermListAt w x.mem (x.regs (g RadicalRemovalW.ChainRepsW.pSc)) (S.map fa) f)
    (hpts : x.regs (g RadicalRemovalW.ChainRepsW.pts) = P)
    (hnp : x.regs (g RadicalRemovalW.ChainRepsW.np) = pts'.length)
    (hP : WordsAt x.mem P (pts'.map Fin.val) f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + RadicalRemovalW.ChainRepsW.alloc C N d L b S.length pts'.length)) :
    ∃ y, ExecWithin w ((RadicalRemovalW.ChainRepsW.program C).rename g) x y
        (RadicalRemovalW.ChainRepsW.time C N d L b S.length pts'.length) ∧
      GLPairListAt w y.mem (y.regs (g RadicalRemovalW.ChainRepsW.resH)) (stabGensAt O S fa pts')
        (y.regs (g RadicalRemovalW.ChainRepsW.frontier)) ∧
      GLPairListAt w y.mem (y.regs (g RadicalRemovalW.ChainRepsW.resT)) (cosetReps O S fa pts')
        (y.regs (g RadicalRemovalW.ChainRepsW.frontier)) ∧
      f ≤ y.regs (g RadicalRemovalW.ChainRepsW.resH) ∧
      f ≤ y.regs (g RadicalRemovalW.ChainRepsW.resT) ∧
      y.regs (g RadicalRemovalW.ChainRepsW.frontier) ≤
        f + RadicalRemovalW.ChainRepsW.alloc C N d L b S.length pts'.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + (178 + OrderW.bk C)), i.val < 8 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (RadicalRemovalW.ChainRepsW.exec C hw (x.comap g) hf hnn hdd hbeta hhalf hS hSc hpts hnp
        hP hb hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end Renamed

/-! ### Monotonicity of the costs in the number of radical generators -/

section Mono

variable {O : Algorithm.MembershipOracle}

/-- `Mat3ListW.time` is monotone in the number of matrices. -/
theorem mat3ListTime_le {m m' : ℕ} (D : ℕ) (h : m ≤ m') :
    RadicalRemovalW.Mat3ListW.time m D ≤ RadicalRemovalW.Mat3ListW.time m' D := by
  unfold RadicalRemovalW.Mat3ListW.time
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-- `Mat3ListW.alloc` is monotone in the number of matrices. -/
theorem mat3ListAlloc_le {m m' : ℕ} (D : ℕ) (h : m ≤ m') :
    RadicalRemovalW.Mat3ListW.alloc m D ≤ RadicalRemovalW.Mat3ListW.alloc m' D := by
  unfold RadicalRemovalW.Mat3ListW.alloc
  have := Nat.mul_le_mul_right (D * D) h
  omega

/-- `CombListW.time` is monotone in the number of elements. -/
theorem combListTime_le {m m' : ℕ} (D : ℕ) (h : m ≤ m') :
    RadicalRemovalW.CombListW.time m D ≤ RadicalRemovalW.CombListW.time m' D := by
  unfold RadicalRemovalW.CombListW.time
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

/-- `CombListW.alloc` is monotone in the number of elements. -/
theorem combListAlloc_le {m m' : ℕ} (D : ℕ) (h : m ≤ m') :
    RadicalRemovalW.CombListW.alloc m D ≤ RadicalRemovalW.CombListW.alloc m' D := by
  unfold RadicalRemovalW.CombListW.alloc
  have := Nat.mul_le_mul_right (RadicalRemovalW.CombElemW.alloc D) h
  omega

/-- `SocleClosureW.time` is monotone in the number of generators. -/
theorem socleClosureTime_le {NG NG' : ℕ} (D NA : ℕ) (h : NG ≤ NG') :
    SocleClosureW.time D NA NG ≤ SocleClosureW.time D NA NG' := by
  unfold SocleClosureW.time SocleClosureW.rTime
  have h1 := Nat.mul_le_mul_right (SocleClosureW.aTime D + 2) h
  have h2 := Nat.mul_le_mul_left (D + 1)
    (Nat.add_le_add_right (Nat.add_le_add_right h1 6) 2)
  omega

/-- `SocleSimpleW.time` is monotone in the number of generators. -/
theorem socleSimpleTime_le {NG NG' : ℕ} (D NW : ℕ) (h : NG ≤ NG') :
    SocleSimpleW.time D NW NG ≤ SocleSimpleW.time D NW NG' := by
  have hc : SocleSimpleW.closTime D NW NG ≤ SocleSimpleW.closTime D NW NG' := by
    unfold SocleSimpleW.closTime
    exact Nat.add_le_add_right (socleClosureTime_le D NW h) _
  have ht : SocleSimpleW.tTime D NW NG ≤ SocleSimpleW.tTime D NW NG' := by
    unfold SocleSimpleW.tTime SocleSimpleW.innerTime SocleSimpleW.inner2Time
    omega
  unfold SocleSimpleW.time
  have := Nat.mul_le_mul_left (3 ^ D) (Nat.add_le_add_right ht 2)
  omega

/-- `SocleStepW.time` is monotone in the number of generators. -/
theorem socleStepTime_le {NG NG' : ℕ} (D NW : ℕ) (h : NG ≤ NG') :
    SocleStepW.time D NW NG ≤ SocleStepW.time D NW NG' := by
  have ht : SocleStepW.tTime D NW NG ≤ SocleStepW.tTime D NW NG' := by
    unfold SocleStepW.tTime SocleStepW.simpTime
    have := socleSimpleTime_le D NW h
    omega
  unfold SocleStepW.time
  have := Nat.mul_le_mul_left (3 ^ D) (Nat.add_le_add_right ht 2)
  omega

/-- `SocleChainW.time` is monotone in the number of generators. -/
theorem socleChainTime_le {NG NG' : ℕ} (D : ℕ) (h : NG ≤ NG') :
    SocleChainW.time D NG ≤ SocleChainW.time D NG' := by
  unfold SocleChainW.time SocleChainW.stepTime
  have := Nat.mul_le_mul_left D (Nat.add_le_add_right
    (Nat.add_le_add_right (socleStepTime_le D D h) 6) 6)
  omega

/-- `SocleFiltrationW.time` is monotone in the number of generators. -/
theorem socleFiltrationTime_le {NG NG' : ℕ} (D NH : ℕ) (h : NG ≤ NG') :
    SocleFiltrationW.time D NG NH ≤ SocleFiltrationW.time D NG' NH := by
  unfold SocleFiltrationW.time
  have := socleChainTime_le D h
  omega

/-- `StabTestW.time` is monotone in the number of generators. -/
theorem stabTestTime_le (C : MembershipCode O) {s s' : ℕ} (N np : ℕ) (h : s ≤ s') :
    RadicalRemovalW.StabTestW.time C N s np ≤ RadicalRemovalW.StabTestW.time C N s' np := by
  unfold RadicalRemovalW.StabTestW.time PruneW.time PruneW.bodyTime
  have h1 := citedPolyBound_le_of_le C.c (Nat.add_le_add_left h N)
  have h2 := Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_right h1 18) 2)
  omega

/-- `StabTestW.alloc` is monotone in the number of generators. -/
theorem stabTestAlloc_le (C : MembershipCode O) {s s' : ℕ} (N np : ℕ) (h : s ≤ s') :
    RadicalRemovalW.StabTestW.alloc C N s np ≤ RadicalRemovalW.StabTestW.alloc C N s' np := by
  unfold RadicalRemovalW.StabTestW.alloc PruneW.alloc
  have h1 := citedPolyBound_le_of_le C.c (Nat.add_le_add_left h N)
  omega

/-- `SearchW.time` is monotone in the number of radical generators. -/
theorem searchTime_le (C : MembershipCode O) {s s' : ℕ} (D : ℕ) (h : s ≤ s') :
    RadicalRemovalW.SearchW.time C D s ≤ RadicalRemovalW.SearchW.time C D s' := by
  unfold RadicalRemovalW.SearchW.time RadicalRemovalW.SearchW.bodyTime
  have := Nat.mul_le_mul_left (RadicalRemovalW.SearchW.count D) (Nat.add_le_add_right
    (Nat.add_le_add_right (stabTestTime_le C (RadicalRemovalW.SearchW.deg D) 6 h) 60) 2)
  omega

/-- `SearchW.alloc` is monotone in the number of radical generators. -/
theorem searchAlloc_le (C : MembershipCode O) {s s' : ℕ} (D : ℕ) (h : s ≤ s') :
    RadicalRemovalW.SearchW.alloc C D s ≤ RadicalRemovalW.SearchW.alloc C D s' := by
  unfold RadicalRemovalW.SearchW.alloc
  have := stabTestAlloc_le C (RadicalRemovalW.SearchW.deg D) 6 h
  omega

end Mono

/-! ### The register file of `RemoveRadicalW` -/

section Regs

open Algorithm

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The bank of the routines: register `j` of a routine with `k ≤ 226 + (CP.r + CM.r)` registers
is register `32 + j`. -/
def rb (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {k : ℕ}
    (hk : k ≤ 226 + (CP.r + CM.r)) (j : Fin k) : Fin (258 + (CP.r + CM.r)) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem rb_injective (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {k : ℕ}
    (hk : k ≤ 226 + (CP.r + CM.r)) : (rb CP CM hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [rb] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem rb_ne (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {k : ℕ}
    (hk : k ≤ 226 + (CP.r + CM.r)) (j : Fin k) (i : Fin (258 + (CP.r + CM.r)))
    (hi : i.val < 32) : rb CP CM hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [rb] at this
  omega

/-- A routine with 8 registers fits the bank. -/
theorem h8 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    8 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 10 registers fits the bank. -/
theorem h10 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    10 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 13 registers fits the bank. -/
theorem h13 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    13 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 23 registers fits the bank. -/
theorem h23 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    23 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 42 registers fits the bank. -/
theorem h42 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    42 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 50 registers fits the bank. -/
theorem h50 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    50 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 74 registers fits the bank. -/
theorem h74 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    74 ≤ 226 + (CP.r + CM.r) := by omega
/-- A routine with 100 registers fits the bank. -/
theorem h100 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    100 ≤ 226 + (CP.r + CM.r) := by omega
/-- `RadicalGensW` fits the bank. -/
theorem hRad (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    66 + (CP.r + CM.r) ≤ 226 + (CP.r + CM.r) := by omega
/-- `SearchW` fits the bank. -/
theorem hSearch (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    40 + (96 + OrderW.bk CM) ≤ 226 + (CP.r + CM.r) := by unfold OrderW.bk; omega
/-- `ChainRepsW` fits the bank. -/
theorem hChain (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    32 + (178 + OrderW.bk CM) ≤ 226 + (CP.r + CM.r) := by unfold OrderW.bk; omega

variable {CP : QuotientSolvableRadicalCode P16} {CM : MembershipCode O}

/-- Input: the generators `S` (`GLListAt`; preserved). -/
abbrev pS : Fin (258 + (CP.r + CM.r)) := ⟨0, by omega⟩
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin (258 + (CP.r + CM.r)) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (258 + (CP.r + CM.r)) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (258 + (CP.r + CM.r)) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (258 + (CP.r + CM.r)) := ⟨4, by omega⟩
/-- Output: `1` if `removeRadical` returns a result and `0` otherwise. -/
abbrev flag : Fin (258 + (CP.r + CM.r)) := ⟨5, by omega⟩
/-- Output: the generators of `H` (`GLPairListAt`). -/
abbrev resH : Fin (258 + (CP.r + CM.r)) := ⟨6, by omega⟩
/-- Output: the transversal (`GLPairListAt`). -/
abbrev resT : Fin (258 + (CP.r + CM.r)) := ⟨7, by omega⟩
/-- Output: the generators of `H` (`GLListAt`). -/
abbrev resHL : Fin (258 + (CP.r + CM.r)) := ⟨8, by omega⟩
/-- Output: the transversal (`GLListAt`). -/
abbrev resTL : Fin (258 + (CP.r + CM.r)) := ⟨9, by omega⟩
/-- `3^d`. -/
abbrev n3 : Fin (258 + (CP.r + CM.r)) := ⟨10, by omega⟩
/-- `2^d`. -/
abbrev n2 : Fin (258 + (CP.r + CM.r)) := ⟨11, by omega⟩
/-- The degree `3^d + (3^d + 2^d)` of the combined action. -/
abbrev nn : Fin (258 + (CP.r + CM.r)) := ⟨12, by omega⟩
/-- `S.map permOf3` (`PermListAt`). -/
abbrev p3S : Fin (258 + (CP.r + CM.r)) := ⟨13, by omega⟩
/-- `S.map permOf2` (`PermListAt`). -/
abbrev p2S : Fin (258 + (CP.r + CM.r)) := ⟨14, by omega⟩
/-- `(radicalGens O P16 S).map permOf3` (`PermListAt`). -/
abbrev p3R : Fin (258 + (CP.r + CM.r)) := ⟨15, by omega⟩
/-- `(radicalGens O P16 S).map permOf2` (`PermListAt`). -/
abbrev p2R : Fin (258 + (CP.r + CM.r)) := ⟨16, by omega⟩
/-- `Socle.mod3List (radicalGens O P16 S)` (`Mat3ListAt`). -/
abbrev pM3 : Fin (258 + (CP.r + CM.r)) := ⟨17, by omega⟩
/-- The number of radical generators. -/
abbrev nR : Fin (258 + (CP.r + CM.r)) := ⟨18, by omega⟩
/-- The stored socle chain (`ChainAt`). -/
abbrev pD : Fin (258 + (CP.r + CM.r)) := ⟨19, by omega⟩
/-- Its `basisInv` (`Mat3At`). -/
abbrev pI : Fin (258 + (CP.r + CM.r)) := ⟨20, by omega⟩
/-- The combined images of the radical generators (`PermListAt`). -/
abbrev pCR : Fin (258 + (CP.r + CM.r)) := ⟨21, by omega⟩
/-- The combined images of `S` (`PermListAt`). -/
abbrev pCS : Fin (258 + (CP.r + CM.r)) := ⟨22, by omega⟩
/-- The index of the passing point. -/
abbrev zidx : Fin (258 + (CP.r + CM.r)) := ⟨23, by omega⟩
/-- `1` if a point passes the stabilizer test. -/
abbrev found : Fin (258 + (CP.r + CM.r)) := ⟨24, by omega⟩
/-- The six points (a word array). -/
abbrev pPts : Fin (258 + (CP.r + CM.r)) := ⟨25, by omega⟩
/-- Constant one. -/
abbrev one : Fin (258 + (CP.r + CM.r)) := ⟨26, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (258 + (CP.r + CM.r)) := ⟨27, by omega⟩
/-- Bank register `PowsW.dd`. -/
abbrev wDd : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `PowsW.n3`. -/
abbrev wN3 : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `PowsW.n2`. -/
abbrev wN2 : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩
/-- Bank register `PowsW.nn`. -/
abbrev wNn : Fin (258 + (CP.r + CM.r)) := ⟨35, by omega⟩
/-- Bank register `PermOf3ListW.pl`. -/
abbrev aPl : Fin (258 + (CP.r + CM.r)) := ⟨64, by omega⟩
/-- Bank register `PermOf3ListW.beta`. -/
abbrev aBeta : Fin (258 + (CP.r + CM.r)) := ⟨65, by omega⟩
/-- Bank register `PermOf3ListW.frontier`. -/
abbrev aFr : Fin (258 + (CP.r + CM.r)) := ⟨66, by omega⟩
/-- Bank register `PermOf3ListW.res`. -/
abbrev aRes : Fin (258 + (CP.r + CM.r)) := ⟨67, by omega⟩
/-- Bank register `PermOf2ListW.pl`. -/
abbrev bPl : Fin (258 + (CP.r + CM.r)) := ⟨73, by omega⟩
/-- Bank register `PermOf2ListW.frontier`. -/
abbrev bFr : Fin (258 + (CP.r + CM.r)) := ⟨74, by omega⟩
/-- Bank register `PermOf2ListW.res`. -/
abbrev bRes : Fin (258 + (CP.r + CM.r)) := ⟨75, by omega⟩
/-- Bank register `RadicalGensW.p3`. -/
abbrev cP3 : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `RadicalGensW.p2`. -/
abbrev cP2 : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `RadicalGensW.n2r`. -/
abbrev cN2 : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩
/-- Bank register `RadicalGensW.beta`. -/
abbrev cBeta : Fin (258 + (CP.r + CM.r)) := ⟨35, by omega⟩
/-- Bank register `RadicalGensW.half`. -/
abbrev cHalf : Fin (258 + (CP.r + CM.r)) := ⟨36, by omega⟩
/-- Bank register `RadicalGensW.frontier`. -/
abbrev cFr : Fin (258 + (CP.r + CM.r)) := ⟨37, by omega⟩
/-- Bank register `RadicalGensW.r3`. -/
abbrev cR3 : Fin (258 + (CP.r + CM.r)) := ⟨38, by omega⟩
/-- Bank register `RadicalGensW.r2`. -/
abbrev cR2 : Fin (258 + (CP.r + CM.r)) := ⟨39, by omega⟩
/-- Bank register `Mat3ListW.q3`. -/
abbrev eQ3 : Fin (258 + (CP.r + CM.r)) := ⟨44, by omega⟩
/-- Bank register `Mat3ListW.dim`. -/
abbrev eDim : Fin (258 + (CP.r + CM.r)) := ⟨45, by omega⟩
/-- Bank register `Mat3ListW.frontier`. -/
abbrev eFr : Fin (258 + (CP.r + CM.r)) := ⟨46, by omega⟩
/-- Bank register `Mat3ListW.res`. -/
abbrev eRes : Fin (258 + (CP.r + CM.r)) := ⟨47, by omega⟩
/-- Bank register `SocleFiltrationW.pG`. -/
abbrev sPG : Fin (258 + (CP.r + CM.r)) := ⟨122, by omega⟩
/-- Bank register `SocleFiltrationW.ng`. -/
abbrev sNg : Fin (258 + (CP.r + CM.r)) := ⟨123, by omega⟩
/-- Bank register `SocleFiltrationW.pH`. -/
abbrev sPH : Fin (258 + (CP.r + CM.r)) := ⟨124, by omega⟩
/-- Bank register `SocleFiltrationW.nh`. -/
abbrev sNh : Fin (258 + (CP.r + CM.r)) := ⟨125, by omega⟩
/-- Bank register `SocleFiltrationW.dim`. -/
abbrev sDim : Fin (258 + (CP.r + CM.r)) := ⟨126, by omega⟩
/-- Bank register `SocleFiltrationW.fr`. -/
abbrev sFr : Fin (258 + (CP.r + CM.r)) := ⟨127, by omega⟩
/-- Bank register `SocleFiltrationW.res`. -/
abbrev sRes : Fin (258 + (CP.r + CM.r)) := ⟨128, by omega⟩
/-- Bank register `SocleFiltrationW.pI`. -/
abbrev sPI : Fin (258 + (CP.r + CM.r)) := ⟨129, by omega⟩
/-- Bank register `CombListW.q3`. -/
abbrev kQ3 : Fin (258 + (CP.r + CM.r)) := ⟨92, by omega⟩
/-- Bank register `CombListW.q2`. -/
abbrev kQ2 : Fin (258 + (CP.r + CM.r)) := ⟨93, by omega⟩
/-- Bank register `CombListW.pD`. -/
abbrev kPD : Fin (258 + (CP.r + CM.r)) := ⟨94, by omega⟩
/-- Bank register `CombListW.pI`. -/
abbrev kPI : Fin (258 + (CP.r + CM.r)) := ⟨95, by omega⟩
/-- Bank register `CombListW.dim`. -/
abbrev kDim : Fin (258 + (CP.r + CM.r)) := ⟨96, by omega⟩
/-- Bank register `CombListW.frontier`. -/
abbrev kFr : Fin (258 + (CP.r + CM.r)) := ⟨97, by omega⟩
/-- Bank register `CombListW.res`. -/
abbrev kRes : Fin (258 + (CP.r + CM.r)) := ⟨98, by omega⟩
/-- Bank register `SearchW.pL`. -/
abbrev qPL : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `SearchW.nd`. -/
abbrev qNd : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `SearchW.beta`. -/
abbrev qBeta : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩
/-- Bank register `SearchW.half`. -/
abbrev qHalf : Fin (258 + (CP.r + CM.r)) := ⟨35, by omega⟩
/-- Bank register `SearchW.frontier`. -/
abbrev qFr : Fin (258 + (CP.r + CM.r)) := ⟨36, by omega⟩
/-- Bank register `SearchW.found`. -/
abbrev qFound : Fin (258 + (CP.r + CM.r)) := ⟨37, by omega⟩
/-- Bank register `SearchW.zidx`. -/
abbrev qZidx : Fin (258 + (CP.r + CM.r)) := ⟨38, by omega⟩
/-- Bank register `SixPtsW.tt`. -/
abbrev xTt : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `SixPtsW.n3`. -/
abbrev xN3 : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `SixPtsW.n2`. -/
abbrev xN2 : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩
/-- Bank register `SixPtsW.frontier`. -/
abbrev xFr : Fin (258 + (CP.r + CM.r)) := ⟨35, by omega⟩
/-- Bank register `SixPtsW.res`. -/
abbrev xRes : Fin (258 + (CP.r + CM.r)) := ⟨36, by omega⟩
/-- Bank register `ChainRepsW.pS`. -/
abbrev yPS : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `ChainRepsW.pSc`. -/
abbrev yPSc : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `ChainRepsW.nn`. -/
abbrev yNn : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩
/-- Bank register `ChainRepsW.pts`. -/
abbrev yPts : Fin (258 + (CP.r + CM.r)) := ⟨35, by omega⟩
/-- Bank register `ChainRepsW.np`. -/
abbrev yNp : Fin (258 + (CP.r + CM.r)) := ⟨36, by omega⟩
/-- Bank register `ChainRepsW.dd`. -/
abbrev yDd : Fin (258 + (CP.r + CM.r)) := ⟨37, by omega⟩
/-- Bank register `ChainRepsW.beta`. -/
abbrev yBeta : Fin (258 + (CP.r + CM.r)) := ⟨38, by omega⟩
/-- Bank register `ChainRepsW.half`. -/
abbrev yHalf : Fin (258 + (CP.r + CM.r)) := ⟨39, by omega⟩
/-- Bank register `ChainRepsW.frontier`. -/
abbrev yFr : Fin (258 + (CP.r + CM.r)) := ⟨40, by omega⟩
/-- Bank register `ChainRepsW.resH`. -/
abbrev yResH : Fin (258 + (CP.r + CM.r)) := ⟨41, by omega⟩
/-- Bank register `ChainRepsW.resT`. -/
abbrev yResT : Fin (258 + (CP.r + CM.r)) := ⟨42, by omega⟩
/-- Bank register `PairFstListW.pl`. -/
abbrev zPl : Fin (258 + (CP.r + CM.r)) := ⟨32, by omega⟩
/-- Bank register `PairFstListW.frontier`. -/
abbrev zFr : Fin (258 + (CP.r + CM.r)) := ⟨33, by omega⟩
/-- Bank register `PairFstListW.res`. -/
abbrev zRes : Fin (258 + (CP.r + CM.r)) := ⟨34, by omega⟩

end Regs

/-! ### The program -/

section Program

open Algorithm

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- Stage 1: the constants, the powers (`PowsW`), `S.map permOf3` (`PermOf3ListW`) and
`S.map permOf2` (`PermOf2ListW`). -/
def stage1 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  one ← #1; zero ← #0;
  wDd ← dd; ⟪PowsW.program.rename (rb CP CM (h8 CP CM))⟫; n3 ← wN3; n2 ← wN2; nn ← wNn;
  aPl ← pS; aBeta ← beta; aFr ← frontier;
  ⟪PermOf3ListW.program.rename (rb CP CM (h42 CP CM))⟫; p3S ← aRes; frontier ← aFr;
  bPl ← pS; bFr ← frontier;
  ⟪RadicalRemovalW.PermOf2ListW.program.rename (rb CP CM (h50 CP CM))⟫; p2S ← bRes;
  frontier ← bFr ]

/-- Stage 2: the radical generators as permutations (`RadicalGensW`). -/
def stage2 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  cP3 ← p3S; cP2 ← p2S; cN2 ← n2; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪(RadicalRemovalW.RadicalGensW.program CP CM).rename (rb CP CM (hRad CP CM))⟫; p3R ← cR3;
  p2R ← cR2; frontier ← cFr ]

/-- Stage 3a: the reductions modulo 3 of the radical generators (`Mat3ListW`) and the socle
filtration with no further matrices (`SocleFiltrationW`). -/
def stage3a (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  eQ3 ← p3R; eDim ← dd; eFr ← frontier;
  ⟪RadicalRemovalW.Mat3ListW.program.rename (rb CP CM (h23 CP CM))⟫; pM3 ← eRes;
  frontier ← eFr; nR ← *p3R;
  sPG ← pM3; sNg ← nR; sPH ← frontier; sNh ← zero; sDim ← dd; sFr ← frontier;
  ⟪SocleFiltrationW.program.rename (rb CP CM (h100 CP CM))⟫; pD ← sRes; pI ← sPI;
  frontier ← sFr ]

/-- Stage 3b: the combined images of the radical generators and of `S` (`CombListW`). -/
def stage3b (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  kQ3 ← p3R; kQ2 ← p2R; kPD ← pD; kPI ← pI; kDim ← dd; kFr ← frontier;
  ⟪RadicalRemovalW.CombListW.program.rename (rb CP CM (h74 CP CM))⟫; pCR ← kRes;
  frontier ← kFr;
  kQ3 ← p3S; kQ2 ← p2S; kPD ← pD; kPI ← pI; kDim ← dd; kFr ← frontier;
  ⟪RadicalRemovalW.CombListW.program.rename (rb CP CM (h74 CP CM))⟫; pCS ← kRes;
  frontier ← kFr ]

/-- Stage 4: the search (`SearchW`). -/
def stage4 (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  qPL ← pCR; qNd ← dd; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(RadicalRemovalW.SearchW.program CM).rename (rb CP CM (hSearch CP CM))⟫; found ← qFound;
  zidx ← qZidx; frontier ← qFr ]

/-- Stage 5a, after a successful search: the six points (`SixPtsW`), and the generators of `H`
and the transversal (`ChainRepsW`). -/
def stage5a (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  xTt ← zidx; xN3 ← n3; xN2 ← n2; xFr ← frontier;
  ⟪SixPtsW.program.rename (rb CP CM (h13 CP CM))⟫; pPts ← xRes; frontier ← xFr;
  yPS ← pS; yPSc ← pCS; yNn ← nn; yPts ← pPts; yNp ← #6; yDd ← dd; yBeta ← beta;
  yHalf ← half; yFr ← frontier;
  ⟪(RadicalRemovalW.ChainRepsW.program CM).rename (rb CP CM (hChain CP CM))⟫; resH ← yResH;
  resT ← yResT; frontier ← yFr ]

/-- Stage 5b: the matrices of both outputs (`PairFstListW`), and the flag. -/
def stage5b (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  zPl ← resH; zFr ← frontier; ⟪PairFstListW.program.rename (rb CP CM (h10 CP CM))⟫;
  resHL ← zRes; frontier ← zFr;
  zPl ← resT; zFr ← frontier; ⟪PairFstListW.program.rename (rb CP CM (h10 CP CM))⟫;
  resTL ← zRes; frontier ← zFr; flag ← one ]

/-- **Lemma 9 on the word RAM** (refines `removeRadical O P16 S` exactly). -/
def program (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) :
    Code .standard (258 + (CP.r + CM.r)) := ram[
  ⟪stage1 CP CM⟫; ⟪stage2 CP CM⟫; ⟪stage3a CP CM⟫; ⟪stage3b CP CM⟫; ⟪stage4 CP CM⟫;
  if found = one then [ ⟪stage5a CP CM⟫; ⟪stage5b CP CM⟫ ] else [ flag ← zero ] ]

end Program

/-! ### Stage 1 -/

section Stage1

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The cells allocated by stage 1, for dimension `d` and `s` generators. -/
def s1Alloc (d s : ℕ) : ℕ := PermOf3ListW.alloc s d + RadicalRemovalW.PermOf2ListW.alloc s d

/-- The instruction bound of stage 1, for dimension `d`, `s` generators and digit bound `L`. -/
def s1Time (d s L : ℕ) : ℕ :=
  PowsW.time d + PermOf3ListW.time s d L + RadicalRemovalW.PermOf2ListW.time s d + 20

/-- **The state after stage 1** from `x` (initial frontier `f`). -/
structure S1Post (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (S : List (GL (Fin d) ℤ)) (f : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ one → i ≠ zero → i ≠ n3 →
    i ≠ n2 → i ≠ nn → i ≠ p3S → i ≠ p2S → i ≠ frontier → y.regs i = x.regs i
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  n3_eq : y.regs n3 = 3 ^ d
  n2_eq : y.regs n2 = 2 ^ d
  nn_eq : y.regs nn = 3 ^ d + (3 ^ d + 2 ^ d)
  p3 : PermListAt w y.mem (y.regs p3S) (S.map permOf3) (y.regs frontier)
  p2 : PermListAt w y.mem (y.regs p2S) (S.map permOf2) (y.regs frontier)
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + s1Alloc d S.length
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 1.** -/
theorem stage1_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (258 + (CP.r + CM.r))) {d L f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hS : GLListAt w x.mem (x.regs pS) S f)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hdeg : Fits w (3 ^ d + (3 ^ d + 2 ^ d))) (hfit : Fits w (f + s1Alloc d S.length)) :
    ∃ y, ExecWithin w (stage1 CP CM) x y (s1Time d S.length L) ∧ S1Post CP CM w x S f y := by
  have hal : s1Alloc d S.length =
      PermOf3ListW.alloc S.length d + RadicalRemovalW.PermOf2ListW.alloc S.length d := rfl
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have f₁ : Fits w 1 := hdeg.of_le (by omega)
  have f₀ : Fits w 0 := f₁.of_le (by omega)
  unfold stage1
  wram_exec [hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ one → r ≠ zero →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ wDd := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    subst hx₁
    wram_simp
  -- the powers
  wram_call (PowsW.exec (x₁.comap (rb CP CM (h8 CP CM))) (d := d)
      (by show x₁.regs wDd = d; subst hx₁; wram_simp [hdd]) hdeg)
    renamed (rb_injective CP CM (h8 CP CM)) with y₁ ⟨⟨hn3₁, hn2₁, hnn₁, hm₁, -⟩, hout₁⟩
  have hn3₁' : y₁.regs wN3 = 3 ^ d := hn3₁
  have hn2₁' : y₁.regs wN2 = 2 ^ d := hn2₁
  have hnn₁' : y₁.regs wNn = 3 ^ d + (3 ^ d + 2 ^ d) := hnn₁
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (h8 CP CM) q r hr
  have m₁ : y₁.mem = x.mem := by rw [hm₁, em₁]
  have y₁pS : y₁.regs pS = x.regs pS := by
    rw [k₁ pS (by simp), g₁ pS (by simp) (by simp) (by simp)]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by simp), g₁ beta (by simp) (by simp) (by simp), hbeta]
  have y₁fr : y₁.regs frontier = f := by
    rw [k₁ frontier (by simp), g₁ frontier (by simp) (by simp) (by simp), hf]
  wram_exec [hn3₁', hn2₁', hnn₁', y₁pS, y₁beta, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ n3 → r ≠ n2 → r ≠ nn →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ aPl := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    have n₂ : r ≠ aBeta := Fin.ne_of_val_ne (by show r.val ≠ 65; omega)
    have n₃ : r ≠ aFr := Fin.ne_of_val_ne (by show r.val ≠ 66; omega)
    subst hx₂
    wram_simp
  -- `S.map permOf3`
  wram_call (PermOf3ListW.exec (x₂.comap (rb CP CM (h42 CP CM))) (d := d) (S := S) (f := f)
      (L := L)
      (by show x₂.regs aBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs aFr = f; subst hx₂; wram_simp)
      (by show GLListAt w x₂.mem (x₂.regs aPl) S f
          rw [em₂, m₁, show x₂.regs aPl = x.regs pS by subst hx₂; wram_simp]; exact hS)
      hL (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h42 CP CM)) with y₂ ⟨⟨hres₂, hP₂, hlo₂, hhi₂, hmem₂, -, -⟩,
      hout₂⟩
  have hres₂' : y₂.regs aRes = f := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs aFr = v := ⟨_, rfl⟩
  have hP₂' : PermListAt w y₂.mem f (S.map permOf3) F₂ := by rw [← hF₂]; exact hP₂
  have hlo₂' : f + 1 + S.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + PermOf3ListW.alloc S.length d := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rb_ne CP CM (h42 CP CM) q r hr
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₂, m₁]
  have y₂pS : y₂.regs pS = x.regs pS := by
    rw [k₂ pS (by simp), g₂ pS (by simp) (by simp) (by simp) (by simp), y₁pS]
  wram_exec [hres₂', hF₂, y₂pS]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ p3S → r ≠ frontier →
      x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPl := Fin.ne_of_val_ne (by show r.val ≠ 73; omega)
    have n₂ : r ≠ bFr := Fin.ne_of_val_ne (by show r.val ≠ 74; omega)
    subst hx₃
    wram_simp
  -- `S.map permOf2`
  wram_call (RadicalRemovalW.PermOf2ListW.exec hw (x₃.comap (rb CP CM (h50 CP CM))) (d := d)
      (S := S) (f := F₂)
      (by show x₃.regs bFr = F₂; subst hx₃; wram_simp)
      (by show GLListAt w x₃.mem (x₃.regs bPl) S F₂
          rw [em₃, show x₃.regs bPl = x.regs pS by subst hx₃; wram_simp]
          exact (hS.mono_mem m₂).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h50 CP CM)) with y₃ ⟨⟨hres₃, hP₃, hlo₃, hhi₃, hmem₃, -⟩, hout₃⟩
  have hres₃' : y₃.regs bRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs bFr = v := ⟨_, rfl⟩
  have hP₃' : PermListAt w y₃.mem F₂ (S.map permOf2) F₃ := by rw [← hF₃]; exact hP₃
  have hlo₃' : F₂ + 1 + S.length ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + RadicalRemovalW.PermOf2ListW.alloc S.length d := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => rb_ne CP CM (h50 CP CM) q r hr
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  wram_exec [hres₃', hF₃]
  refine ⟨by unfold s1Time; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₃ i hi, g₃ i hi h₆ h₈, k₂ i hi, g₂ i hi h₃ h₄ h₅, k₁ i hi, g₁ i hi h₁ h₂]
  · wram_simp
    rw [k₃ one (by simp), g₃ one (by simp) (by simp) (by simp), k₂ one (by simp),
      g₂ one (by simp) (by simp) (by simp) (by simp), k₁ one (by simp)]
    subst hx₁; wram_simp
  · wram_simp
    rw [k₃ zero (by simp), g₃ zero (by simp) (by simp) (by simp), k₂ zero (by simp),
      g₂ zero (by simp) (by simp) (by simp) (by simp), k₁ zero (by simp)]
    subst hx₁; wram_simp
  · wram_simp
    rw [k₃ n3 (by simp), g₃ n3 (by simp) (by simp) (by simp), k₂ n3 (by simp)]
    subst hx₂; wram_simp
  · wram_simp
    rw [k₃ n2 (by simp), g₃ n2 (by simp) (by simp) (by simp), k₂ n2 (by simp)]
    subst hx₂; wram_simp
  · wram_simp
    rw [k₃ nn (by simp), g₃ nn (by simp) (by simp) (by simp), k₂ nn (by simp)]
    subst hx₂; wram_simp
  · wram_simp
    rw [k₃ p3S (by simp)]
    subst hx₃; wram_simp
    exact (hP₂'.mono_mem m₃).mono (by omega)
  · wram_simp
    exact hP₃'
  · wram_simp
    rw [hmem₃ c (by omega), em₃, m₂ c hc]

end Stage1

/-! ### Stage 2 -/

section Stage2

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- **The state after stage 2** from `x` (frontier `F` before it). -/
structure S2Post (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (S : List (GL (Fin d) ℤ)) (F : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ p3R → i ≠ p2R → i ≠ frontier →
    y.regs i = x.regs i
  p3 : PermListAt w y.mem (y.regs p3R) ((radicalGens O P16 S).map permOf3) (y.regs frontier)
  p2 : PermListAt w y.mem (y.regs p2R) ((radicalGens O P16 S).map permOf2) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + RadicalRemovalW.RadicalGensW.alloc CP CM d S.length
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 2.** -/
theorem stage2_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (258 + (CP.r + CM.r))) {d F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hn2 : x.regs n2 = 2 ^ d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hS3 : PermListAt w x.mem (x.regs p3S) (S.map permOf3) F)
    (hS2 : PermListAt w x.mem (x.regs p2S) (S.map permOf2) F)
    (hfit : Fits w (F + RadicalRemovalW.RadicalGensW.alloc CP CM d S.length)) :
    ∃ y, ExecWithin w (stage2 CP CM) x y (RadicalRemovalW.RadicalGensW.time CP CM d S.length + 10) ∧
      S2Post (O := O) CP CM w x S F y := by
  unfold stage2
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ cP3 := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ cP2 := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ cN2 := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ cBeta := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₅ : r ≠ cHalf := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₆ : r ≠ cFr := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    subst hx₁
    wram_simp
  wram_call (RadicalRemovalW.RadicalGensW.exec (O := O) CP CM hw
      (x₁.comap (rb CP CM (hRad CP CM))) (D := d) (f := F) (S := S)
      (by show x₁.regs cFr = F; subst hx₁; wram_simp [hf])
      (by show x₁.regs cN2 = 2 ^ d; subst hx₁; wram_simp [hn2])
      (by show x₁.regs cBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs cHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs cP3) (S.map permOf3) F
          rw [em₁, show x₁.regs cP3 = x.regs p3S by subst hx₁; wram_simp]; exact hS3)
      (by show PermListAt w x₁.mem (x₁.regs cP2) (S.map permOf2) F
          rw [em₁, show x₁.regs cP2 = x.regs p2S by subst hx₁; wram_simp]; exact hS2)
      hfit)
    renamed (rb_injective CP CM (hRad CP CM)) with y₁
      ⟨⟨hR3, hR2, hlo3, -, hhi, hmem, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs cFr = v := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ v, y₁.regs cR3 = v := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ v, y₁.regs cR2 = v := ⟨_, rfl⟩
  have hR3' : PermListAt w y₁.mem A₃ ((radicalGens O P16 S).map permOf3) F₁ := by
    rw [← hA₃, ← hF₁]; exact hR3
  have hR2' : PermListAt w y₁.mem A₂ ((radicalGens O P16 S).map permOf2) F₁ := by
    rw [← hA₂, ← hF₁]; exact hR2
  have hlo3' : F ≤ A₃ := by rw [← hA₃]; exact hlo3
  have hhi' : F₁ ≤ F + RadicalRemovalW.RadicalGensW.alloc CP CM d S.length := by
    rw [← hF₁]; exact hhi
  have hA3F := hR3'.1
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (hRad CP CM) q r hr
  wram_exec [hA₃, hA₂, hF₁]
  refine ⟨fun i hi h₁ h₂ h₃ => ?_, by wram_simp; exact hR3', by wram_simp; exact hR2',
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩
  · wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    rw [hmem c hc, em₁]

end Stage2

/-! ### Stage 3a -/

section Stage3a

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The cells allocated by stage 3a, for dimension `d` and `r` radical generators. -/
def s3aAlloc (d r : ℕ) : ℕ := RadicalRemovalW.Mat3ListW.alloc r d + SocleFiltrationW.alloc d 0

/-- The instruction bound of stage 3a. -/
def s3aTime (d r : ℕ) : ℕ :=
  RadicalRemovalW.Mat3ListW.time r d + SocleFiltrationW.time d r 0 + 20

/-- **The state after stage 3a** from `x` (frontier `F` before it), for radical generators
`Rg`. -/
structure S3aPost (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (Rg : List (GL (Fin d) ℤ)) (F : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pM3 → i ≠ nR → i ≠ pD → i ≠ pI →
    i ≠ frontier → y.regs i = x.regs i
  chain : ChainAt y.mem (y.regs pD) (Socle.mod3List Rg)
  chainF : y.regs pD + d + 1 + d ≤ y.regs frontier
  inv : Mat3At y.mem (y.regs pI) (Socle.basisInv (Socle.mod3List Rg))
  invF : y.regs pI + d * d ≤ y.regs frontier
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + s3aAlloc d Rg.length
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 3a.** -/
theorem stage3a_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (x : Data (258 + (CP.r + CM.r))) {d F : ℕ} {Rg : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hzero : x.regs zero = 0)
    (hR3 : PermListAt w x.mem (x.regs p3R) (Rg.map permOf3) F)
    (hfit : Fits w (F + s3aAlloc d Rg.length)) :
    ∃ y, ExecWithin w (stage3a CP CM) x y (s3aTime d Rg.length) ∧ S3aPost CP CM x Rg F y := by
  have hal : s3aAlloc d Rg.length =
      RadicalRemovalW.Mat3ListW.alloc Rg.length d + SocleFiltrationW.alloc d 0 := rfl
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have hR3F := hR3.1
  have hR3len := hR3.2.1
  rw [List.length_map] at hR3F hR3len
  have hml : (Socle.mod3List Rg).length = Rg.length := List.length_map _
  unfold stage3a
  wram_exec [hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ eQ3 := Fin.ne_of_val_ne (by show r.val ≠ 44; omega)
    have n₂ : r ≠ eDim := Fin.ne_of_val_ne (by show r.val ≠ 45; omega)
    have n₃ : r ≠ eFr := Fin.ne_of_val_ne (by show r.val ≠ 46; omega)
    subst hx₁
    wram_simp
  -- the reductions modulo 3
  wram_call (RadicalRemovalW.Mat3ListW.exec (x₁.comap (rb CP CM (h23 CP CM))) (w := w)
      (D := d) (f := F) (L := Rg)
      (by show x₁.regs eFr = F; subst hx₁; wram_simp)
      (by show x₁.regs eDim = d; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs eQ3) (Rg.map permOf3) F
          rw [em₁, show x₁.regs eQ3 = x.regs p3R by subst hx₁; wram_simp]; exact hR3)
      (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h23 CP CM)) with y₁ ⟨⟨hres₁, hM₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs eRes = F := hres₁
  have hfr₁' : y₁.regs eFr = F + Rg.length * (d * d) := hfr₁
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (h23 CP CM) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁p3R : y₁.regs p3R = x.regs p3R := by rw [k₁ p3R (by simp), g₁ p3R (by simp)]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp), hdd]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), g₁ zero (by simp), hzero]
  have hlen₁ : y₁.mem (x.regs p3R) = Rg.length := by rw [m₁ _ (by omega), hR3len]
  wram_exec [hres₁', hfr₁', y₁p3R, hlen₁, y₁zero, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ pM3 → r ≠ frontier → r ≠ nR →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ sPG := Fin.ne_of_val_ne (by show r.val ≠ 122; omega)
    have n₂ : r ≠ sNg := Fin.ne_of_val_ne (by show r.val ≠ 123; omega)
    have n₃ : r ≠ sPH := Fin.ne_of_val_ne (by show r.val ≠ 124; omega)
    have n₄ : r ≠ sNh := Fin.ne_of_val_ne (by show r.val ≠ 125; omega)
    have n₅ : r ≠ sDim := Fin.ne_of_val_ne (by show r.val ≠ 126; omega)
    have n₆ : r ≠ sFr := Fin.ne_of_val_ne (by show r.val ≠ 127; omega)
    subst hx₂
    wram_simp
  set F₁ := F + Rg.length * (d * d) with hF₁
  have hle : F₁ + SocleFiltrationW.alloc d 0 ≤ F + s3aAlloc d Rg.length := by
    simp only [s3aAlloc, RadicalRemovalW.Mat3ListW.alloc, hF₁]
    omega
  have hfitS : Fits w (F₁ + SocleFiltrationW.alloc d ([] : List (Matrix (Fin d) (Fin d)
      (ZMod 3))).length) := hfit.of_le (by simpa only [List.length_nil] using hle)
  -- the socle filtration (no further matrices)
  wram_call (SocleFiltrationW.exec (x₂.comap (rb CP CM (h100 CP CM))) (w := w) (D := d)
      (gens := Socle.mod3List Rg) (hs := []) (PG := F) (PH := F₁) (F := F₁)
      (by show x₂.regs sPG = F; subst hx₂; wram_simp)
      (by show x₂.regs sNg = _; subst hx₂; wram_simp [hml])
      (by show x₂.regs sPH = F₁; subst hx₂; wram_simp)
      (by show x₂.regs sNh = _; subst hx₂; wram_simp; rfl)
      (by show x₂.regs sDim = d; subst hx₂; wram_simp)
      (by show x₂.regs sFr = F₁; subst hx₂; wram_simp)
      (by show Mat3ListAt x₂.mem F (Socle.mod3List Rg); rw [em₂]; exact hM₁)
      (by rw [hml])
      (by rw [hml]; have := Nat.le_mul_self d; omega)
      (fun a ha => absurd ha (Nat.not_lt_zero _))
      (by simp)
      (by simp)
      hfitS)
    renamed (rb_injective CP CM (h100 CP CM)) with y₂
      ⟨⟨hres₂, hC₂, hpI₂, hI₂, -, -, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs sRes = F₁ := hres₂
  have hpI₂' : y₂.regs sPI = F₁ + 2 * d + 1 := hpI₂
  have hfr₂' : y₂.regs sFr = F₁ + 2 * d + 1 + d * d + [].length * (d * d) := hfr₂
  simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hfr₂'
  have k₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rb_ne CP CM (h100 CP CM) q r hr
  wram_exec [hres₂', hpI₂', hfr₂']
  have hSA : SocleFiltrationW.alloc d 0 = 7 * d + d * d + 0 * (d * d) + 3 ^ d + 10 := rfl
  refine ⟨by unfold s3aTime; simp only [hml, List.length_nil]; omega,
    ⟨fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_, ?_, ?_,
    by wram_simp; omega, ?_, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₅ h₂, k₁ i hi, g₁ i hi]
  · wram_simp
    exact hC₂
  · wram_simp
    omega
  · wram_simp
    exact hI₂
  · wram_simp
    omega
  · wram_simp
    rw [hal]
    unfold RadicalRemovalW.Mat3ListW.alloc
    omega
  · wram_simp
    rw [hmem₂ c (by omega), em₂, m₁ c hc]

end Stage3a

/-! ### Stage 3b -/

section Stage3b

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The cells allocated by stage 3b, for dimension `d`, `s` generators and `r` radical
generators. -/
def s3bAlloc (d s r : ℕ) : ℕ :=
  RadicalRemovalW.CombListW.alloc r d + RadicalRemovalW.CombListW.alloc s d

/-- The instruction bound of stage 3b. -/
def s3bTime (d s r : ℕ) : ℕ :=
  RadicalRemovalW.CombListW.time r d + RadicalRemovalW.CombListW.time s d + 20

/-- **The state after stage 3b** from `x` (frontier `F` before it). -/
structure S3bPost (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (S Rg : List (GL (Fin d) ℤ)) (F : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pCR → i ≠ pCS → i ≠ frontier →
    y.regs i = x.regs i
  cR : PermListAt w y.mem (y.regs pCR) (Rg.map (combPerm Rg)) (y.regs frontier)
  cS : PermListAt w y.mem (y.regs pCS) (S.map (combPerm Rg)) (y.regs frontier)
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + s3bAlloc d S.length Rg.length
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 3b.** -/
theorem stage3b_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (x : Data (258 + (CP.r + CM.r))) {d F PD PI : ℕ} {S Rg : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hpD : x.regs pD = PD)
    (hpI : x.regs pI = PI)
    (hR3 : PermListAt w x.mem (x.regs p3R) (Rg.map permOf3) F)
    (hR2 : PermListAt w x.mem (x.regs p2R) (Rg.map permOf2) F)
    (hS3 : PermListAt w x.mem (x.regs p3S) (S.map permOf3) F)
    (hS2 : PermListAt w x.mem (x.regs p2S) (S.map permOf2) F)
    (hC : ChainAt x.mem PD (Socle.mod3List Rg)) (hCF : PD + d + 1 + d ≤ F)
    (hI : Mat3At x.mem PI (Socle.basisInv (Socle.mod3List Rg))) (hIF : PI + d * d ≤ F)
    (hfit : Fits w (F + s3bAlloc d S.length Rg.length)) :
    ∃ y, ExecWithin w (stage3b CP CM) x y (s3bTime d S.length Rg.length) ∧
      S3bPost CP CM w x S Rg F y := by
  have hal : s3bAlloc d S.length Rg.length =
      RadicalRemovalW.CombListW.alloc Rg.length d + RadicalRemovalW.CombListW.alloc S.length d :=
    rfl
  unfold stage3b
  wram_exec [hdd, hf, hpD, hpI]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ kQ3 := Fin.ne_of_val_ne (by show r.val ≠ 92; omega)
    have n₂ : r ≠ kQ2 := Fin.ne_of_val_ne (by show r.val ≠ 93; omega)
    have n₃ : r ≠ kPD := Fin.ne_of_val_ne (by show r.val ≠ 94; omega)
    have n₄ : r ≠ kPI := Fin.ne_of_val_ne (by show r.val ≠ 95; omega)
    have n₅ : r ≠ kDim := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₆ : r ≠ kFr := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    subst hx₁
    wram_simp
  -- the combined images of the radical generators
  wram_call (RadicalRemovalW.CombListW.exec (x₁.comap (rb CP CM (h74 CP CM))) (w := w)
      (D := d) (f := F) (PD := PD) (PI := PI) (Rg := Rg) (L := Rg)
      (by show x₁.regs kFr = F; subst hx₁; wram_simp)
      (by show x₁.regs kDim = d; subst hx₁; wram_simp)
      (by show x₁.regs kPD = PD; subst hx₁; wram_simp)
      (by show x₁.regs kPI = PI; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs kQ3) (Rg.map permOf3) F
          rw [em₁, show x₁.regs kQ3 = x.regs p3R by subst hx₁; wram_simp]; exact hR3)
      (by show PermListAt w x₁.mem (x₁.regs kQ2) (Rg.map permOf2) F
          rw [em₁, show x₁.regs kQ2 = x.regs p2R by subst hx₁; wram_simp]; exact hR2)
      (by show ChainAt x₁.mem PD _; rw [em₁]; exact hC) hCF
      (by show Mat3At x₁.mem PI _; rw [em₁]; exact hI) hIF
      (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h74 CP CM)) with y₁
      ⟨⟨hres₁, hP₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs kFr = v := ⟨_, rfl⟩
  have hP₁' : PermListAt w y₁.mem F (Rg.map (combPerm Rg)) F₁ := by rw [← hF₁]; exact hP₁
  have hlo₁' : F + 1 + Rg.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RadicalRemovalW.CombListW.alloc Rg.length d := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (h74 CP CM) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁p3S : y₁.regs p3S = x.regs p3S := by rw [k₁ p3S (by simp), g₁ p3S (by simp)]
  have y₁p2S : y₁.regs p2S = x.regs p2S := by rw [k₁ p2S (by simp), g₁ p2S (by simp)]
  have y₁pD : y₁.regs pD = PD := by rw [k₁ pD (by simp), g₁ pD (by simp), hpD]
  have y₁pI : y₁.regs pI = PI := by rw [k₁ pI (by simp), g₁ pI (by simp), hpI]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp), hdd]
  wram_exec [hres₁', hF₁, y₁p3S, y₁p2S, y₁pD, y₁pI, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ pCR → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ kQ3 := Fin.ne_of_val_ne (by show r.val ≠ 92; omega)
    have n₂ : r ≠ kQ2 := Fin.ne_of_val_ne (by show r.val ≠ 93; omega)
    have n₃ : r ≠ kPD := Fin.ne_of_val_ne (by show r.val ≠ 94; omega)
    have n₄ : r ≠ kPI := Fin.ne_of_val_ne (by show r.val ≠ 95; omega)
    have n₅ : r ≠ kDim := Fin.ne_of_val_ne (by show r.val ≠ 96; omega)
    have n₆ : r ≠ kFr := Fin.ne_of_val_ne (by show r.val ≠ 97; omega)
    subst hx₂
    wram_simp
  -- the combined images of `S`
  wram_call (RadicalRemovalW.CombListW.exec (x₂.comap (rb CP CM (h74 CP CM))) (w := w)
      (D := d) (f := F₁) (PD := PD) (PI := PI) (Rg := Rg) (L := S)
      (by show x₂.regs kFr = F₁; subst hx₂; wram_simp)
      (by show x₂.regs kDim = d; subst hx₂; wram_simp)
      (by show x₂.regs kPD = PD; subst hx₂; wram_simp)
      (by show x₂.regs kPI = PI; subst hx₂; wram_simp)
      (by show PermListAt w x₂.mem (x₂.regs kQ3) (S.map permOf3) F₁
          rw [em₂, show x₂.regs kQ3 = x.regs p3S by subst hx₂; wram_simp]
          exact (hS3.mono_mem m₁).mono (by omega))
      (by show PermListAt w x₂.mem (x₂.regs kQ2) (S.map permOf2) F₁
          rw [em₂, show x₂.regs kQ2 = x.regs p2S by subst hx₂; wram_simp]
          exact (hS2.mono_mem m₁).mono (by omega))
      (by show ChainAt x₂.mem PD _; rw [em₂]; exact hC.frame fun e he => m₁ _ (by omega))
      (by omega)
      (by show Mat3At x₂.mem PI _; rw [em₂]; exact hI.frame fun e he => m₁ _ (by omega))
      (by omega)
      (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h74 CP CM)) with y₂
      ⟨⟨hres₂, hP₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs kRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs kFr = v := ⟨_, rfl⟩
  have hP₂' : PermListAt w y₂.mem F₁ (S.map (combPerm Rg)) F₂ := by rw [← hF₂]; exact hP₂
  have hlo₂' : F₁ + 1 + S.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + RadicalRemovalW.CombListW.alloc S.length d := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rb_ne CP CM (h74 CP CM) q r hr
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  wram_exec [hres₂', hF₂]
  refine ⟨by unfold s3bTime; omega, ⟨fun i hi h₁ h₂ h₃ => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₃, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ pCR (by simp)]
    subst hx₂; wram_simp
    exact (hP₁'.mono_mem m₂).mono (by omega)
  · wram_simp
    exact hP₂'
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

end Stage3b

/-! ### Stage 4 -/

section Stage4

open Algorithm Algorithm.RadicalRemoval

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- **The state after stage 4** from `x` (frontier `F` before it): the outcome of the search. -/
structure S4Post (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (Rg : List (GL (Fin d) ℤ)) (F : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ found → i ≠ zidx → i ≠ frontier →
    y.regs i = x.regs i
  res : ∃ FD Z, y.regs found = FD ∧ y.regs zidx = Z ∧
    ((radicalPoint? O Rg = none ∧ FD = 0) ∨
      (∃ hz : Z < RadicalRemovalW.SearchW.count d,
        radicalPoint? O Rg = some (RadicalRemovalW.RadicalF.searchAt d Z hz) ∧ FD = 1))
  fr_eq : y.regs frontier = F + 6
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 4.** -/
theorem stage4_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (258 + (CP.r + CM.r))) {d F : ℕ} {Rg : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hL : PermListAt w x.mem (x.regs pCR) (Rg.map (combPerm Rg)) F)
    (hfit : Fits w (F + RadicalRemovalW.SearchW.alloc CM d Rg.length)) :
    ∃ y, ExecWithin w (stage4 CP CM) x y (RadicalRemovalW.SearchW.time CM d Rg.length + 10) ∧
      S4Post (O := O) CP CM x Rg F y := by
  unfold stage4
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ qPL := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ qNd := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ qBeta := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ qHalf := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₅ : r ≠ qFr := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    subst hx₁
    wram_simp
  wram_call (RadicalRemovalW.SearchW.exec (O := O) CM hw (x₁.comap (rb CP CM (hSearch CP CM)))
      (D := d) (f := F) (Rg := Rg)
      (by show x₁.regs qFr = F; subst hx₁; wram_simp [hf])
      (by show x₁.regs qNd = d; subst hx₁; wram_simp [hdd])
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs qPL) (Rg.map (combPerm Rg)) F
          rw [em₁, show x₁.regs qPL = x.regs pCR by subst hx₁; wram_simp]; exact hL)
      hfit)
    renamed (rb_injective CP CM (hSearch CP CM)) with y₁
      ⟨⟨hres, hfr, hmem, -, -, -, -⟩, hout₁⟩
  obtain ⟨FD, hFD⟩ : ∃ v, y₁.regs qFound = v := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ v, y₁.regs qZidx = v := ⟨_, rfl⟩
  have hfr' : y₁.regs qFr = F + 6 := hfr
  have hres' : (radicalPoint? O Rg = none ∧ FD = 0) ∨
      (∃ hz : Z < RadicalRemovalW.SearchW.count d,
        radicalPoint? O Rg = some (RadicalRemovalW.RadicalF.searchAt d Z hz) ∧ FD = 1) := by
    rw [← hFD, ← hZ]; exact hres
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (hSearch CP CM) q r hr
  wram_exec [hFD, hZ, hfr']
  refine ⟨fun i hi h₁ h₂ h₃ => ?_, ⟨FD, Z, by wram_simp, by wram_simp, hres'⟩, by wram_simp,
    fun c hc => ?_⟩
  · wram_simp
    rw [k₁ i hi, g₁ i hi]
  · wram_simp
    rw [hmem c hc, em₁]

end Stage4

/-! ### Stage 5a -/

section Stage5a

open Algorithm Algorithm.RadicalRemoval TupleTransporterW

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The degree `3^d + (3^d + 2^d)` of the combined action. -/
abbrev degC (d : ℕ) : ℕ := 3 ^ d + (3 ^ d + 2 ^ d)

/-- The cells allocated by stage 5a, for dimension `d`, `s` generators, digit bound `L` and
entries within `2^b`. -/
def s5aAlloc (CM : MembershipCode O) (d s L b : ℕ) : ℕ :=
  6 + RadicalRemovalW.ChainRepsW.alloc CM (degC d) d L b s 6

/-- The instruction bound of stage 5a. -/
def s5aTime (CM : MembershipCode O) (d s L b : ℕ) : ℕ :=
  SixPtsW.time + RadicalRemovalW.ChainRepsW.time CM (degC d) d L b s 6 + 30

/-- The six points have six entries. -/
theorem length_zPoints {d : ℕ} (z : (Fin 3 → Fin (3 ^ d)) × (Fin 3 → Fin (2 ^ d))) :
    (zPoints z).length = 6 := rfl

/-- **The state after stage 5a** from `x` (frontier `F` before it), for the passing index `Z`. -/
structure S5aPost (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (S Rg : List (GL (Fin d) ℤ)) (Z : ℕ)
    (hz : Z < (3 ^ d) ^ 3 * (2 ^ d) ^ 3) (L b F : ℕ) (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pPts → i ≠ resH → i ≠ resT →
    i ≠ frontier → y.regs i = x.regs i
  gens : GLPairListAt w y.mem (y.regs resH)
    (stabGensAt O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz)))
    (y.regs frontier)
  reps : GLPairListAt w y.mem (y.regs resT)
    (cosetReps O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz)))
    (y.regs frontier)
  gens_ge : F ≤ y.regs resH
  reps_ge : F ≤ y.regs resT
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + s5aAlloc CM d S.length L b
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **Stage 5a.** -/
theorem stage5a_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (258 + (CP.r + CM.r))) {d L b F Z : ℕ}
    {S Rg : List (GL (Fin d) ℤ)} (hz : Z < (3 ^ d) ^ 3 * (2 ^ d) ^ 3)
    (hf : x.regs frontier = F) (hzidx : x.regs zidx = Z) (hn3 : x.regs n3 = 3 ^ d)
    (hn2 : x.regs n2 = 2 ^ d) (hnn : x.regs nn = degC d) (hdd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pS) S F)
    (hCS : PermListAt w x.mem (x.regs pCS) (S.map (combPerm Rg)) F)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hcnt : Fits w ((3 ^ d) ^ 3 * (2 ^ d) ^ 3)) (hdeg : Fits w (degC d))
    (hfit : Fits w (F + s5aAlloc CM d S.length L b)) :
    ∃ y, ExecWithin w (stage5a CP CM) x y (s5aTime CM d S.length L b) ∧
      S5aPost (O := O) CP CM w x S Rg Z hz L b F y := by
  have hal : s5aAlloc CM d S.length L b =
      6 + RadicalRemovalW.ChainRepsW.alloc CM (degC d) d L b S.length 6 := rfl
  unfold stage5a
  wram_exec [hzidx, hn3, hn2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ xTt := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ xN3 := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ xN2 := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ xFr := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    subst hx₁
    wram_simp
  -- the six points
  wram_call (SixPtsW.exec (x₁.comap (rb CP CM (h13 CP CM))) (w := w) (d := d) (t := Z)
      (f := F) hz
      (by show x₁.regs xTt = Z; subst hx₁; wram_simp)
      (by show x₁.regs xN3 = 3 ^ d; subst hx₁; wram_simp)
      (by show x₁.regs xN2 = 2 ^ d; subst hx₁; wram_simp)
      (by show x₁.regs xFr = F; subst hx₁; wram_simp)
      hcnt hdeg (hfit.of_le (by omega)))
    renamed (rb_injective CP CM (h13 CP CM)) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs xRes = F := hres₁
  have hfr₁' : y₁.regs xFr = F + 6 := hfr₁
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (h13 CP CM) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pS : y₁.regs pS = x.regs pS := by rw [k₁ pS (by simp), g₁ pS (by simp)]
  have y₁pCS : y₁.regs pCS = x.regs pCS := by rw [k₁ pCS (by simp), g₁ pCS (by simp)]
  have y₁nn : y₁.regs nn = degC d := by rw [k₁ nn (by simp), g₁ nn (by simp), hnn]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp), hdd]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), g₁ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), g₁ half (by simp), hhalf]
  have f₆ : Fits w 6 := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', y₁pS, y₁pCS, y₁nn, y₁dd, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ pPts → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ yPS := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ yPSc := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ yNn := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ yPts := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    have n₅ : r ≠ yNp := Fin.ne_of_val_ne (by show r.val ≠ 36; omega)
    have n₆ : r ≠ yDd := Fin.ne_of_val_ne (by show r.val ≠ 37; omega)
    have n₇ : r ≠ yBeta := Fin.ne_of_val_ne (by show r.val ≠ 38; omega)
    have n₈ : r ≠ yHalf := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    have n₉ : r ≠ yFr := Fin.ne_of_val_ne (by show r.val ≠ 40; omega)
    subst hx₂
    wram_simp
  have hzl := length_zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz)
  -- the generators of `H` and the transversal
  wram_call (RadicalRemovalW.ChainRepsW.exec (O := O) CM hw
      (x₂.comap (rb CP CM (hChain CP CM))) (N := degC d) (d := d) (L := L) (b := b)
      (f := F + 6) (P := F) (S := S) (fa := combPerm Rg)
      (pts' := zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))
      (by show x₂.regs yFr = F + 6; subst hx₂; wram_simp)
      (by show x₂.regs yNn = degC d; subst hx₂; wram_simp)
      (by show x₂.regs yDd = d; subst hx₂; wram_simp)
      (by show x₂.regs yBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs yHalf = w / 2; subst hx₂; wram_simp)
      (by show GLListAt w x₂.mem (x₂.regs yPS) S (F + 6)
          rw [em₂, show x₂.regs yPS = x.regs pS by subst hx₂; wram_simp]
          exact (hS.mono_mem m₁).mono (by omega))
      (by show PermListAt w x₂.mem (x₂.regs yPSc) (S.map (combPerm Rg)) (F + 6)
          rw [em₂, show x₂.regs yPSc = x.regs pCS by subst hx₂; wram_simp]
          exact (hCS.mono_mem m₁).mono (by omega))
      (by show x₂.regs yPts = F; subst hx₂; wram_simp)
      (by show x₂.regs yNp = _; subst hx₂; wram_simp; exact hzl.symm)
      (by show WordsAt x₂.mem F _ (F + 6); rw [em₂]; exact hP₁)
      hb hL
      (hfit.of_le (by rw [hzl]; omega)))
    renamed (rb_injective CP CM (hChain CP CM)) with y₂
      ⟨⟨hH₂, hT₂, hHge, hTge, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs yFr = v := ⟨_, rfl⟩
  obtain ⟨AH, hAH⟩ : ∃ v, y₂.regs yResH = v := ⟨_, rfl⟩
  obtain ⟨AT, hAT⟩ : ∃ v, y₂.regs yResT = v := ⟨_, rfl⟩
  have hH₂' : GLPairListAt w y₂.mem AH
      (stabGensAt O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))) F₂ := by
    rw [← hAH, ← hF₂]; exact hH₂
  have hT₂' : GLPairListAt w y₂.mem AT
      (cosetReps O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))) F₂ := by
    rw [← hAT, ← hF₂]; exact hT₂
  have hHge' : F + 6 ≤ AH := by rw [← hAH]; exact hHge
  have hTge' : F + 6 ≤ AT := by rw [← hAT]; exact hTge
  have hhi₂' : F₂ ≤ F + 6 + RadicalRemovalW.ChainRepsW.alloc CM (degC d) d L b S.length 6 := by
    rw [← hF₂, ← hzl]; exact hhi₂
  have hHF := hH₂'.1
  have k₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rb_ne CP CM (hChain CP CM) q r hr
  wram_exec [hAH, hAT, hF₂]
  refine ⟨by unfold s5aTime; simp only [hzl]; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, ?_, ?_,
    by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₄, k₁ i hi, g₁ i hi]
  · wram_simp
    exact hH₂'
  · wram_simp
    exact hT₂'
  · wram_simp
    rw [hmem₂ c (by omega), em₂, m₁ c hc]

end Stage5a

/-! ### Stage 5b -/

section Stage5b

open Algorithm TupleTransporterW

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- The cells allocated by stage 5b, for outputs of lengths `nH` and `nT`. -/
def s5bAlloc (nH nT : ℕ) : ℕ := (1 + nH) + (1 + nT)

/-- The instruction bound of stage 5b. -/
def s5bTime (nH nT : ℕ) : ℕ := PairFstListW.time nH + PairFstListW.time nT + 20

/-- **The state after stage 5b** from `x` (frontier `F` before it). -/
structure S5bPost (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (w : ℕ)
    (x : Data (258 + (CP.r + CM.r))) {d : ℕ} (H T : List (GL (Fin d) ℤ)) (F : ℕ)
    (y : Data (258 + (CP.r + CM.r))) : Prop where
  keep : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ resHL → i ≠ resTL → i ≠ flag →
    i ≠ frontier → y.regs i = x.regs i
  flag_eq : y.regs flag = 1
  gensL : GLListAt w y.mem (y.regs resHL) H (y.regs frontier)
  repsL : GLListAt w y.mem (y.regs resTL) T (y.regs frontier)
  gensL_ge : F ≤ y.regs resHL
  repsL_ge : F ≤ y.regs resTL
  fr_eq : y.regs frontier = F + s5bAlloc H.length T.length
  mem_lt : ∀ c < F, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **Stage 5b.** -/
theorem stage5b_exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ}
    (x : Data (258 + (CP.r + CM.r))) {d F : ℕ} {H T : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = F) (hone : x.regs one = 1)
    (hH : GLPairListAt w x.mem (x.regs resH) H F) (hT : GLPairListAt w x.mem (x.regs resT) T F)
    (hfit : Fits w (F + s5bAlloc H.length T.length)) :
    ∃ y, ExecWithin w (stage5b CP CM) x y (s5bTime H.length T.length) ∧
      S5bPost CP CM w x H T F y := by
  have hal : s5bAlloc H.length T.length = (1 + H.length) + (1 + T.length) := rfl
  unfold stage5b
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ zPl := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ zFr := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    subst hx₁
    wram_simp
  wram_call (PairFstListW.exec (x₁.comap (rb CP CM (h10 CP CM))) (w := w) (d := d) (f := F)
      (l := H)
      (by show x₁.regs zFr = F; subst hx₁; wram_simp)
      (by show GLPairListAt w x₁.mem (x₁.regs zPl) H F
          rw [em₁, show x₁.regs zPl = x.regs resH by subst hx₁; wram_simp]; exact hH)
      (hfit.of_le (by unfold PairFstListW.alloc; omega)))
    renamed (rb_injective CP CM (h10 CP CM)) with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs zRes = F := hres₁
  have hfr₁' : y₁.regs zFr = F + 1 + H.length := hfr₁
  have hL₁' : GLListAt w y₁.mem F H (F + 1 + H.length) := by rw [← hfr₁']; exact hL₁
  have k₁ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => rb_ne CP CM (h10 CP CM) q r hr
  have m₁ : ∀ c < F, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁resT : y₁.regs resT = x.regs resT := by rw [k₁ resT (by simp), g₁ resT (by simp)]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp), hone]
  wram_exec [hres₁', hfr₁', y₁resT]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → r ≠ resHL → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ zPl := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ zFr := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    subst hx₂
    wram_simp
  have hTF := hT.1
  wram_call (PairFstListW.exec (x₂.comap (rb CP CM (h10 CP CM))) (w := w) (d := d)
      (f := F + 1 + H.length) (l := T)
      (by show x₂.regs zFr = F + 1 + H.length; subst hx₂; wram_simp)
      (by show GLPairListAt w x₂.mem (x₂.regs zPl) T (F + 1 + H.length)
          rw [em₂, show x₂.regs zPl = x.regs resT by subst hx₂; wram_simp]
          exact (hT.mono_mem m₁).mono (by omega))
      (hfit.of_le (by unfold PairFstListW.alloc; omega)))
    renamed (rb_injective CP CM (h10 CP CM)) with y₂ ⟨⟨hres₂, hL₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs zRes = F + 1 + H.length := hres₂
  have hfr₂' : y₂.regs zFr = F + 1 + H.length + 1 + T.length := hfr₂
  have hL₂' : GLListAt w y₂.mem (F + 1 + H.length) T (F + 1 + H.length + 1 + T.length) := by
    rw [← hfr₂']; exact hL₂
  have k₂ : ∀ r : Fin (258 + (CP.r + CM.r)), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r fun q => rb_ne CP CM (h10 CP CM) q r hr
  have m₂ : ∀ c < F + 1 + H.length, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp), g₂ one (by simp) (by simp) (by simp), y₁one]
  wram_exec [hres₂', hfr₂', y₂one]
  have y₂resHL : y₂.regs resHL = F := by rw [k₂ resHL (by simp)]; subst hx₂; wram_simp
  refine ⟨by unfold s5bTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, by wram_simp, ?_, ?_,
    by wram_simp [y₂resHL]; exact le_rfl, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi, g₂ i hi h₁ h₄, k₁ i hi, g₁ i hi]
  · wram_simp
    rw [k₂ resHL (by simp)]
    subst hx₂; wram_simp
    exact (hL₁'.mono_mem m₂).mono (by omega)
  · wram_simp
    exact hL₂'
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

end Stage5b

/-! ### Lemma 9 on the word RAM -/

section Main

open Algorithm Algorithm.RadicalRemoval TupleTransporterW

variable {O : MembershipOracle} {P16 : QuotientSolvableRadicalOracle}

/-- **The number of radical generators** is at most the output bound of [KL90, P16(i)] on the
permutation images of `S` (`QuotientSolvableRadicalCode.run_size`). -/
theorem length_radicalGens_le (CP : QuotientSolvableRadicalCode P16) (O : MembershipOracle)
    {d : ℕ} (S : List (GL (Fin d) ℤ)) :
    (radicalGens O P16 S).length ≤ RadicalRemovalW.RadicalGensW.T16 CP d S.length := by
  have h1 : (radicalGens O P16 S).length ≤ (radicalPerms P16 S).length :=
    List.length_filterMap_le _ _
  have h2 := CP.run_size (S.map permOf3) []
  rw [RadicalRemovalW.RadicalGensW.permListsSize_pair_nil, List.length_map] at h2
  exact h1.trans h2

/-- `s3aTime` is monotone in the number of radical generators. -/
theorem s3aTime_le {r r' : ℕ} (d : ℕ) (h : r ≤ r') : s3aTime d r ≤ s3aTime d r' := by
  unfold s3aTime
  have := mat3ListTime_le d h
  have := socleFiltrationTime_le d 0 h
  omega

/-- `s3aAlloc` is monotone in the number of radical generators. -/
theorem s3aAlloc_le {r r' : ℕ} (d : ℕ) (h : r ≤ r') : s3aAlloc d r ≤ s3aAlloc d r' := by
  unfold s3aAlloc
  have := mat3ListAlloc_le d h
  omega

/-- `s3bTime` is monotone in the number of radical generators. -/
theorem s3bTime_le {r r' : ℕ} (d s : ℕ) (h : r ≤ r') : s3bTime d s r ≤ s3bTime d s r' := by
  unfold s3bTime
  have := combListTime_le d h
  omega

/-- `s3bAlloc` is monotone in the number of radical generators. -/
theorem s3bAlloc_le {r r' : ℕ} (d s : ℕ) (h : r ≤ r') : s3bAlloc d s r ≤ s3bAlloc d s r' := by
  unfold s3bAlloc
  have := combListAlloc_le d h
  omega

/-- `s5bTime` is monotone in the lengths of the outputs. -/
theorem s5bTime_le {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') : s5bTime a c ≤ s5bTime a' c' := by
  unfold s5bTime PairFstListW.time
  omega

/-- The bound on the number of radical generators used in the cost functions. -/
abbrev rBound (CP : QuotientSolvableRadicalCode P16) (d s : ℕ) : ℕ :=
  RadicalRemovalW.RadicalGensW.T16 CP d s

/-- **The cells allocated** by `RemoveRadicalW`, for dimension `d`, `s` generators, a digit bound
`L` on the entries of the elements of `⟨S⟩` and entries of the generators within `2^b`. -/
def alloc (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (d s L b : ℕ) : ℕ :=
  s1Alloc d s + RadicalRemovalW.RadicalGensW.alloc CP CM d s + s3aAlloc d (rBound CP d s) +
    s3bAlloc d s (rBound CP d s) + RadicalRemovalW.SearchW.alloc CM d (rBound CP d s) +
    s5aAlloc CM d s L b + s5bAlloc (s5aAlloc CM d s L b) (s5aAlloc CM d s L b)

/-- **The instruction bound** of `RemoveRadicalW`, for dimension `d`, `s` generators, a digit
bound `L` on the entries of the elements of `⟨S⟩` and entries of the generators within `2^b`. -/
def time (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) (d s L b : ℕ) : ℕ :=
  s1Time d s L + (RadicalRemovalW.RadicalGensW.time CP CM d s + 10) + s3aTime d (rBound CP d s) +
    s3bTime d s (rBound CP d s) + (RadicalRemovalW.SearchW.time CM d (rBound CP d s) + 10) +
    s5aTime CM d s L b + s5bTime (s5aAlloc CM d s L b) (s5aAlloc CM d s L b) + 10

set_option maxHeartbeats 16000000 in
/-- **Lemma 9 on the word RAM** (refines `removeRadical O P16 S` of
`Algorithm/RadicalRemoval.lean` exactly). For `w ≥ 2`, the generators `S` of `GL_d(ℤ)` at `pS`
(`GLListAt`) below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`, entries
of the generators within `2^b`, a digit bound `L` for the entries of every element of `⟨S⟩`, and
`f + alloc CP CM d |S| L b` fitting a word, `program CP CM` runs [KL90, P16(i)]
(`QuotientSolvableRadicalCode`) and constructive membership (`MembershipCode`) exactly as
`removeRadical O P16 S` calls the oracles, and within `time CP CM d |S| L b` instructions leaves
`flag = 0` if `removeRadical O P16 S = none`, and otherwise `flag = 1` with the generators of `H`
at `resH` and the transversal at `resT` (`GLPairListAt`: matrices with inverses), and the same
two lists by their matrices at `resHL`, `resTL` (`GLListAt`), all fresh above `f`. Memory below
`f` and the input registers are unchanged. -/
theorem exec (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (258 + (CP.r + CM.r))) {d L b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLListAt w x.mem (x.regs pS) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc CP CM d S.length L b)) :
    ∃ y, ExecWithin w (program CP CM) x y (time CP CM d S.length L b) ∧
      (match removeRadical O P16 S with
        | none => y.regs flag = 0
        | some HT => y.regs flag = 1 ∧
            GLPairListAt w y.mem (y.regs resH) HT.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs resT) HT.2 (y.regs frontier) ∧
            GLListAt w y.mem (y.regs resHL) HT.1 (y.regs frontier) ∧
            GLListAt w y.mem (y.regs resTL) HT.2 (y.regs frontier) ∧
            f ≤ y.regs resH ∧ f ≤ y.regs resT ∧ f ≤ y.regs resHL ∧ f ≤ y.regs resTL) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CP CM d S.length L b ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  set Rg := radicalGens O P16 S with hRg
  set R := rBound CP d S.length with hR
  have hRl : Rg.length ≤ R := length_radicalGens_le CP O S
  have hal : alloc CP CM d S.length L b = s1Alloc d S.length +
      RadicalRemovalW.RadicalGensW.alloc CP CM d S.length + s3aAlloc d R + s3bAlloc d S.length R +
      RadicalRemovalW.SearchW.alloc CM d R + s5aAlloc CM d S.length L b +
      s5bAlloc (s5aAlloc CM d S.length L b) (s5aAlloc CM d S.length L b) := rfl
  have hA3a := s3aAlloc_le d hRl
  have hA3b := s3bAlloc_le d S.length hRl
  have hAS := searchAlloc_le CM d hRl
  have hT3a := s3aTime_le d hRl
  have hT3b := s3bTime_le d S.length hRl
  have hTS := searchTime_le CM d hRl
  have hSA : RadicalRemovalW.SearchW.alloc CM d R = 6 + RadicalRemovalW.SearchW.count d +
      RadicalRemovalW.SearchW.deg d + RadicalRemovalW.StabTestW.alloc CM
        (RadicalRemovalW.SearchW.deg d) R 6 := rfl
  have hcntd : RadicalRemovalW.SearchW.count d = (3 ^ d) ^ 3 * (2 ^ d) ^ 3 := rfl
  have hdegd : RadicalRemovalW.SearchW.deg d = degC d := rfl
  have hdeg : Fits w (degC d) := hfit.of_le (by omega)
  have hcnt : Fits w ((3 ^ d) ^ 3 * (2 ^ d) ^ 3) := hfit.of_le (by omega)
  -- stage 1
  obtain ⟨y₁, hy₁, p₁⟩ := stage1_exec CP CM hw x (L := L) hf hdd hbeta hS
    (fun g hg => hL g (Subgroup.subset_closure hg)) hdeg (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  have kp₁ := p₁.keep
  have q₁ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ one → i ≠ zero → i ≠ n3 →
      i ≠ n2 → i ≠ nn → i ≠ p3S → i ≠ p2S → i ≠ frontier → y₁.regs i = x.regs i := kp₁
  have hlo₁ := p₁.lo
  have hhi₁ := p₁.hi
  rw [hF₁] at hlo₁ hhi₁
  have hp3₁ := p₁.p3
  have hp2₁ := p₁.p2
  rw [hF₁] at hp3₁ hp2₁
  have y₁beta : y₁.regs beta = radix w := by
    rw [q₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [q₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hhalf]
  -- stage 2
  obtain ⟨y₂, hy₂, p₂⟩ := stage2_exec (O := O) CP CM hw y₁ (d := d) (S := S) hF₁ p₁.n2_eq
    y₁beta y₁half hp3₁ hp2₁ (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  have q₂ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ p3R → i ≠ p2R → i ≠ frontier →
      y₂.regs i = y₁.regs i := p₂.keep
  have hlo₂ := p₂.lo
  have hhi₂ := p₂.hi
  rw [hF₂] at hlo₂ hhi₂
  have hR3₂ := p₂.p3
  have hR2₂ := p₂.p2
  rw [hF₂] at hR3₂ hR2₂
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := p₂.mem_lt
  have y₂dd : y₂.regs dd = d := by
    rw [q₂ dd (by simp) (by simp) (by simp) (by simp),
      q₁ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hdd]
  have y₂zero : y₂.regs zero = 0 := by
    rw [q₂ zero (by simp) (by simp) (by simp) (by simp), p₁.zero_eq]
  -- stage 3a
  obtain ⟨y₃, hy₃, p₃⟩ := stage3a_exec CP CM (w := w) y₂ (d := d) (Rg := Rg) hF₂ y₂dd y₂zero
    hR3₂ (hfit.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  have q₃ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pM3 → i ≠ nR → i ≠ pD →
      i ≠ pI → i ≠ frontier → y₃.regs i = y₂.regs i := p₃.keep
  have hlo₃ := p₃.lo
  have hhi₃ := p₃.hi
  rw [hF₃] at hlo₃ hhi₃
  have hC₃ := p₃.chain
  have hCF₃ := p₃.chainF
  have hI₃ := p₃.inv
  have hIF₃ := p₃.invF
  rw [hF₃] at hCF₃ hIF₃
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := p₃.mem_lt
  have r₃ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pM3 → i ≠ nR → i ≠ pD →
      i ≠ pI → i ≠ frontier → i ≠ p3R → i ≠ p2R → i ≠ one → i ≠ zero → i ≠ n3 → i ≠ n2 →
      i ≠ nn → i ≠ p3S → i ≠ p2S → y₃.regs i = x.regs i := by
    intro i hi a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄
    rw [q₃ i hi a₁ a₂ a₃ a₄ a₅, q₂ i hi a₆ a₇ a₅, q₁ i hi a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₅]
  have y₃p3R : y₃.regs p3R = y₂.regs p3R := q₃ p3R (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have y₃p2R : y₃.regs p2R = y₂.regs p2R := q₃ p2R (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have y₃p3S : y₃.regs p3S = y₁.regs p3S := by
    rw [q₃ p3S (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      q₂ p3S (by simp) (by simp) (by simp) (by simp)]
  have y₃p2S : y₃.regs p2S = y₁.regs p2S := by
    rw [q₃ p2S (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      q₂ p2S (by simp) (by simp) (by simp) (by simp)]
  have y₃dd : y₃.regs dd = d := by
    rw [r₃ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hdd]
  -- stage 3b
  obtain ⟨y₄, hy₄, p₄⟩ := stage3b_exec CP CM (w := w) y₃ (d := d) (S := S) (Rg := Rg) hF₃ y₃dd rfl
    rfl
    (by rw [y₃p3R]; exact (hR3₂.mono_mem m₃).mono (by omega))
    (by rw [y₃p2R]; exact (hR2₂.mono_mem m₃).mono (by omega))
    (by rw [y₃p3S]; exact ((hp3₁.mono_mem fun c hc => by rw [m₃ c (by omega), m₂ c hc]).mono
      (by omega)))
    (by rw [y₃p2S]; exact ((hp2₁.mono_mem fun c hc => by rw [m₃ c (by omega), m₂ c hc]).mono
      (by omega)))
    hC₃ hCF₃ hI₃ hIF₃ (hfit.of_le (by omega))
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  have q₄ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pCR → i ≠ pCS → i ≠ frontier →
      y₄.regs i = y₃.regs i := p₄.keep
  have hlo₄ := p₄.lo
  have hhi₄ := p₄.hi
  rw [hF₄] at hlo₄ hhi₄
  have hcR₄ := p₄.cR
  have hcS₄ := p₄.cS
  rw [hF₄] at hcR₄ hcS₄
  have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := p₄.mem_lt
  have r₄ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pM3 → i ≠ nR → i ≠ pD →
      i ≠ pI → i ≠ frontier → i ≠ p3R → i ≠ p2R → i ≠ one → i ≠ zero → i ≠ n3 → i ≠ n2 →
      i ≠ nn → i ≠ p3S → i ≠ p2S → i ≠ pCR → i ≠ pCS → y₄.regs i = x.regs i := by
    intro i hi a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆
    rw [q₄ i hi a₁₅ a₁₆ a₅, r₃ i hi a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄]
  have y₄dd : y₄.regs dd = d := by
    rw [r₄ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hdd]
  have y₄beta : y₄.regs beta = radix w := by
    rw [r₄ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hbeta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [r₄ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hhalf]
  -- stage 4
  obtain ⟨y₅, hy₅, p₅⟩ := stage4_exec (O := O) CP CM hw y₄ (d := d) (Rg := Rg) hF₄ y₄dd y₄beta
    y₄half hcR₄ (hfit.of_le (by omega))
  have q₅ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ found → i ≠ zidx →
      i ≠ frontier → y₅.regs i = y₄.regs i := p₅.keep
  have hF₅ : y₅.regs frontier = F₄ + 6 := p₅.fr_eq
  have m₅ : ∀ c < F₄, y₅.mem c = y₄.mem c := p₅.mem_lt
  have m₁₅ : ∀ c < f, y₅.mem c = x.mem c := fun c hc => by
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c (by omega), m₂ c (by omega), p₁.mem_lt c hc]
  have r₅ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pM3 → i ≠ nR → i ≠ pD →
      i ≠ pI → i ≠ frontier → i ≠ p3R → i ≠ p2R → i ≠ one → i ≠ zero → i ≠ n3 → i ≠ n2 →
      i ≠ nn → i ≠ p3S → i ≠ p2S → i ≠ pCR → i ≠ pCS → i ≠ found → i ≠ zidx →
      y₅.regs i = x.regs i := by
    intro i hi a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈
    rw [q₅ i hi a₁₇ a₁₈ a₅, r₄ i hi a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆]
  have y₅one : y₅.regs one = 1 := by
    rw [q₅ one (by simp) (by simp) (by simp) (by simp), q₄ one (by simp) (by simp) (by simp)
      (by simp), q₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      q₂ one (by simp) (by simp) (by simp) (by simp), p₁.one_eq]
  have y₅zero : y₅.regs zero = 0 := by
    rw [q₅ zero (by simp) (by simp) (by simp) (by simp), q₄ zero (by simp) (by simp) (by simp)
      (by simp), q₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₂zero]
  have hT : time CP CM d S.length L b = s1Time d S.length L +
      (RadicalRemovalW.RadicalGensW.time CP CM d S.length + 10) + s3aTime d R +
      s3bTime d S.length R + (RadicalRemovalW.SearchW.time CM d R + 10) +
      s5aTime CM d S.length L b +
      s5bTime (s5aAlloc CM d S.length L b) (s5aAlloc CM d S.length L b) + 10 := rfl
  have hpS₅ : y₅.regs pS = x.regs pS := r₅ pS (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hdd₅ : y₅.regs dd = d := by
    rw [r₅ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hdd]
  have hbeta₅ : y₅.regs beta = radix w := by
    rw [r₅ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hbeta]
  have hhalf₅ : y₅.regs half = w / 2 := by
    rw [r₅ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), hhalf]
  obtain ⟨FD, Z, hFD, hZ, hres⟩ := p₅.res
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  refine WP.of_execWithin hy₄ ?_
  wram_exec
  refine WP.of_execWithin hy₅ ?_
  rcases hres with ⟨hnone, rfl⟩ | ⟨hz, hsome, rfl⟩
  · -- no passing point
    have hrr : removeRadical O P16 S = none := by
      simp only [removeRadical]
      rw [← hRg, hnone, Option.map_none]
    wram_exec [hFD, y₅one, y₅zero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact m₁₅ c hc, by wram_simp [hpS₅], by wram_simp [hdd₅],
      by wram_simp [hbeta₅], by wram_simp [hhalf₅]⟩
    rw [hrr]
    wram_simp
  · -- the point of the search
    have hrr : removeRadical O P16 S =
        some (stabGensAt O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz)),
          cosetReps O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))) := by
      simp only [removeRadical]
      rw [← hRg, hsome, Option.map_some]
    have y₅zidx : y₅.regs zidx = Z := hZ
    have y₅n3 : y₅.regs n3 = 3 ^ d := by
      rw [q₅ n3 (by simp) (by simp) (by simp) (by simp), q₄ n3 (by simp) (by simp) (by simp)
        (by simp), q₃ n3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        q₂ n3 (by simp) (by simp) (by simp) (by simp), p₁.n3_eq]
    have y₅n2 : y₅.regs n2 = 2 ^ d := by
      rw [q₅ n2 (by simp) (by simp) (by simp) (by simp), q₄ n2 (by simp) (by simp) (by simp)
        (by simp), q₃ n2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        q₂ n2 (by simp) (by simp) (by simp) (by simp), p₁.n2_eq]
    have y₅nn : y₅.regs nn = degC d := by
      rw [q₅ nn (by simp) (by simp) (by simp) (by simp), q₄ nn (by simp) (by simp) (by simp)
        (by simp), q₃ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        q₂ nn (by simp) (by simp) (by simp) (by simp), p₁.nn_eq]
    have y₅pCS : y₅.regs pCS = y₄.regs pCS := q₅ pCS (by simp) (by simp) (by simp) (by simp)
    have hS₅ : GLListAt w y₅.mem (y₅.regs pS) S (F₄ + 6) := by
      rw [hpS₅]; exact (hS.mono_mem m₁₅).mono (by omega)
    have hCS₅ : PermListAt w y₅.mem (y₅.regs pCS) (S.map (combPerm Rg)) (F₄ + 6) := by
      rw [y₅pCS]; exact (hcS₄.mono_mem m₅).mono (by omega)
    obtain ⟨y₆, hy₆, p₆⟩ := stage5a_exec (O := O) CP CM hw y₅ (L := L) (b := b) (S := S)
      (Rg := Rg) hz hF₅ y₅zidx y₅n3 y₅n2 y₅nn hdd₅ hbeta₅ hhalf₅ hS₅ hCS₅ hb hL hcnt hdeg
      (hfit.of_le (by omega))
    obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs frontier = v := ⟨_, rfl⟩
    have q₆ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ pPts → i ≠ resH →
        i ≠ resT → i ≠ frontier → y₆.regs i = y₅.regs i := p₆.keep
    have hlo₆ := p₆.lo
    have hhi₆ := p₆.hi
    rw [hF₆] at hlo₆ hhi₆
    have hH₆ := p₆.gens
    have hT₆ := p₆.reps
    rw [hF₆] at hH₆ hT₆
    have hHge := p₆.gens_ge
    have hTge := p₆.reps_ge
    have hHl := hH₆.1
    have hTl := hT₆.1
    have m₆ : ∀ c < F₄ + 6, y₆.mem c = y₅.mem c := p₆.mem_lt
    have y₆one : y₆.regs one = 1 := by
      rw [q₆ one (by simp) (by simp) (by simp) (by simp) (by simp), y₅one]
    have hnH : (stabGensAt O S (combPerm Rg)
        (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))).length ≤
        s5aAlloc CM d S.length L b :=
      by omega
    have hnT : (cosetReps O S (combPerm Rg)
        (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))).length ≤
        s5aAlloc CM d S.length L b :=
      by omega
    have hB5 : s5bAlloc (stabGensAt O S (combPerm Rg)
        (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))).length
        (cosetReps O S (combPerm Rg) (zPoints (RadicalRemovalW.RadicalF.searchAt d Z hz))).length ≤
        s5bAlloc (s5aAlloc CM d S.length L b) (s5aAlloc CM d S.length L b) := by
      unfold s5bAlloc; omega
    have hT5 := s5bTime_le hnH hnT
    obtain ⟨y₇, hy₇, p₇⟩ := stage5b_exec CP CM (w := w) y₆ hF₆ y₆one hH₆ hT₆
      (hfit.of_le (by omega))
    have q₇ : ∀ i : Fin (258 + (CP.r + CM.r)), i.val < 32 → i ≠ resHL → i ≠ resTL →
        i ≠ flag → i ≠ frontier → y₇.regs i = y₆.regs i := p₇.keep
    have m₇ : ∀ c < F₆, y₇.mem c = y₆.mem c := p₇.mem_lt
    have hF₇ := p₇.fr_eq
    wram_exec [hFD, y₅one]
    refine WP.of_execWithin hy₆ ?_
    refine WP.of_execWithin hy₇ ?_
    have hHL := p₇.gensL
    have hTL := p₇.repsL
    have hflag := p₇.flag_eq
    have hresH₇ : y₇.regs resH = y₆.regs resH := q₇ resH (by simp) (by simp) (by simp) (by simp)
      (by simp)
    have hresT₇ : y₇.regs resT = y₆.regs resT := q₇ resT (by simp) (by simp) (by simp) (by simp)
      (by simp)
    have hHL0 := hHL.1
    have hTL0 := hTL.1
    have hHLge := p₇.gensL_ge
    have hTLge := p₇.repsL_ge
    refine ⟨by rw [hT]; omega, ?_, by omega, by omega, fun c hc => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrr]
      refine ⟨hflag, ?_, ?_, hHL, hTL, by omega, by omega, by omega, by omega⟩
      · rw [hresH₇]
        exact (hH₆.mono_mem m₇).mono (by omega)
      · rw [hresT₇]
        exact (hT₆.mono_mem m₇).mono (by omega)
    · rw [m₇ c (by omega), m₆ c (by omega), m₁₅ c hc]
    · rw [q₇ pS (by simp) (by simp) (by simp) (by simp) (by simp),
        q₆ pS (by simp) (by simp) (by simp) (by simp) (by simp), hpS₅]
    · rw [q₇ dd (by simp) (by simp) (by simp) (by simp) (by simp),
        q₆ dd (by simp) (by simp) (by simp) (by simp) (by simp), hdd₅]
    · rw [q₇ beta (by simp) (by simp) (by simp) (by simp) (by simp),
        q₆ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta₅]
    · rw [q₇ half (by simp) (by simp) (by simp) (by simp) (by simp),
        q₆ half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf₅]

/-- **Lemma 9 on the word RAM, on renamed registers** (`exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents). -/
theorem exec_rename (CP : QuotientSolvableRadicalCode P16) (CM : MembershipCode O) {r' w : ℕ}
    (g : Fin (258 + (CP.r + CM.r)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {d L b f : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : GLListAt w x.mem (x.regs (g pS)) S f)
    (hb : ∀ g ∈ S, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ S}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc CP CM d S.length L b)) :
    ∃ y, ExecWithin w ((program CP CM).rename g) x y (time CP CM d S.length L b) ∧
      (match removeRadical O P16 S with
        | none => y.regs (g flag) = 0
        | some HT => y.regs (g flag) = 1 ∧
            GLPairListAt w y.mem (y.regs (g resH)) HT.1 (y.regs (g frontier)) ∧
            GLPairListAt w y.mem (y.regs (g resT)) HT.2 (y.regs (g frontier)) ∧
            GLListAt w y.mem (y.regs (g resHL)) HT.1 (y.regs (g frontier)) ∧
            GLListAt w y.mem (y.regs (g resTL)) HT.2 (y.regs (g frontier)) ∧
            f ≤ y.regs (g resH) ∧ f ≤ y.regs (g resT) ∧ f ≤ y.regs (g resHL) ∧
            f ≤ y.regs (g resTL)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CP CM d S.length L b ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pS) = x.regs (g pS) ∧ y.regs (g dd) = d ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CP CM hw (x.comap g) hf hdd hbeta hhalf hS hb hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end Main

end RemoveRadicalW

end SingleExponentialLIP.WordRAM
