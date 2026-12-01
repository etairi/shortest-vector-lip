import ShortestVectorLIP.WordRAM.Factoring.IntPolyW1
import CslibFrontier.Computability.WordRAM.Copy

/-!
# Lists of integer lists on the word RAM

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/`) compares integer lists and builds lists of them: the factors found in
`step35` (`alg33 … :: s.1`), the concatenation `factorSqf … ++ (trialDiv …).1` of `factor35`
(`Factoring/Algorithm.lean`), and lists of modular factors. This file provides these programs on
the layouts `IntListAt`, `IntListListAt` (`WordRAM/OracleContracts.lean`); since
`ZModListListAt L` is literally `IntListListAt (L.map ofZMod)` (`WordRAM/Factoring/PolyW1.lean`),
the list builders serve lists of lists over `ZMod p` as well (`call_exec_zmod`). No numbered
statement of the paper is proved here.

## Programs

* `IntListEqW.program` (`27` registers; `IntCmp` of `Bignum/Int.lean` in the bank `0, …, 17`): for
  integer lists `l₁`, `l₂` (`IntListAt`) with entries below `2 ^ K`, the register `res` gets
  `1` if `l₁ = l₂` and `0` otherwise (`0` at once for different lengths; otherwise the product of
  the indicators of equal entries), within `time |l₁| K = |l₁| (12 K + 48) + 9 ≤ 60 (P + 1)²`
  instructions. It writes no memory.
* `NilW.program` (`4` registers): the empty list of lists (one cell), `5` instructions.
* `PairW.program` (`7` registers): `[a, b]` from two pointers to integer lists (three cells),
  `9` instructions.
* `ConsW.program` (`15` registers; `ArrayCopy` of cslib-frontier in the bank `0, …, 6`): `x :: Ls`,
  copied fresh (`|Ls| + 2` cells), within `7 |Ls| + 17` instructions.
* `AppendW.program` (`15` registers; `ArrayCopy` twice): `A ++ B`, copied fresh
  (`|A| + |B| + 1` cells), within `7 (|A| + |B|) + 24` instructions.

The lists built share the integer lists they point to with the inputs. Each program has `exec`,
`exec_rename` and a calling convention `call`, `call_exec` (arguments copied into a low bank
`natBank h`, results copied back), and monotone costs.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Equality of integer lists -/

namespace IntListEqW

/-- Equal prefixes, one entry further. -/
theorem take_succ_eq_iff {l₁ l₂ : List ℤ} {n : ℕ} (h₁ : n < l₁.length) (h₂ : n < l₂.length) :
    l₁.take (n + 1) = l₂.take (n + 1) ↔ l₁.take n = l₂.take n ∧ l₁.getD n 0 = l₂.getD n 0 := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, Option.toList_some,
    Option.toList_some]
  constructor
  · intro h
    obtain ⟨hA, hB⟩ := List.append_inj h (by simp; omega)
    exact ⟨hA, List.singleton_inj.1 hB⟩
  · rintro ⟨hA, hB⟩
    rw [hA, hB]

/-- The first operand of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev cPa : Fin 27 := 12
/-- The second operand of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev cPb : Fin 27 := 13
/-- The answer of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev cOrd : Fin 27 := 14
/-- Input: the first integer list `l₁` (`IntListAt`; preserved). -/
abbrev pa : Fin 27 := 18
/-- Input: the second integer list `l₂` (`IntListAt`; preserved). -/
abbrev pb : Fin 27 := 19
/-- Output: `1` if `l₁ = l₂`, else `0`. -/
abbrev res : Fin 27 := 20
/-- Constant one. -/
abbrev one : Fin 27 := 21
/-- The length of `l₁`. -/
abbrev la : Fin 27 := 22
/-- The length of `l₂`. -/
abbrev lb : Fin 27 := 23
/-- The loop index `i`. -/
abbrev ii : Fin 27 := 24
/-- Address scratch. -/
abbrev addr : Fin 27 := 25
/-- Scratch: the indicator of equal entries. -/
abbrev t : Fin 27 := 26

/-- The bank of `IntCmp`. -/
theorem h18 : 18 ≤ 27 := by norm_num

/-- One entry: compare `l₁[i]` and `l₂[i]` (`IntCmp`), and multiply `res` by the indicator
`(1 − (ord − 1)) · ord` of `ord = 1`. -/
def body : Code .standard 27 := ram[
  addr ← pa + ii; addr ← addr + one; cPa ← *addr;
  addr ← pb + ii; addr ← addr + one; cPb ← *addr;
  ⟪IntCmp.program.rename (natBank h18)⟫;
  t ← cOrd - one; t ← one - t; t ← t * cOrd; res ← res * t;
  ii ← ii + one ]

/-- **Equality of integer lists**: `0` for different lengths; otherwise the product of the
indicators of equal entries. -/
def program : Code .standard 27 := ram[
  one ← #1; la ← *pa; lb ← *pb; res ← #0;
  if la = lb then [ res ← #1; ii ← #0; while ii < la do [ ⟪body⟫ ] ] else [ res ← #0 ] ]

/-- The instruction bound of one entry, for entries below `2 ^ K`. -/
def stepTime (K : ℕ) : ℕ := IntCmp.time (K + 1) (K + 1) + 11

/-- The instruction bound for `|l₁| = L` and entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := L * (stepTime K + 2) + 9

/-- The loop invariant after `n` entries. -/
def Inv (A B L : ℕ) (M : ℕ → ℕ) (l₁ l₂ : List ℤ) (n : ℕ) (y : Data 27) : Prop :=
  y.regs pa = A ∧ y.regs pb = B ∧ y.regs one = 1 ∧ y.regs la = L ∧
    y.regs res = (if l₁.take n = l₂.take n then 1 else 0) ∧ y.mem = M

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l₁ l₂ : List ℤ} {A B f K : ℕ} {M : ℕ → ℕ}
    (hl₁ : IntListAt w M A l₁ f) (hl₂ : IntListAt w M B l₂ f) (hlen : l₁.length = l₂.length)
    (hK₁ : IntListBound l₁ K) (hK₂ : IntListBound l₂ K) (hfit : Fits w f) (y : Data 27)
    (hy : Inv A B l₁.length M l₁ l₂ (y.regs ii) y) (hn : y.regs ii < l₁.length) :
    ∃ z, ExecWithin w body y z (stepTime K) ∧ Inv A B l₁.length M l₁ l₂ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hpb, hone, hla, hres, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hres ⊢
  have hA := hl₁.1
  have hB := hl₂.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (A + n + 1) := hfit.of_le (by omega)
  have hfb : Fits w (B + n + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  obtain ⟨P₁, hP₁⟩ : ∃ P, M (A + 1 + n) = P := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, M (B + 1 + n) = P := ⟨_, rfl⟩
  have hint₁ : IntAt w M P₁ (l₁.getD n 0) f := by
    rw [← hP₁, List.getD_eq_getElem _ _ hn]
    exact hl₁.2.2 n hn
  have hint₂ : IntAt w M P₂ (l₂.getD n 0) f := by
    rw [← hP₂, List.getD_eq_getElem _ _ (by omega)]
    exact hl₂.2.2 n (by omega)
  have hr₁ : y.mem (A + n + 1) = P₁ := by rw [hM, show A + n + 1 = A + 1 + n by omega, hP₁]
  have hr₂ : y.mem (B + n + 1) = P₂ := by rw [hM, show B + n + 1 = B + 1 + n by omega, hP₂]
  unfold body stepTime
  wram_exec [hpa, hpb, hone, hnv, hr₁, hr₂]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = M := by subst hy₁; rw [← hM]; rfl
  wram_call (IntCmp.exec hw (y₁.comap (natBank h18)) (z₁ := l₁.getD n 0) (z₂ := l₂.getD n 0)
    (f := f) (by show IntAt w y₁.mem (y₁.regs cPa) _ f; rw [em₁]; subst hy₁; wram_simp
                 exact hint₁)
    (by show IntAt w y₁.mem (y₁.regs cPb) _ f; rw [em₁]; subst hy₁; wram_simp
        exact hint₂) hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hord, hmem, -, -⟩, hout⟩
  have hreg (q : Fin 27) (hq : 18 ≤ q.val := by decide) : y₂.regs q = y₁.regs q :=
    hout q (natBank_ne h18 hq)
  have k₂ : y₂.regs res = (if l₁.take n = l₂.take n then 1 else 0) ∧ y₂.regs one = 1 ∧
      y₂.regs ii = n ∧ y₂.regs pa = A ∧ y₂.regs pb = B ∧ y₂.regs la = l₁.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hreg _]; subst hy₁; wram_simp [hres, hone, hnv, hpa, hpb, hla])
  obtain ⟨k₂res, k₂one, k₂ii, k₂pa, k₂pb, k₂la⟩ := k₂
  obtain ⟨O, hO⟩ : ∃ O, y₂.regs cOrd = O := ⟨_, rfl⟩
  have hOv : O = if l₁.getD n 0 < l₂.getD n 0 then 0 else if l₁.getD n 0 = l₂.getD n 0 then 1
      else 2 := by rw [← hO]; exact hord
  have hO2 : O ≤ 2 := by rw [hOv]; split_ifs <;> omega
  have hT : (1 - (O - 1)) * O = if l₁.getD n 0 = l₂.getD n 0 then 1 else 0 := by
    rw [hOv]
    split_ifs <;> omega
  have hR : (if l₁.take n = l₂.take n then 1 else 0) * (if l₁.getD n 0 = l₂.getD n 0 then 1 else 0) =
      if l₁.take (n + 1) = l₂.take (n + 1) then 1 else 0 := by
    have key := take_succ_eq_iff hn (show n < l₂.length by omega)
    by_cases h : l₁.take (n + 1) = l₂.take (n + 1)
    · obtain ⟨h₁, h₂⟩ := key.1 h
      rw [ite_eq_left h, ite_eq_left h₁, ite_eq_left h₂]
    · rw [ite_eq_right h]
      by_cases h₁ : l₁.take n = l₂.take n
      · rw [ite_eq_left h₁, ite_eq_right (fun h₂ => h (key.2 ⟨h₁, h₂⟩))]
      · rw [ite_eq_right h₁, zero_mul]
  obtain ⟨E, hE⟩ : ∃ E, (if l₁.getD n 0 = l₂.getD n 0 then 1 else 0) = E := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R, (if l₁.take n = l₂.take n then 1 else 0) = R := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R, (if l₁.take (n + 1) = l₂.take (n + 1) then 1 else 0) = R := ⟨_, rfl⟩
  have hE1 : E ≤ 1 := by rw [← hE]; split_ifs <;> omega
  have hR1 : R₁ ≤ 1 := by rw [← hR₁]; split_ifs <;> omega
  rw [hE] at hT
  rw [hE, hR₀, hR₁] at hR
  rw [hR₀] at k₂res
  have hd₁ := digitLen_natAbs_le_succ hw (hK₁.getD n)
  have hd₂ := digitLen_natAbs_le_succ hw (hK₂.getD n)
  wram_exec [hO, k₂one, k₂res, hT, hR, k₂ii]
  refine ⟨by unfold IntCmp.time; omega, ?_, by wram_simp⟩
  unfold Inv
  wram_simp [k₂pa, k₂pb, k₂one, k₂la, hmem, em₁]
  exact hR₁.symm

/-- **Equality of integer lists on the word RAM.** For integer lists `l₁` at `pa` and `l₂` at `pb`
(`IntListAt`) below an address `f` that fits a word, with entries below `2 ^ K`, the program leaves
`1` in `res` if `l₁ = l₂` and `0` otherwise, within `time |l₁| K` instructions. Memory, `pa` and
`pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {l₁ l₂ : List ℤ} {f K : ℕ}
    (hl₁ : IntListAt w x.mem (x.regs pa) l₁ f) (hl₂ : IntListAt w x.mem (x.regs pb) l₂ f)
    (hK₁ : IntListBound l₁ K) (hK₂ : IntListBound l₂ K) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time l₁.length K) ∧
      y.regs res = (if l₁ = l₂ then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at hl₁ ⊢
  rw [hB] at hl₂ ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hmA : x.mem A = l₁.length := hl₁.2.1
  have hmB : x.mem B = l₂.length := hl₂.2.1
  have hfL₁ : Fits w l₁.length := hfit.of_le (by have := hl₁.1; omega)
  have hfL₂ : Fits w l₂.length := hfit.of_le (by have := hl₂.1; omega)
  unfold program
  by_cases hlen : l₁.length = l₂.length
  · wram_exec [hA, hB, hmA, hmB, hlen]
    refine WP.name fun x₀ hx₀ => ?_
    have hI : Inv A B l₁.length x.mem l₁ l₂ (x₀.regs ii) x₀ := by
      subst hx₀
      unfold Inv
      wram_simp [hA, hB, hlen]
      simp
    have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
    obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := l₁.length)
      (T := stepTime K) (body := body) (fun n y => Inv A B l₁.length x.mem l₁ l₂ n y)
      (fun y hy => hy.2.2.2.1) (fun y hy hn => body_step hw hl₁ hl₂ hlen hK₁ hK₂ hfit y hy hn)
      (by omega) hI
    rw [hi₀, Nat.sub_zero] at hy
    refine WP.of_execWithin hy ?_
    obtain ⟨hpa', hpb', -, -, hres', hM'⟩ := hyI
    rw [List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)] at hres'
    exact ⟨by unfold time; omega, hres', hM', hpa', hpb'⟩
  · wram_exec [hA, hB, hmA, hmB, hlen]
    refine ⟨by unfold time; omega, by wram_simp; rw [ite_eq_right (fun h => hlen (by rw [h]))],
      by wram_simp, by wram_simp [hA], by wram_simp [hB]⟩

/-- `IntListEqW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 27 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l₁ l₂ : List ℤ} {f K : ℕ} (hl₁ : IntListAt w x.mem (x.regs (g pa)) l₁ f)
    (hl₂ : IntListAt w x.mem (x.regs (g pb)) l₂ f) (hK₁ : IntListBound l₁ K)
    (hK₂ : IntListBound l₂ K) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time l₁.length K) ∧
      y.regs (g res) = (if l₁ = l₂ then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hl₁ hl₂ hK₁ hK₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

/-- Call `IntListEqW.program` in the bank `0, …, 26` of a file of `n ≥ 27` registers: copy the
arguments from `rpa`, `rpb`, run, copy the answer to `rres`. -/
def call {n : ℕ} (h : 27 ≤ n) (rpa rpb rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bpb := g pb; let bres := g res
  ram[ bpa ← rpa; bpb ← rpb; ⟪program.rename g⟫; rres ← bres ]

/-- **Calling the equality test.** `IntListEqW.exec` through `call`, for caller registers outside
the bank: `1` in `rres` if `l₁ = l₂` and `0` otherwise; memory and every register outside the bank
other than `rres` are unchanged. -/
theorem call_exec {n w : ℕ} (h : 27 ≤ n) {rpa rpb rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hw : 2 ≤ w) (x : Data n) {l₁ l₂ : List ℤ} {f K : ℕ}
    (hl₁ : IntListAt w x.mem (x.regs rpa) l₁ f) (hl₂ : IntListAt w x.mem (x.regs rpb) l₂ f)
    (hK₁ : IntListBound l₁ K) (hK₂ : IntListBound l₂ K) (hfit : Fits w f) :
    ∃ y, ExecWithin w (call h rpa rpb rres) x y (time l₁.length K + 3) ∧
      y.regs rres = (if l₁ = l₂ then 1 else 0) ∧ y.mem = x.mem ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (IntListEqW.exec hw (x₁.comap (natBank h)) (l₁ := l₁) (l₂ := l₂) (f := f) (K := K)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pa)) l₁ f; rw [em₁, e₁]; exact hl₁)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pb)) l₂ f; rw [em₁, e₂]; exact hl₂)
    hK₁ hK₂ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hmem, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; rw [hmem, em₁], fun j hj h1 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

/-- `IntListEqW.time` is monotone. -/
theorem time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : time L K ≤ time L' K' := by
  unfold time stepTime IntCmp.time
  have := Nat.mul_le_mul hL (show 6 * (K + 1 + (K + 1)) + 23 + 11 + 2 ≤
    6 * (K' + 1 + (K' + 1)) + 23 + 11 + 2 by omega)
  omega

/-- **The instruction bound is polynomial**: `time L K ≤ 60 (P + 1)²` for `L, K ≤ P`. -/
theorem time_le_poly {L K P : ℕ} (hL : L ≤ P) (hK : K ≤ P) : time L K ≤ 60 * (P + 1) ^ 2 := by
  have h₁ := time_mono hL hK
  have h₂ : time P P ≤ 60 * (P + 1) ^ 2 := by
    unfold time stepTime IntCmp.time
    ring_nf
    omega
  omega

end IntListEqW

/-! ### The empty list of lists -/

namespace NilW

/-- The frontier. -/
abbrev frontier : Fin 4 := 0
/-- Output: the address of the empty list. -/
abbrev res : Fin 4 := 1
/-- Constant one. -/
abbrev one : Fin 4 := 2
/-- Constant zero. -/
abbrev zero : Fin 4 := 3

/-- **The empty list of lists**: the length cell `0` at the frontier. -/
def program : Code .standard 4 := ram[
  res ← frontier; zero ← #0; *res ← zero; one ← #1; frontier ← res + one ]

/-- The instruction count. -/
def time : ℕ := 5

/-- **The empty list of lists on the word RAM.** The program writes the length cell `0` at the
frontier `f`, leaves `f` in `res` and sets the frontier to `f + 1`, within `5` instructions. Memory
below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 4) {f : ℕ} (hf : x.regs frontier = f)
    (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧ IntListListAt w y.mem f [] (f + 1) ∧
      y.regs frontier = f + 1 ∧ (∀ q < f, y.mem q = x.mem q) := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hf]
  refine ⟨by wram_simp, ⟨by simp, by wram_simp; rfl, fun i hi => absurd hi (by simp)⟩, by wram_simp,
    fun q hq => by wram_simp⟩

/-- `NilW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 4 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {f : ℕ} (hf : x.regs (g frontier) = f) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      IntListListAt w y.mem f [] (f + 1) ∧ y.regs (g frontier) = f + 1 ∧
      (∀ q < f, y.mem q = x.mem q) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

/-- Call `NilW.program` in the bank `0, …, 3` of a file of `n ≥ 4` registers: copy the frontier
from `rfr`, run, copy the address of the empty list to `rres` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 4 ≤ n) (rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bfr := g frontier; let bres := g res
  ram[ bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the empty list.** `NilW.exec` through `call`, for caller registers outside the bank:
the empty list of lists at the frontier `f`, its address in `rres`, the frontier `f + 1` in `rfr`;
every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 4 ≤ n) {rfr rres : Fin n}
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n) {f : ℕ}
    (hf : x.regs rfr = f) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w (call h rfr rres) x y (time + 3) ∧ y.regs rres = f ∧
      IntListListAt w y.mem f [] (f + 1) ∧ y.regs rfr = f + 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (NilW.exec hw (x₁.comap (natBank h)) (f := f) e₁ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `NilW.call_exec` for lists of lists over `ZMod p` (`ZModListListAt`). -/
theorem call_exec_zmod {n w p : ℕ} (h : 4 ≤ n) {rfr rres : Fin n}
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {f : ℕ} (hf : x.regs rfr = f) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w (call h rfr rres) x y (time + 3) ∧ y.regs rres = f ∧
      ZModListListAt w y.mem f ([] : List (List (ZMod p))) (f + 1) ∧ y.regs rfr = f + 1 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j :=
  call_exec h hrres hrf hw x hf hfit

end NilW

/-! ### The list of two integer lists -/

namespace PairW

/-- Input: the first integer list (preserved). -/
abbrev pa : Fin 7 := 0
/-- Input: the second integer list (preserved). -/
abbrev pb : Fin 7 := 1
/-- The frontier. -/
abbrev frontier : Fin 7 := 2
/-- Output: the address of the pair. -/
abbrev res : Fin 7 := 3
/-- Constant one. -/
abbrev one : Fin 7 := 4
/-- Constant two. -/
abbrev two : Fin 7 := 5
/-- Address scratch. -/
abbrev addr : Fin 7 := 6

/-- **The list `[a, b]`**: the length `2` and the two pointers at the frontier. -/
def program : Code .standard 7 := ram[
  res ← frontier; two ← #2; *res ← two; one ← #1; addr ← res + one; *addr ← pa;
  addr ← addr + one; *addr ← pb; frontier ← addr + one ]

/-- The instruction count. -/
def time : ℕ := 9

/-- **The pair on the word RAM.** For integer lists `a` at `pa` and `b` at `pb` (`IntListAt`) below
the frontier `f`, the program writes `[a, b]` (`IntListListAt`, the lists shared) at `f`, leaves
`f` in `res` and sets the frontier to `f + 3`, within `9` instructions. Memory below `f`, `pa` and
`pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 7) {a b : List ℤ} {f : ℕ} (hf : x.regs frontier = f)
    (ha : IntListAt w x.mem (x.regs pa) a f) (hb : IntListAt w x.mem (x.regs pb) b f)
    (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      IntListListAt w y.mem f [a, b] (f + 3) ∧ y.regs frontier = f + 3 ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hA, hB]
  wram_simp
  simp only [Data.write_mem, Data.set_mem]
  have hm : ∀ q < f, Function.update (Function.update (Function.update x.mem f 2) (f + 1) A)
      (f + 1 + 1) B q = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨⟨by simp, ?_, fun i hi => ?_⟩, hm, hA, hB⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    rfl
  · rcases i with _ | _ | i
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (ha.mono_mem hm).mono (by omega)
    · rw [show f + 1 + (0 + 1) = f + 1 + 1 by omega, Function.update_self]
      exact (hb.mono_mem hm).mono (by omega)
    · simp at hi

/-- `PairW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 7 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a b : List ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (ha : IntListAt w x.mem (x.regs (g pa)) a f) (hb : IntListAt w x.mem (x.regs (g pb)) b f)
    (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      IntListListAt w y.mem f [a, b] (f + 3) ∧ y.regs (g frontier) = f + 3 ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `PairW.program` in the bank `0, …, 6` of a file of `n ≥ 7` registers: copy the arguments
from `rpa`, `rpb`, `rfr`, run, copy the address of the pair to `rres` and the new frontier to
`rfr`. -/
def call {n : ℕ} (h : 7 ≤ n) (rpa rpb rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bpb := g pb; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bpb ← rpb; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the pair.** `PairW.exec` through `call`, for caller registers outside the bank:
`[a, b]` at the frontier `f`, its address in `rres`, the frontier `f + 3` in `rfr`; every register
outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 7 ≤ n) {rpa rpb rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {a b : List ℤ} {f : ℕ} (hf : x.regs rfr = f) (ha : IntListAt w x.mem (x.regs rpa) a f)
    (hb : IntListAt w x.mem (x.regs rpb) b f) (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w (call h rpa rpb rfr rres) x y (time + 5) ∧ y.regs rres = f ∧
      IntListListAt w y.mem f [a, b] (f + 3) ∧ y.regs rfr = f + 3 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (PairW.exec hw (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₂]; exact ha)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₃]; exact hb) hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `PairW.call_exec` for lists over `ZMod p`: `[a, b]` in the layout `ZModListListAt` from `a`, `b`
in the layout `ZModListAt`. -/
theorem call_exec_zmod {n w p : ℕ} (h : 7 ≤ n) {rpa rpb rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {a b : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f) (ha : ZModListAt w x.mem (x.regs rpa) a f)
    (hb : ZModListAt w x.mem (x.regs rpb) b f) (hfit : Fits w (f + 3)) :
    ∃ y, ExecWithin w (call h rpa rpb rfr rres) x y (time + 5) ∧ y.regs rres = f ∧
      ZModListListAt w y.mem f [a, b] (f + 3) ∧ y.regs rfr = f + 3 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j :=
  call_exec h hrpb hrfr hrres hrf hw x hf ha hb hfit

end PairW

/-! ### Copying pointer arrays -/

namespace ListCopyW

/-- **cslib-frontier's `ArrayCopy` in the bank `0, …, 6`**: copying `k` words from `s` to `d`, for a
source below the destination; the registers from `7` on are unchanged. -/
theorem copy_exec {r w : ℕ} (h : 7 ≤ r) (x : Data r) {s d k : ℕ}
    (hs : x.regs (natBank h ArrayCopy.src) = s) (hd : x.regs (natBank h ArrayCopy.dst) = d)
    (hk : x.regs (natBank h ArrayCopy.len) = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : s + k ≤ d) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank h)) x y (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧
      ∀ q : Fin r, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank h)).regs ArrayCopy.src = s := hs
  have hd' : (x.comap (natBank h)).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap (natBank h)).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective h)
    (ArrayCopy.exec (x.comap (natBank h)) h1 (by rw [hs', hk']; exact hfs)
      (by rw [hd', hk']; exact hfd) (by rw [hs', hd', hk']; exact hdisj))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q (natBank_ne h hq)⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

end ListCopyW

/-! ### Prepending an integer list to a list of lists -/

namespace ConsW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 15 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 15 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 15 := 2
/-- Input: the integer list `x` (`IntListAt`; preserved). -/
abbrev px : Fin 15 := 7
/-- Input: the list of lists `Ls` (`IntListListAt`; preserved). -/
abbrev pl : Fin 15 := 8
/-- The frontier. -/
abbrev frontier : Fin 15 := 9
/-- Output: the address of `x :: Ls`. -/
abbrev res : Fin 15 := 10
/-- Constant one. -/
abbrev one : Fin 15 := 11
/-- Constant two. -/
abbrev two : Fin 15 := 12
/-- The length `|Ls|`. -/
abbrev ln : Fin 15 := 13
/-- Address scratch. -/
abbrev addr : Fin 15 := 14

/-- The bank of `ArrayCopy`. -/
theorem h7 : 7 ≤ 15 := by norm_num

/-- **The list `x :: Ls`**, copied fresh: the length `|Ls| + 1`, the pointer to `x`, then the
pointer cells of `Ls` (`ArrayCopy`). -/
def program : Code .standard 15 := ram[
  one ← #1; two ← #2; ln ← *pl; res ← frontier; addr ← ln + one; *res ← addr;
  addr ← res + one; *addr ← px;
  cSrc ← pl + one; cDst ← res + two; cLen ← ln;
  ⟪ArrayCopy.program.rename (natBank h7)⟫;
  addr ← res + ln; frontier ← addr + two ]

/-- The instruction bound for `|Ls| = N`. -/
def time (N : ℕ) : ℕ := 7 * N + 17

/-- The cells allocated for `|Ls| = N`. -/
def alloc (N : ℕ) : ℕ := N + 2

/-- **Prepending on the word RAM.** For an integer list `x` at `px` (`IntListAt`) and a list of
integer lists `Ls` at `pl` (`IntListListAt`), both below the frontier `f`, the program writes
`x :: Ls` (`IntListListAt`, the lists shared) at `f`, leaves `f` in `res` and sets the frontier to
`f + |Ls| + 2`, within `time |Ls|` instructions. Memory below `f`, `px` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 15) {a : List ℤ} {Ls : List (List ℤ)} {f : ℕ}
    (hf : x.regs frontier = f) (ha : IntListAt w x.mem (x.regs px) a f)
    (hLs : IntListListAt w x.mem (x.regs pl) Ls f) (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w program x y (time Ls.length) ∧ y.regs res = f ∧
      IntListListAt w y.mem f (a :: Ls) (f + alloc Ls.length) ∧
      y.regs frontier = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs px = x.regs px ∧ y.regs pl = x.regs pl := by
  obtain ⟨X, hX⟩ : ∃ X, x.regs px = X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, x.regs pl = P := ⟨_, rfl⟩
  rw [hX] at ha ⊢
  rw [hP] at hLs ⊢
  obtain ⟨N, hN⟩ : ∃ N, Ls.length = N := ⟨_, rfl⟩
  rw [hN]
  unfold alloc at hfit ⊢
  rw [hN] at hfit
  have hPf : P + N < f := by have := hLs.1; omega
  have hmP : x.mem P = N := by rw [← hN]; exact hLs.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (f + 1) := hfit.of_le (by omega)
  have hfb : Fits w (f + N) := hfit.of_le (by omega)
  have hfc : Fits w (N + 1) := hfit.of_le (by omega)
  have hfd : Fits w (P + 1) := hfit.of_le (by omega)
  have hfe : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hX, hP, hmP]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update (Function.update x.mem f (N + 1)) (f + 1) X := by
    subst hx₁; rfl
  have c₁ : x₁.regs (natBank h7 ArrayCopy.src) = P + 1 := by
    show x₁.regs cSrc = P + 1
    subst hx₁; wram_simp
  have c₂ : x₁.regs (natBank h7 ArrayCopy.dst) = f + 2 := by
    show x₁.regs cDst = f + 2
    subst hx₁; wram_simp
  have c₃ : x₁.regs (natBank h7 ArrayCopy.len) = N := by
    show x₁.regs cLen = N
    subst hx₁; wram_simp
  have k₁ : x₁.regs res = f ∧ x₁.regs ln = N ∧ x₁.regs two = 2 ∧ x₁.regs px = X ∧
      x₁.regs pl = P := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hX, hP]
  obtain ⟨k₁res, k₁ln, k₁two, k₁px, k₁pl⟩ := k₁
  wram_call (ListCopyW.copy_exec h7 x₁ c₁ c₂ c₃ h1 (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (by omega)) with y₂ ⟨hm₂, hr₂⟩
  have hreg (q : Fin 15) (hq : 7 ≤ q.val := by decide) : y₂.regs q = x₁.regs q := hr₂ q hq
  have hfg : Fits w (f + N + 2) := hfit.of_le (by omega)
  wram_exec [hreg res, k₁res, hreg ln, k₁ln, hreg two, k₁two]
  have hmem : ∀ q < f, y₂.mem q = x.mem q := fun q hq => by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hc₀ : y₂.mem f = N + 1 := by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega),
      Function.update_self]
  have hc₁ : y₂.mem (f + 1) = X := by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_self]
  have hc₂ : ∀ j < N, y₂.mem (f + 2 + j) = x.mem (P + 1 + j) := fun j hj => by
    rw [hm₂, ArrayCopy.copyPrefix_read hj, em₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨by unfold time; omega, by wram_simp [hreg res, k₁res], ⟨by simp; omega, ?_, ?_⟩,
    by wram_simp; omega, fun q hq => by wram_simp; exact hmem q hq,
    by wram_simp [hreg px, k₁px], by wram_simp [hreg pl, k₁pl]⟩
  · wram_simp
    rw [hc₀, List.length_cons, hN]
  · intro i hi
    wram_simp
    rcases i with _ | j
    · rw [Nat.add_zero, hc₁]
      exact (ha.mono_mem hmem).mono (by omega)
    · rw [List.length_cons] at hi
      rw [show f + 1 + (j + 1) = f + 2 + j by omega, hc₂ j (by omega), List.getElem_cons_succ]
      exact ((hLs.2.2 j (by omega)).mono_mem hmem).mono (by omega)

/-- `ConsW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 15 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a : List ℤ} {Ls : List (List ℤ)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (ha : IntListAt w x.mem (x.regs (g px)) a f)
    (hLs : IntListListAt w x.mem (x.regs (g pl)) Ls f) (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Ls.length) ∧ y.regs (g res) = f ∧
      IntListListAt w y.mem f (a :: Ls) (f + alloc Ls.length) ∧
      y.regs (g frontier) = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g px) = x.regs (g px) ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf ha hLs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `ConsW.program` in the bank `0, …, 14` of a file of `n ≥ 15` registers: copy the
arguments from `rpx`, `rpl`, `rfr`, run, copy the address of `x :: Ls` to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 15 ≤ n) (rpx rpl rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpx := g px; let bpl := g pl; let bfr := g frontier; let bres := g res
  ram[ bpx ← rpx; bpl ← rpl; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the prepending.** `ConsW.exec` through `call`, for caller registers outside the bank:
`x :: Ls` at the frontier `f`, its address in `rres`, the frontier `f + |Ls| + 2` in `rfr`; every
register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 15 ≤ n) {rpx rpl rfr rres : Fin n}
    (hrpl : ∀ i, natBank h i ≠ rpl) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {a : List ℤ} {Ls : List (List ℤ)} {f : ℕ} (hf : x.regs rfr = f)
    (ha : IntListAt w x.mem (x.regs rpx) a f) (hLs : IntListListAt w x.mem (x.regs rpl) Ls f)
    (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w (call h rpx rpl rfr rres) x y (time Ls.length + 5) ∧ y.regs rres = f ∧
      IntListListAt w y.mem f (a :: Ls) (f + alloc Ls.length) ∧
      y.regs rfr = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h px) = x.regs rpx := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pl) = x.regs rpl := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (ConsW.exec hw (x₁.comap (natBank h)) (a := a) (Ls := Ls) (f := f) e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h px)) a f; rw [em₁, e₂]; exact ha)
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pl)) Ls f; rw [em₁, e₃]; exact hLs)
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `ConsW.call_exec` for lists over `ZMod p`: `x :: Ls` in the layout `ZModListListAt`. -/
theorem call_exec_zmod {n w p : ℕ} (h : 15 ≤ n) {rpx rpl rfr rres : Fin n}
    (hrpl : ∀ i, natBank h i ≠ rpl) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {a : List (ZMod p)} {Ls : List (List (ZMod p))} {f : ℕ} (hf : x.regs rfr = f)
    (ha : ZModListAt w x.mem (x.regs rpx) a f) (hLs : ZModListListAt w x.mem (x.regs rpl) Ls f)
    (hfit : Fits w (f + alloc Ls.length)) :
    ∃ y, ExecWithin w (call h rpx rpl rfr rres) x y (time Ls.length + 5) ∧ y.regs rres = f ∧
      ZModListListAt w y.mem f (a :: Ls) (f + alloc Ls.length) ∧
      y.regs rfr = f + alloc Ls.length ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  have h := call_exec h hrpl hrfr hrres hrf hw x (a := ofZMod a) (Ls := Ls.map ofZMod) hf ha hLs
    (by rw [List.length_map]; exact hfit)
  rw [List.length_map] at h
  exact h

/-- `ConsW.time` is monotone. -/
theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time
  omega

/-- `ConsW.alloc` is monotone. -/
theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

/-- **The instruction bound is linear**: `time N ≤ 24 (P + 1)` for `N ≤ P`. -/
theorem time_le_poly {N P : ℕ} (hN : N ≤ P) : time N ≤ 24 * (P + 1) := by
  unfold time
  omega

/-- **The memory bound is linear**: `alloc N ≤ 2 (P + 1)` for `N ≤ P`. -/
theorem alloc_le_poly {N P : ℕ} (hN : N ≤ P) : alloc N ≤ 2 * (P + 1) := by
  unfold alloc
  omega

end ConsW

/-! ### Concatenating two lists of lists -/

namespace AppendW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 15 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 15 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 15 := 2
/-- Input: the first list of lists `A` (`IntListListAt`; preserved). -/
abbrev pa : Fin 15 := 7
/-- Input: the second list of lists `B` (`IntListListAt`; preserved). -/
abbrev pb : Fin 15 := 8
/-- The frontier. -/
abbrev frontier : Fin 15 := 9
/-- Output: the address of `A ++ B`. -/
abbrev res : Fin 15 := 10
/-- Constant one. -/
abbrev one : Fin 15 := 11
/-- The length `|A|`. -/
abbrev la : Fin 15 := 12
/-- The length `|B|`. -/
abbrev lb : Fin 15 := 13
/-- Address scratch. -/
abbrev addr : Fin 15 := 14

/-- The bank of `ArrayCopy`. -/
theorem h7 : 7 ≤ 15 := by norm_num

/-- **The list `A ++ B`**, copied fresh: the length `|A| + |B|`, then the pointer cells of `A` and
of `B` (`ArrayCopy` twice). -/
def program : Code .standard 15 := ram[
  one ← #1; la ← *pa; lb ← *pb; res ← frontier; addr ← la + lb; *res ← addr;
  cSrc ← pa + one; cDst ← res + one; cLen ← la;
  ⟪ArrayCopy.program.rename (natBank h7)⟫;
  cSrc ← pb + one; addr ← res + one; cDst ← addr + la; cLen ← lb;
  ⟪ArrayCopy.program.rename (natBank h7)⟫;
  addr ← res + la; addr ← addr + lb; frontier ← addr + one ]

/-- The instruction bound for `|A| + |B| = N`. -/
def time (N : ℕ) : ℕ := 7 * N + 24

/-- The cells allocated for `|A| + |B| = N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- **Concatenation on the word RAM.** For lists of integer lists `A` at `pa` and `B` at `pb`
(`IntListListAt`) below the frontier `f`, the program writes `A ++ B` (`IntListListAt`, the lists
shared) at `f`, leaves `f` in `res` and sets the frontier to `f + |A| + |B| + 1`, within
`time (|A| + |B|)` instructions. Memory below `f`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 15) {A B : List (List ℤ)} {f : ℕ}
    (hf : x.regs frontier = f) (hA : IntListListAt w x.mem (x.regs pa) A f)
    (hB : IntListListAt w x.mem (x.regs pb) B f)
    (hfit : Fits w (f + alloc (A.length + B.length))) :
    ∃ y, ExecWithin w program x y (time (A.length + B.length)) ∧ y.regs res = f ∧
      IntListListAt w y.mem f (A ++ B) (f + alloc (A.length + B.length)) ∧
      y.regs frontier = f + alloc (A.length + B.length) ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ P, x.regs pa = P := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P, x.regs pb = P := ⟨_, rfl⟩
  rw [hPA] at hA ⊢
  rw [hPB] at hB ⊢
  obtain ⟨NA, hNA⟩ : ∃ N, A.length = N := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ N, B.length = N := ⟨_, rfl⟩
  rw [hNA, hNB]
  unfold alloc at hfit ⊢
  rw [hNA, hNB] at hfit
  have hPAf : PA + NA < f := by have := hA.1; omega
  have hPBf : PB + NB < f := by have := hB.1; omega
  have hmA : x.mem PA = NA := by rw [← hNA]; exact hA.2.1
  have hmB : x.mem PB = NB := by rw [← hNB]; exact hB.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (f + 1) := hfit.of_le (by omega)
  have hfb : Fits w (NA + NB) := hfit.of_le (by omega)
  have hfc : Fits w (PA + 1) := hfit.of_le (by omega)
  have hfd : Fits w (PB + 1) := hfit.of_le (by omega)
  have hfe : Fits w (f + 1 + NA) := hfit.of_le (by omega)
  have hff : Fits w (f + NA) := hfit.of_le (by omega)
  have hfg : Fits w (f + NA + NB) := hfit.of_le (by omega)
  have hfh : Fits w (f + NA + NB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hPB, hmA, hmB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f (NA + NB) := by subst hx₁; rfl
  have c₁ : x₁.regs (natBank h7 ArrayCopy.src) = PA + 1 := by
    show x₁.regs cSrc = PA + 1
    subst hx₁; wram_simp
  have c₂ : x₁.regs (natBank h7 ArrayCopy.dst) = f + 1 := by
    show x₁.regs cDst = f + 1
    subst hx₁; wram_simp
  have c₃ : x₁.regs (natBank h7 ArrayCopy.len) = NA := by
    show x₁.regs cLen = NA
    subst hx₁; wram_simp
  have k₁ : x₁.regs res = f ∧ x₁.regs la = NA ∧ x₁.regs lb = NB ∧ x₁.regs one = 1 ∧
      x₁.regs pa = PA ∧ x₁.regs pb = PB := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPA, hPB]
  obtain ⟨k₁res, k₁la, k₁lb, k₁one, k₁pa, k₁pb⟩ := k₁
  wram_call (ListCopyW.copy_exec h7 x₁ c₁ c₂ c₃ h1 (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (by omega)) with y₂ ⟨hm₂, hr₂⟩
  have hreg₂ (q : Fin 15) (hq : 7 ≤ q.val := by decide) : y₂.regs q = x₁.regs q := hr₂ q hq
  wram_exec [hreg₂ pb, k₁pb, hreg₂ one, k₁one, hreg₂ res, k₁res, hreg₂ la, k₁la, hreg₂ lb, k₁lb]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₄ : x₃.regs (natBank h7 ArrayCopy.src) = PB + 1 := by
    show x₃.regs cSrc = PB + 1
    subst hx₃; wram_simp
  have c₅ : x₃.regs (natBank h7 ArrayCopy.dst) = f + 1 + NA := by
    show x₃.regs cDst = f + 1 + NA
    subst hx₃; wram_simp
  have c₆ : x₃.regs (natBank h7 ArrayCopy.len) = NB := by
    show x₃.regs cLen = NB
    subst hx₃; wram_simp
  have k₃ : x₃.regs res = f ∧ x₃.regs la = NA ∧ x₃.regs lb = NB ∧ x₃.regs one = 1 ∧
      x₃.regs pa = PA ∧ x₃.regs pb = PB := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hreg₂ res, k₁res, hreg₂ la, k₁la, hreg₂ lb, k₁lb, hreg₂ one, k₁one, hreg₂ pa,
        k₁pa, hreg₂ pb, k₁pb]
  obtain ⟨k₃res, k₃la, k₃lb, k₃one, k₃pa, k₃pb⟩ := k₃
  wram_call (ListCopyW.copy_exec h7 x₃ c₄ c₅ c₆ h1 (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (by omega)) with y₄ ⟨hm₄, hr₄⟩
  have hreg₄ (q : Fin 15) (hq : 7 ≤ q.val := by decide) : y₄.regs q = x₃.regs q := hr₄ q hq
  wram_exec [hreg₄ res, k₃res, hreg₄ la, k₃la, hreg₄ lb, k₃lb, hreg₄ one, k₃one]
  have hmem : ∀ q < f, y₄.mem q = x.mem q := fun q hq => by
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), em₃, hm₂,
      ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
  have hc₀ : y₄.mem f = NA + NB := by
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), em₃, hm₂,
      ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_self]
  have hcA : ∀ i < NA, y₄.mem (f + 1 + i) = x.mem (PA + 1 + i) := fun i hi => by
    rw [hm₄, ArrayCopy.copyPrefix_outside (by omega), em₃, hm₂, ArrayCopy.copyPrefix_read hi,
      em₁, Function.update_of_ne (by omega)]
  have hcB : ∀ j < NB, y₄.mem (f + 1 + NA + j) = x.mem (PB + 1 + j) := fun j hj => by
    rw [hm₄, ArrayCopy.copyPrefix_read hj, em₃, hm₂, ArrayCopy.copyPrefix_outside (by omega),
      em₁, Function.update_of_ne (by omega)]
  refine ⟨by unfold time; omega, by wram_simp [hreg₄ res, k₃res], ⟨by simp; omega, ?_, ?_⟩,
    by wram_simp; omega, fun q hq => by wram_simp; exact hmem q hq,
    by wram_simp [hreg₄ pa, k₃pa], by wram_simp [hreg₄ pb, k₃pb]⟩
  · wram_simp
    rw [hc₀, List.length_append, hNA, hNB]
  · intro i hi
    wram_simp
    rw [List.length_append, hNA, hNB] at hi
    rcases lt_or_ge i NA with h | h
    · rw [hcA i h, List.getElem_append_left (by omega)]
      exact ((hA.2.2 i (by omega)).mono_mem hmem).mono (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = NA + j := ⟨i - NA, by omega⟩
      rw [show f + 1 + (NA + j) = f + 1 + NA + j by omega, hcB j (by omega),
        List.getElem_append_right (by omega)]
      have hj : NA + j - A.length = j := by omega
      simp only [hj]
      exact ((hB.2.2 j (by omega)).mono_mem hmem).mono (by omega)

/-- `AppendW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 15 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A B : List (List ℤ)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hA : IntListListAt w x.mem (x.regs (g pa)) A f)
    (hB : IntListListAt w x.mem (x.regs (g pb)) B f)
    (hfit : Fits w (f + alloc (A.length + B.length))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (A.length + B.length)) ∧ y.regs (g res) = f ∧
      IntListListAt w y.mem f (A ++ B) (f + alloc (A.length + B.length)) ∧
      y.regs (g frontier) = f + alloc (A.length + B.length) ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `AppendW.program` in the bank `0, …, 14` of a file of `n ≥ 15` registers: copy the
arguments from `rpa`, `rpb`, `rfr`, run, copy the address of `A ++ B` to `rres` and the new frontier
to `rfr`. -/
def call {n : ℕ} (h : 15 ≤ n) (rpa rpb rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bpb := g pb; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bpb ← rpb; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the concatenation.** `AppendW.exec` through `call`, for caller registers outside the
bank: `A ++ B` at the frontier `f`, its address in `rres`, the frontier `f + |A| + |B| + 1` in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 15 ≤ n) {rpa rpb rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {A B : List (List ℤ)} {f : ℕ} (hf : x.regs rfr = f)
    (hA : IntListListAt w x.mem (x.regs rpa) A f) (hB : IntListListAt w x.mem (x.regs rpb) B f)
    (hfit : Fits w (f + alloc (A.length + B.length))) :
    ∃ y, ExecWithin w (call h rpa rpb rfr rres) x y (time (A.length + B.length) + 5) ∧
      y.regs rres = f ∧ IntListListAt w y.mem f (A ++ B) (f + alloc (A.length + B.length)) ∧
      y.regs rfr = f + alloc (A.length + B.length) ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (AppendW.exec hw (x₁.comap (natBank h)) (A := A) (B := B) (f := f) e₁
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pa)) A f; rw [em₁, e₂]; exact hA)
    (by show IntListListAt w x₁.mem (x₁.regs (natBank h pb)) B f; rw [em₁, e₃]; exact hB)
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -⟩, hout⟩
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, hlist, by wram_simp, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `AppendW.call_exec` for lists over `ZMod p`: `A ++ B` in the layout `ZModListListAt`. -/
theorem call_exec_zmod {n w p : ℕ} (h : 15 ≤ n) {rpa rpb rfr rres : Fin n}
    (hrpb : ∀ i, natBank h i ≠ rpb) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {A B : List (List (ZMod p))} {f : ℕ} (hf : x.regs rfr = f)
    (hA : ZModListListAt w x.mem (x.regs rpa) A f) (hB : ZModListListAt w x.mem (x.regs rpb) B f)
    (hfit : Fits w (f + alloc (A.length + B.length))) :
    ∃ y, ExecWithin w (call h rpa rpb rfr rres) x y (time (A.length + B.length) + 5) ∧
      y.regs rres = f ∧ ZModListListAt w y.mem f (A ++ B) (f + alloc (A.length + B.length)) ∧
      y.regs rfr = f + alloc (A.length + B.length) ∧ (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  have h := call_exec h hrpb hrfr hrres hrf hw x (A := A.map ofZMod) (B := B.map ofZMod) hf hA hB
    (by rw [List.length_map, List.length_map]; exact hfit)
  rw [List.length_map, List.length_map, ← List.map_append] at h
  exact h

/-- `AppendW.time` is monotone. -/
theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time
  omega

/-- `AppendW.alloc` is monotone. -/
theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

/-- **The instruction bound is linear**: `time N ≤ 31 (P + 1)` for `N ≤ P`. -/
theorem time_le_poly {N P : ℕ} (hN : N ≤ P) : time N ≤ 31 * (P + 1) := by
  unfold time
  omega

/-- **The memory bound is linear**: `alloc N ≤ P + 1` for `N ≤ P`. -/
theorem alloc_le_poly {N P : ℕ} (hN : N ≤ P) : alloc N ≤ P + 1 := by
  unfold alloc
  omega

end AppendW

end ShortestVectorLIP.WordRAM
