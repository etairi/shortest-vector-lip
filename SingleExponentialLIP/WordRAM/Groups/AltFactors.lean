import SingleExponentialLIP.WordRAM.Groups.Order

/-!
# Alternating factors and the factor permutation on the word RAM (Lemma 10, second paragraph)

The proof of Lemma 10, after computing the simple factors `S̃ᵢ/R` of the socle, identifies the
alternating factors `I_A = {i : S̃ᵢ/R ≅ Alt(tᵢ), tᵢ ≥ 7}` by the test `tᵢ ≥ 7 ∧ |S̃ᵢ/R| = tᵢ!/2`
(degree `tᵢ` from [LST26, Thm. 2.11]), and lets `h ∈ G` act on the factor indices by conjugation,
`h S̃ᵢ h⁻¹ = S̃_{hi}`. The Level-F functions are in `Algorithm/AltFactors.lean`: `isAltTest`,
`altDeg`, `factorIndex`, `factorPermF` (conjugation permutes the factors, decided by constructive
membership), `betaSearch`/`betaF` and `altActionF`. This file is the word-RAM (Level W)
counterpart of the first part: programs that compute exactly (same values, same oracle
arguments) the list `I_A` with the degrees `altDeg` and the block offsets of `Ω_A`, the factor
indices `factorIndex M Ts gR h i` and the permutation `factorPermF M Ts gR h`. It proves no new
mathematics; correctness of the outputs is `isAltTest_factor_iff`, `factorPermF_spec` (Level F).
The β-search (`betaSearch`, `betaF`) and the combined action `altActionF` are not yet refined at
Level W; the Level-F glue they need is proved here (`altF_altFun_val`, `altF_finSigma_val`,
`altF_betaTest_iff`, `altF_intertw_iff`, `altF_find?_finRange`).

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first. Each
program has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.
The hazard of `docs/BIGNUM_BRIEF.md` (cited outputs may share cells below the call's frontier)
does not arise: of the membership calls only the flag is used, the output of [LST26] is used only
through its degree cell, read right after the call, and every routine without a fixed result
location (`PermMul`, `ConjListW`, `PermListAppendW`, `PermInv`, `PermOfFunW`) writes a fresh block at
a known address. No reserved cell is written while a cited output is still in use.

## Level F (glue)

* `altF_permOfFun_apply`: `permOfFun F x = if Injective F then F x else x`, injectivity decided
  on values (`altF_injective_iff`).
* `altF_factorIndex_val`: `factorIndex` as a `List.find?` over `List.range` of the test
  `altF_fiTest` (`subgroupEqTest M (conjList h S̃ᵢ) (Tsⱼ ++ gR)`).
* `altIdxF M O Ts gR`: the list `I_A` (the indices passing `isAltTest`, increasing);
  `altIdxF_eq` (a filter of `List.range`), `altF_altDeg_eq`, `altF_altTotal_eq` (the total is the
  last offset), `altF_sum_take_succ`.
* For the remaining steps: `altF_finSigma_val` (`finSigmaFinEquiv ⟨i, ω⟩ = Σ_{j<i} dⱼ + ω`),
  `altF_altFun_val` (the values of `altFun` by offsets), `altF_betaTest_iff`, `altF_intertw_iff`
  (`Intertw` on indices `r < min |a| |b|`), `altF_find?_finRange`.

## Programs

* `PermOfFunW` (13 registers `pa 0, nn 1, frontier 2, res 3, …`): from a function table
  `F 0, …, F (n-1)`, the permutation `permOfFun F` at `f` (injectivity by a seen array above the
  result); `time n = 25 n + 20`, `alloc n = 2 n + 1`, frontier `f + 1 + n`.
* `ConjListW` (24 registers `ph 0, phi 1, px 2, frontier 3, res 4, …`, `PermMul` at `12–23`): from
  `h`, `h⁻¹` and a list `X`, the list `conjList h X` (each `h * x * h⁻¹` a fresh block);
  `time N n = n (18 N + 40) + 12`, `alloc N n = 1 + n + 2 n (N + 1)`.
* The shared register file `Fin (96 + bk CM CQ)` of the oracle-calling routines
  (`AltFactorsW`): own registers `0–47` (inputs `pT 0` (the factor generators `Ts`,
  `PermListListAt`), `pR 1` (`gR`), `ph 2` (`h`), `nn 3` (`N`), `beta 4`, `half 5`), the fixed bank
  `48–95` for the oracle-free routines, and the shared bank `96, …` for the membership code `CM`,
  the [LST26] code `CQ` and `IsAltTestW` (`bk CM CQ = 48 + IsAltTestW.bkA CM CQ` holds them all).
  - `memAll`: `A.all (memTest M B)` by one membership call per entry
    (`memAllTime CM N a b = a ((CM.c (N + b + 1))^CM.c + 16) + 5`).
  - `factorPerm` (refines `factorPermF` and `factorIndex`): the table of `factorIndex M Ts gR h i`
    at `f` and `factorPermF M Ts gR h` (`PermAt`) at `res`; per factor `i`: `Tsᵢ ++ gR`
    (`PermListAppendW`), its conjugate by `h` (`ConjListW`), and the search over `j` with
    `subgroupEqTest` (two `memAll`, on fresh `Tsⱼ ++ gR`); the oracle scratch is reused.
    `factorPermTime CM N k L = k (outerTime CM N k L + 2) + 7 N + 25 k + 60` with
    `outerTime = 7 L + ConjListW.time N L + k (testTime CM N L + 6) + 42` and
    `testTime CM N L = 2 memAllTime CM N L L + 7 L + 40`; `factorPermAlloc CM N k L =
    3 k + N + 2 + 2 (1 + L) + ConjListW.alloc N L + (CM.c (N + L + 1))^CM.c`, for `k = |Ts|`
    factors whose lists `Tsᵢ ++ gR` have at most `L` entries.
  - `altIdx` (refines `altIdxF`, `altDeg` and the offsets `Σ_{j<i} altDeg j`): per factor
    `IsAltTestW` on `(Tsᵢ ++ gR, gR)` and, if it holds, the degree from [LST26]; tables at `f`
    (degrees), `f + k` (offsets, `k + 1` cells) and `f + 2 k + 1` (`I_A`: length, indices).
    `altIdxTime CM CQ N k L = k (altIterTime CM CQ N L + 2) + 25` with
    `altIterTime = 7 L + altTestBound CM CQ N (2 L) + (CQ.c (N + 2 L + 1))^CQ.c + 60`, where
    `altTestBound CM CQ N s = 2 (s + N⁴ + 1) ((CM.c (N + s + N³ + 1))^CM.c + 1000 (N+1)⁵) +
    400 (N+1)⁴ + 300 ((CQ.c (N + s + 1))^CQ.c + 1)³` (from `IsAltTestW.time_le`);
    `altIdxAlloc CM CQ N k L = 3 k + 3 + L + altAllocBound CM CQ N (2 L) + (k + 1) (CQ.c (N + 2 L + 1))^CQ.c`.

## Main results

* `PermOfFunW.exec`, `ConjListW.exec` (and `exec_rename`).
* `AltFactorsW.factorPerm_exec`: the program writes `factorIndex M Ts gR h i` (`i < |Ts|`) and
  `factorPermF M Ts gR h`; `factorPerm_exec_rename`.
* `AltFactorsW.altIdx_exec`: the program writes `altDeg M O Ts gR i`, the offsets and
  `altIdxF M O Ts gR`; `altIdx_exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level F: `permOfFun` -/

section PermOfFunF

open Algorithm Algorithm.AltFactors

/-- `invBySearch` inverts the values of `F` exactly when `F` is injective. -/
theorem altF_forall_invBySearch_iff {n : ℕ} (F : Fin n → Fin n) :
    (∀ x, invBySearch F (F x) = x) ↔ Function.Injective F := by
  constructor
  · intro h a b hab
    rw [← h a, ← h b, hab]
  · intro hf x
    exact invBySearch_apply hf x

/-- **`permOfFun` pointwise**: the value `F x` if `F` is injective, and `x` otherwise. -/
theorem altF_permOfFun_apply {n : ℕ} (F : Fin n → Fin n) (x : Fin n) :
    (permOfFun F x : ℕ) = if Function.Injective F then (F x : ℕ) else (x : ℕ) := by
  by_cases hf : Function.Injective F
  · rw [ite_eq_left hf, coe_permOfFun hf]
  · rw [ite_eq_right hf]
    have h : ¬ ∀ x, invBySearch F (F x) = x := fun h => hf ((altF_forall_invBySearch_iff F).1 h)
    unfold permOfFun
    rw [dite_eq_right h]
    rfl

/-- Injectivity of a function on `Fin n` given by its values on `ℕ`. -/
theorem altF_injective_iff {n : ℕ} (F : Fin n → Fin n) (G : ℕ → ℕ)
    (hG : ∀ x : Fin n, G x = F x) :
    Function.Injective F ↔ ∀ a < n, ∀ b < n, G a = G b → a = b := by
  constructor
  · intro hf a ha b hb hab
    have := hf (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Fin.ext (by
      rw [← hG ⟨a, ha⟩, ← hG ⟨b, hb⟩]; exact hab))
    exact congrArg Fin.val this
  · intro h a b hab
    exact Fin.ext (h a a.2 b b.2 (by rw [hG a, hG b, hab]))

end PermOfFunF

/-! ### The permutation of a function table -/

namespace PermOfFunW

/-- Input: the address of the table of `F` (preserved). -/
abbrev pa : Fin 13 := 0
/-- Input: the size `n` (preserved). -/
abbrev nn : Fin 13 := 1
/-- The frontier. -/
abbrev frontier : Fin 13 := 2
/-- Output: the address of the permutation, the initial frontier. -/
abbrev res : Fin 13 := 3
/-- Loop index. -/
abbrev i : Fin 13 := 4
/-- `1` while the values seen so far are distinct. -/
abbrev inj : Fin 13 := 5
/-- The address of the seen array. -/
abbrev seen : Fin 13 := 6
/-- The address of the first entry of the result. -/
abbrev dst : Fin 13 := 7
/-- Address scratch. -/
abbrev addr : Fin 13 := 8
/-- Value scratch. -/
abbrev t : Fin 13 := 9
/-- Value scratch. -/
abbrev u : Fin 13 := 10
/-- Constant one. -/
abbrev one : Fin 13 := 11
/-- Constant zero. -/
abbrev zero : Fin 13 := 12

/-- Clear the seen cell `i`. -/
def zeroBody : Code .standard 13 := ram[ addr ← seen + i; *addr ← zero; i ← i + one ]

/-- Clear the seen array. -/
def zeroLoop : Code .standard 13 := .loop (.lt i nn) zeroBody

/-- Mark the value `F i` as seen, clearing `inj` if it was seen before. -/
def checkBody : Code .standard 13 := ram[
  addr ← pa + i; t ← *addr; addr ← seen + t; u ← *addr;
  if u = zero then [ *addr ← one ] else [ inj ← zero ]; i ← i + one ]

/-- Test all values. -/
def checkLoop : Code .standard 13 := .loop (.lt i nn) checkBody

/-- Write entry `i` of the result: `F i` if `F` is injective, and `i` otherwise. -/
def writeBody : Code .standard 13 := ram[
  addr ← pa + i; t ← *addr; if inj = one then [ t ← t ] else [ t ← i ];
  addr ← dst + i; *addr ← t; i ← i + one ]

/-- Write all entries. -/
def writeLoop : Code .standard 13 := .loop (.lt i nn) writeBody

/-- Write `n` at the frontier, test injectivity with a seen array above the result, write the
entries and advance the frontier past the result. -/
def program : Code .standard 13 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← nn; dst ← res + one; seen ← dst + nn;
  i ← #0; ⟪zeroLoop⟫; inj ← #1; i ← #0; ⟪checkLoop⟫; i ← #0; ⟪writeLoop⟫; frontier ← seen ]

/-- The instruction bound for size `n`. -/
def time (n : ℕ) : ℕ := 25 * n + 20

/-- The cells used at the frontier for size `n`: the result and the seen array. -/
def alloc (n : ℕ) : ℕ := 2 * n + 1

private def ZInv (S N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 13) : Prop :=
  y.regs seen = S ∧ y.regs nn = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ k < j, y.mem (S + k) = 0) ∧ ∀ a, ¬(S ≤ a ∧ a < S + j) → y.mem a = m a

private theorem zero_step {w S N : ℕ} {m : ℕ → ℕ} (hfit : Fits w (S + N)) (y : Data 13)
    (hy : ZInv S N m (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w zeroBody y z 3 ∧ ZInv S N m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyn, hyo, hyz, hdone, hrest⟩ := hy
  have h3 : Fits w (S + y.regs i) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 0) hdone hrest rfl
  unfold zeroBody
  wram_exec [hys, hyo, hyz]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hys], by wram_simp [hyn], by wram_simp [hyo], by wram_simp [hyz],
    hc', hr'⟩

private def CInv (P S N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 13) : Prop :=
  y.regs pa = P ∧ y.regs seen = S ∧ y.regs nn = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    ((∀ a < j, ∀ b < j, m (P + a) = m (P + b) → a = b) → y.regs inj = 1) ∧
    (¬(∀ a < j, ∀ b < j, m (P + a) = m (P + b) → a = b) → y.regs inj = 0) ∧
    (∀ v < N, (y.mem (S + v) = 0 ↔ ∀ a < j, m (P + a) ≠ v)) ∧
    ∀ a, (a < S ∨ S + N ≤ a) → y.mem a = m a

private theorem check_step {w P S N : ℕ} {m : ℕ → ℕ} (hPS : P + N ≤ S)
    (hval : ∀ k < N, m (P + k) < N) (hfit : Fits w (S + N)) (y : Data 13)
    (hy : CInv P S N m (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w checkBody y z 8 ∧ CInv P S N m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hyp, hys, hyn, hyo, hyz, hinj1, hinj0, hseen, hout⟩ := hy
  have hv := hval j hlt
  have hread : y.mem (P + j) = m (P + j) := hout _ (Or.inl (by omega))
  have h1 : Fits w (P + j) := hfit.of_le (by omega)
  have h2 : Fits w (S + m (P + j)) := hfit.of_le (by omega)
  have h4 : Fits w (j + 1) := hfit.of_le (by omega)
  have hsucc : ∀ (Q : ℕ → Prop), (∀ a < j + 1, Q a) ↔ (∀ a < j, Q a) ∧ Q j :=
    fun Q => Nat.forall_lt_succ_right
  unfold checkBody
  wram_exec [hyp, hj, hread, hys, hyz, hyo]
  · -- the value is new
    have hnew : ∀ a < j, m (P + a) ≠ m (P + j) := (hseen _ hv).1 hc
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hyp], by wram_simp [hys], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hyz], fun hI => ?_, fun hI => ?_, fun v hvN => ?_, fun a ha => ?_⟩
    · wram_simp
      exact hinj1 fun a ha b hb e => hI a (by omega) b (by omega) e
    · wram_simp
      refine hinj0 fun hI' => hI fun a ha b hb e => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact hI' a ha b hb e
        · exact absurd e (hnew a ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact absurd e.symm (hnew b hb)
        · rfl
    · by_cases hvv : v = m (P + j)
      · subst hvv
        wram_simp
        exact ⟨False.elim, fun h => h j (by omega) rfl⟩
      · have hne : S + v ≠ S + m (P + j) := by omega
        wram_simp
        rw [hseen v hvN, hsucc]
        exact ⟨fun h => ⟨h, fun e => hvv e.symm⟩, fun h => h.1⟩
    · have hne : a ≠ S + m (P + j) := by omega
      wram_simp
      exact hout a ha
  · -- the value was seen before
    have hold : ¬∀ a < j, m (P + a) ≠ m (P + j) := fun h => hc ((hseen _ hv).2 h)
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hyp], by wram_simp [hys], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hyz], fun hI => ?_, fun _ => by wram_simp [hyz], fun v hvN => ?_,
      fun a ha => by wram_simp; exact hout a ha⟩
    · exfalso
      apply hold
      intro a ha e
      have := hI a (by omega) j (by omega) e
      omega
    · wram_simp
      rw [hseen v hvN, hsucc]
      by_cases hvv : v = m (P + j)
      · subst hvv
        exact ⟨fun h => absurd h hold, fun h => absurd rfl (h.2)⟩
      · exact ⟨fun h => ⟨h, fun e => hvv e.symm⟩, fun h => h.1⟩

private def WInv (P D N I : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 13) : Prop :=
  y.regs pa = P ∧ y.regs dst = D ∧ y.regs nn = N ∧ y.regs one = 1 ∧ y.regs inj = I ∧
    (∀ k < j, y.mem (D + k) = if I = 1 then m (P + k) else k) ∧
    ∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = m a

private theorem write_step {w P D N I : ℕ} {m : ℕ → ℕ} (hPD : P + N ≤ D)
    (hfit : Fits w (D + N)) (y : Data 13) (hy : WInv P D N I m (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w writeBody y z 8 ∧ WInv P D N I m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hyp, hyd, hyn, hyo, hyi, hdone, hrest⟩ := hy
  have hread : y.mem (P + j) = m (P + j) := hrest _ (by omega)
  have h1 : Fits w (P + j) := hfit.of_le (by omega)
  have h3 : Fits w (D + j) := hfit.of_le (by omega)
  have h4 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => if I = 1 then m (P + k) else k)
    hdone hrest rfl
  unfold writeBody
  wram_exec [hyp, hj, hread, hyi, hyo, hyd]
  · refine ⟨?_, by wram_simp⟩
    simp only [ite_eq_left hc] at hc' hr'
    exact ⟨by wram_simp [hyp], by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hyi], fun k hk => by rw [ite_eq_left hc]; exact hc' k hk, fun a ha => hr' a ha⟩
  · refine ⟨?_, by wram_simp⟩
    simp only [ite_eq_right hc] at hc' hr'
    exact ⟨by wram_simp [hyp], by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hyi], fun k hk => by rw [ite_eq_right hc]; exact hc' k hk, fun a ha => hr' a ha⟩

/-- **The permutation of a function table** (refines `permOfFun`). With the values `F 0, …,
F (n - 1)` at `pa, …, pa + n - 1` below the frontier `f`, `n` in `nn`, and `f + 2 n + 1` fitting a
word, the program writes `permOfFun F` (`F` itself if it is injective, the identity otherwise) at
`f` (`PermAt`), leaves `f` in `res` and advances the frontier to `f + 1 + n`, within `25 n + 20`
instructions; injectivity is tested with a seen array in `[f + 1 + n, f + 1 + 2 n)`. Memory below
`f` and the registers `pa`, `nn` are unchanged. -/
theorem exec {w : ℕ} (x : Data 13) {n f : ℕ} (F : Fin n → Fin n) (hf : x.regs frontier = f)
    (hn : x.regs nn = n) (hpa : x.regs pa + n ≤ f)
    (hF : ∀ k : Fin n, x.mem (x.regs pa + k) = F k) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      PermAt w y.mem f (Algorithm.AltFactors.permOfFun F) (y.regs frontier) ∧
      y.regs frontier = f + 1 + n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs nn = n := by
  unfold alloc at hfit
  obtain ⟨P, hP⟩ : ∃ P, x.regs pa = P := ⟨_, rfl⟩
  rw [hP] at hpa hF
  have hval : ∀ k < n, x.mem (P + k) < n := fun k hk => by
    rw [hF ⟨k, hk⟩]; exact (F _).2
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hffn : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have hS : Fits w (f + 1 + n + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hZ₀ : ZInv (f + 1 + n) n y₁.mem (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp, by wram_simp [hn], by wram_simp, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z₁, hz₁, ⟨-, -, -, -, hzero, hzrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nn) (body := zeroBody)
      (ZInv (f + 1 + n) n y₁.mem) (fun y hy => hy.2.1) (zero_step hS) (by omega) hZ₀
  have z₁pa : z₁.regs pa = P := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp [hP]
  have z₁seen : z₁.regs seen = f + 1 + n := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have z₁dst : z₁.regs dst = f + 1 := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  have z₁nn : z₁.regs nn = n := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp [hn]
  have z₁one : z₁.regs one = 1 := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp
  have z₁zero : z₁.regs zero = 0 := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp
  have z₁res : z₁.regs res = f := by
    rw [hz₁.regs_eq (by decide)]; subst hy₁; wram_simp [hf]
  -- memory after the zero loop
  have hm₁ : ∀ a, (a < f + 1 + n ∨ f + 1 + n + n ≤ a) → z₁.mem a = Function.update x.mem f n a := by
    intro a ha
    rw [hzrest a (by omega)]
    subst hy₁
    rfl
  have hm₁P : ∀ k < n, z₁.mem (P + k) = x.mem (P + k) := fun k hk => by
    rw [hm₁ _ (by omega), Function.update_of_ne (by omega)]
  rw [hy₁i, Nat.sub_zero] at hz₁
  subst hy₁
  refine WP.of_execWithin hz₁ ?_
  wram_exec [z₁one, z₁zero]
  refine WP.name fun y₂ hy₂ => ?_
  have hy₂i : y₂.regs i = 0 := by subst hy₂; wram_simp
  have hC₀ : CInv P (f + 1 + n) n z₁.mem (y₂.regs i) y₂ := by
    rw [hy₂i]
    subst hy₂
    refine ⟨by wram_simp [z₁pa], by wram_simp [z₁seen], by wram_simp [z₁nn], by wram_simp [z₁one],
      by wram_simp [z₁zero], fun _ => by wram_simp,
      fun h => (h fun a ha b _ _ => absurd ha (by simp)).elim, fun v hv => ?_, fun a _ => rfl⟩
    wram_simp
    exact ⟨fun _ a ha => absurd ha (by simp), fun _ => hzero v hv⟩
  obtain ⟨z₂, hz₂, ⟨-, -, -, -, -, hinj1, hinj0, -, hcrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nn) (body := checkBody)
      (CInv P (f + 1 + n) n z₁.mem) (fun y hy => hy.2.2.1)
      (check_step (by omega) (fun k hk => by rw [hm₁P k hk]; exact hval k hk) hS)
      (by omega) hC₀
  obtain ⟨I, hI⟩ : ∃ I, z₂.regs inj = I := ⟨_, rfl⟩
  have hinjF : (∀ a < n, ∀ b < n, z₁.mem (P + a) = z₁.mem (P + b) → a = b) ↔
      Function.Injective F := by
    rw [altF_injective_iff F (fun a => z₁.mem (P + a)) fun k => by rw [hm₁P k k.2, hF k]]
  have hIeq : (I = 1) ↔ Function.Injective F := by
    rw [← hinjF]
    constructor
    · intro h1'
      by_contra hn'
      have := hinj0 hn'
      omega
    · intro h
      rw [← hI]
      exact hinj1 h
  have z₂pa : z₂.regs pa = P := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁pa]
  have z₂dst : z₂.regs dst = f + 1 := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁dst]
  have z₂nn : z₂.regs nn = n := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁nn]
  have z₂one : z₂.regs one = 1 := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁one]
  have z₂seen : z₂.regs seen = f + 1 + n := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁seen]
  have z₂res : z₂.regs res = f := by
    rw [hz₂.regs_eq (by decide)]; subst hy₂; wram_simp [z₁res]
  have hm₂ : ∀ a, a < f + 1 + n → z₂.mem a = Function.update x.mem f n a := by
    intro a ha
    rw [hcrest a (Or.inl ha)]
    subst hy₂
    exact hm₁ a (Or.inl ha)
  rw [hy₂i, Nat.sub_zero] at hz₂
  subst hy₂
  refine WP.of_execWithin hz₂ ?_
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃i : y₃.regs i = 0 := by subst hy₃; wram_simp
  have hW₀ : WInv P (f + 1) n I z₂.mem (y₃.regs i) y₃ := by
    rw [hy₃i]
    subst hy₃
    exact ⟨by wram_simp [z₂pa], by wram_simp [z₂dst], by wram_simp [z₂nn], by wram_simp [z₂one],
      by wram_simp [hI], fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z₃, hz₃, ⟨-, -, -, -, -, hwdone, hwrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nn) (body := writeBody)
      (WInv P (f + 1) n I z₂.mem) (fun y hy => hy.2.2.1) (write_step (by omega) hffn)
      (by omega) hW₀
  have z₃seen : z₃.regs seen = f + 1 + n := by
    rw [hz₃.regs_eq (by decide)]; subst hy₃; wram_simp [z₂seen]
  have z₃res : z₃.regs res = f := by
    rw [hz₃.regs_eq (by decide)]; subst hy₃; wram_simp [z₂res]
  have z₃pa : z₃.regs pa = P := by
    rw [hz₃.regs_eq (by decide)]; subst hy₃; wram_simp [z₂pa]
  have z₃nn : z₃.regs nn = n := by
    rw [hz₃.regs_eq (by decide)]; subst hy₃; wram_simp [z₂nn]
  rw [hy₃i, Nat.sub_zero] at hz₃
  subst hy₃
  refine WP.of_execWithin hz₃ ?_
  wram_exec [z₃seen]
  refine ⟨by unfold time; omega, by wram_simp [z₃res], ⟨by wram_simp; omega, ?_, fun k => ?_⟩,
    by wram_simp, fun a ha => ?_, by wram_simp [z₃pa, hP], by wram_simp [z₃nn]⟩
  · wram_simp
    rw [hwrest f (by omega), hm₂ f (by omega), Function.update_self]
  · wram_simp
    rw [hwdone k k.2, altF_permOfFun_apply]
    by_cases hinjF' : Function.Injective F
    · rw [ite_eq_left (hIeq.2 hinjF'), ite_eq_left hinjF', hm₂ _ (by omega),
        Function.update_of_ne (by omega), hF k]
    · rw [ite_eq_right (fun h => hinjF' (hIeq.1 h)), ite_eq_right hinjF']
  · wram_simp
    rw [hwrest a (by omega), hm₂ a (by omega), Function.update_of_ne (by omega)]

/-- **The permutation of a function table on renamed registers.** `PermOfFunW.exec` for the
program run on the registers chosen by an injective `g`; the registers outside the image of `g`
keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (x : Data r) {n f : ℕ}
    (F : Fin n → Fin n) (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = n)
    (hpa : x.regs (g pa) + n ≤ f) (hF : ∀ k : Fin n, x.mem (x.regs (g pa) + k) = F k)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      PermAt w y.mem f (Algorithm.AltFactors.permOfFun F) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) F hf hn hpa hF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PermOfFunW


/-! ### Level F: the factor index by a search over `ℕ` -/

section FactorIndexF

open Algorithm Algorithm.AltFactors

/-- One more index in a search over `List.range`. -/
theorem altF_find?_range_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).find? p =
      ((List.range j).find? p).or (if p j = true then some j else none) := by
  rw [List.range_succ, List.find?_append]
  by_cases h : p j = true
  · rw [ite_eq_left h]; simp [List.find?, h]
  · rw [ite_eq_right h]; simp [List.find?, h]

/-- The test of `factorIndex` on natural indices: `subgroupEqTest M A (Ts[j] ++ gR)` for
`j < |Ts|`. -/
def altF_fiTest (M : MembershipOracle) {N : ℕ} (Ts : List (List (Equiv.Perm (Fin N))))
    (gR A : List (Equiv.Perm (Fin N))) (j : ℕ) : Bool :=
  if hj : j < Ts.length then subgroupEqTest M A (Ts[j] ++ gR) else false

/-- **`factorIndex` by a search over `List.range`.** -/
theorem altF_factorIndex_val (M : MembershipOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (h : Equiv.Perm (Fin N)) (i : Fin Ts.length) :
    (factorIndex M Ts gR h i : ℕ) =
      ((List.range Ts.length).find?
        (altF_fiTest M Ts gR (conjList h (factorGens Ts gR i)))).getD i := by
  unfold factorIndex
  rw [← List.map_coe_finRange_eq_range, List.find?_map, Option.getD_map]
  have e : (altF_fiTest M Ts gR (conjList h (factorGens Ts gR i)) ∘
      fun x : Fin Ts.length => (x : ℕ)) =
      fun j => subgroupEqTest M (conjList h (factorGens Ts gR i)) (factorGens Ts gR j) := by
    funext j
    simp only [Function.comp_apply, altF_fiTest, dite_eq_left j.2]
    rfl
  rw [e]

/-- `List.all` on a prefix, one more entry. -/
theorem altF_all_take_succ {α : Type*} (q : α → Bool) (l : List α) {r : ℕ} (hr : r < l.length) :
    (l.take (r + 1)).all q = ((l.take r).all q && q l[r]) := by
  rw [List.take_succ_eq_append_getElem hr, List.all_append]
  simp

end FactorIndexF

/-! ### Conjugating a list of permutations -/

namespace ConjListW

/-- Input: the address of `h` (preserved). -/
abbrev ph : Fin 24 := 0
/-- Input: the address of `h⁻¹` (preserved). -/
abbrev phi : Fin 24 := 1
/-- Input: the address of the list `X` (preserved). -/
abbrev px : Fin 24 := 2
/-- The frontier. -/
abbrev frontier : Fin 24 := 3
/-- Output: the address of the list of conjugates, the initial frontier. -/
abbrev res : Fin 24 := 4
/-- Loop index. -/
abbrev r : Fin 24 := 5
/-- The length of `X`. -/
abbrev len : Fin 24 := 6
/-- Scratch. -/
abbrev t : Fin 24 := 7
/-- Scratch. -/
abbrev u : Fin 24 := 8
/-- Constant one. -/
abbrev one : Fin 24 := 9
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 24 := 10

/-- The bank of `PermMul`: register `j` is register `12 + j`. -/
def mbank (j : Fin 12) : Fin 24 := ⟨12 + j.val, by have := j.2; omega⟩

/-- `PermMul`'s first operand. -/
abbrev mPa : Fin 24 := mbank PermMul.pa
/-- `PermMul`'s second operand. -/
abbrev mPb : Fin 24 := mbank PermMul.pb
/-- `PermMul`'s frontier. -/
abbrev mFr : Fin 24 := mbank PermMul.frontier
/-- `PermMul`'s result. -/
abbrev mRes : Fin 24 := mbank PermMul.res

/-- `PermMul` in its bank. -/
def mulCode : Code .standard 24 := PermMul.program.rename mbank

theorem mbank_injective : mbank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [mbank] at this
  exact Fin.ext (by omega)

theorem mbank_ne (j : Fin 12) (i : Fin 24) (hi : i.val < 12) : mbank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [mbank] at this
  omega

/-- One element: `h * X[r]` and then `(h * X[r]) * h⁻¹` (`PermMul` twice), and the pointer to the
result. -/
def body : Code .standard 24 := ram[
  t ← px + one; t ← t + r; t ← *t;
  mPa ← ph; mPb ← t; mFr ← frontier; ⟪mulCode⟫; u ← mRes; frontier ← mFr;
  mPa ← u; mPb ← phi; mFr ← frontier; ⟪mulCode⟫; u ← mRes; frontier ← mFr;
  t ← dst + r; *t ← u; r ← r + one ]

/-- All elements. -/
def loop : Code .standard 24 := .loop (.lt r len) body

/-- Reserve the length and the pointers at the frontier, then conjugate every element. -/
def program : Code .standard 24 := ram[
  one ← #1; res ← frontier; len ← *px; *res ← len; dst ← res + one; t ← dst + len;
  frontier ← t; r ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` elements of degree `N`. -/
def time (N n : ℕ) : ℕ := n * (18 * N + 40) + 12

/-- The cells allocated for `n` elements of degree `N`. -/
def alloc (N n : ℕ) : ℕ := 1 + n + n * (2 * (N + 1))

/-- The loop invariant after `k` elements. -/
def Inv (w : ℕ) (x : Data 24) {N : ℕ} (X : List (Equiv.Perm (Fin N))) (h : Equiv.Perm (Fin N))
    (f : ℕ) (k : ℕ) (y : Data 24) : Prop :=
  y.regs ph = x.regs ph ∧ y.regs phi = x.regs phi ∧ y.regs px = x.regs px ∧ y.regs one = 1 ∧
    y.regs dst = f + 1 ∧ y.regs len = X.length ∧ y.regs res = f ∧
    y.regs frontier = f + 1 + X.length + k * (2 * (N + 1)) ∧ y.mem f = X.length ∧
    (∀ a < f, y.mem a = x.mem a) ∧
    ∀ k' (hk : k' < k) (hk' : k' < X.length),
      y.mem (f + 1 + k') = f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1) ∧
      PermAt w y.mem (f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1)) (h * X[k'] * h⁻¹)
        (y.regs frontier)

theorem body_step {w : ℕ} {x : Data 24} {N : ℕ} {X : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} {f : ℕ} (hh : PermAt w x.mem (x.regs ph) h f)
    (hhi : PermAt w x.mem (x.regs phi) h⁻¹ f) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) (y : Data 24) (hy : Inv w x X h f (y.regs r) y)
    (hlt : y.regs r < X.length) :
    ∃ z, ExecWithin w body y z (18 * N + 38) ∧ Inv w x X h f (y.regs r + 1) z ∧
      z.regs r = y.regs r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs r = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yph, yphi, ypx, yone, ydst, ylen, yres, yfr, ymf, ymem, ycells⟩ := hy
  obtain ⟨F, hFdef⟩ : ∃ F, f + 1 + X.length + k * (2 * (N + 1)) = F := ⟨_, rfl⟩
  rw [hFdef] at yfr
  rw [yfr] at ycells
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * (N + 1)) := rfl
  have hPT : PermMul.time N = 9 * N + 11 := rfl
  have hPA : PermMul.alloc N = N + 1 := rfl
  have hkF : (k + 1) * (2 * (N + 1)) ≤ X.length * (2 * (N + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * (2 * (N + 1)) = k * (2 * (N + 1)) + 2 * (N + 1) := Nat.succ_mul _ _
  have hFe : F + (N + 1) + (N + 1) = f + 1 + X.length + (k + 1) * (2 * (N + 1)) := by
    omega
  have hXf := hX.1
  have hXlen := hX.2.1
  -- the element `X[k]`
  have hpk : y.mem (x.regs px + 1 + k) = x.mem (x.regs px + 1 + k) := ymem _ (by omega)
  have hXk : PermAt w y.mem (x.mem (x.regs px + 1 + k)) X[k] F :=
    ((hX.2.2 k hlt).mono_mem ymem).mono (by omega)
  have hhF : PermAt w y.mem (x.regs ph) h F := (hh.mono_mem ymem).mono (by omega)
  have hhiF : PermAt w y.mem (x.regs phi) h⁻¹ F := (hhi.mono_mem ymem).mono (by omega)
  have f1 : Fits w (x.regs px + 1) := hfit.of_le (by omega)
  have f2 : Fits w (x.regs px + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + PermMul.alloc N) := hfit.of_le (by omega)
  have f4 : Fits w (F + (N + 1) + PermMul.alloc N) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [ypx, yone, hk, hpk, yph, yfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermMul.exec (y₁.comap mbank) (σ := h) (τ := X[k]) (f := F)
      (by show y₁.regs mFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs mPa) h F; rw [em₁]; subst hy₁; wram_simp; exact hhF)
      (by show PermAt w y₁.mem (y₁.regs mPb) X[k] F; rw [em₁]; subst hy₁; wram_simp; exact hXk)
      f3)
    renamed mbank_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have hres₁' : z₁.regs mRes = F := hres₁
  have hP₁r : PermAt w z₁.mem F (h * X[k]) (z₁.regs mFr) := hP₁
  have hfr₁' : z₁.regs mFr ≤ F + PermMul.alloc N := hfr₁
  have hfr₁e : z₁.regs mFr = F + (N + 1) := by
    have := hP₁r.1
    omega
  have hP₁' : PermAt w z₁.mem F (h * X[k]) (F + (N + 1)) := by
    rw [← hfr₁e]; exact hP₁r
  have k₁ : ∀ i : Fin 24, i.val < 12 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => mbank_ne j i hi
  have z₁phi : z₁.regs phi = x.regs phi := by
    rw [k₁ phi (by decide)]; subst hy₁; wram_simp [yphi]
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hhiF₁ : PermAt w z₁.mem (x.regs phi) h⁻¹ (F + (N + 1)) :=
    (hhiF.mono_mem m₁).mono (by omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁
  wram_exec [hres₁', hfr₁e, z₁phi]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermMul.exec (y₂.comap mbank) (σ := h * X[k]) (τ := h⁻¹) (f := F + (N + 1))
      (by show y₂.regs mFr = F + (N + 1); subst hy₂; wram_simp)
      (by show PermAt w y₂.mem (y₂.regs mPa) (h * X[k]) (F + (N + 1)); rw [em₂]; subst hy₂;
          wram_simp; exact hP₁')
      (by show PermAt w y₂.mem (y₂.regs mPb) h⁻¹ (F + (N + 1)); rw [em₂]; subst hy₂; wram_simp;
          exact hhiF₁)
      f4)
    renamed mbank_injective with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have hres₂' : z₂.regs mRes = F + (N + 1) := hres₂
  have hP₂r : PermAt w z₂.mem (F + (N + 1)) (h * X[k] * h⁻¹) (z₂.regs mFr) := hP₂
  have hfr₂' : z₂.regs mFr ≤ F + (N + 1) + PermMul.alloc N := hfr₂
  have hfr₂e : z₂.regs mFr = F + (N + 1) + (N + 1) := by
    have := hP₂r.1
    omega
  have hP₂' : PermAt w z₂.mem (F + (N + 1)) (h * X[k] * h⁻¹) (F + (N + 1) + (N + 1)) := by
    rw [← hfr₂e]; exact hP₂r
  have k₂ : ∀ i : Fin 24, i.val < 12 → z₂.regs i = y₂.regs i :=
    fun i hi => hframe₂ i fun j => mbank_ne j i hi
  -- registers below the bank, other than the scratch, are those of `y`
  have keep : ∀ i : Fin 24, i.val < 12 → i ≠ t → i ≠ u → i ≠ frontier →
      z₂.regs i = y.regs i := by
    intro i hi h₁ h₂ h₃
    rw [k₂ i hi]; subst hy₂; wram_simp; rw [k₁ i hi]; subst hy₁; wram_simp
  have z₂dst : z₂.regs dst = f + 1 := (keep dst (by decide) (by decide) (by decide)
    (by decide)).trans ydst
  have z₂one : z₂.regs one = 1 := (keep one (by decide) (by decide) (by decide)
    (by decide)).trans yone
  have z₂r : z₂.regs r = k := (keep r (by decide) (by decide) (by decide) (by decide)).trans hk
  have z₂ph : z₂.regs ph = x.regs ph := (keep ph (by decide) (by decide) (by decide)
    (by decide)).trans yph
  have z₂phi : z₂.regs phi = x.regs phi := (keep phi (by decide) (by decide) (by decide)
    (by decide)).trans yphi
  have z₂px : z₂.regs px = x.regs px := (keep px (by decide) (by decide) (by decide)
    (by decide)).trans ypx
  have z₂len : z₂.regs len = X.length := (keep len (by decide) (by decide) (by decide)
    (by decide)).trans ylen
  have z₂res : z₂.regs res = f := (keep res (by decide) (by decide) (by decide)
    (by decide)).trans yres
  -- memory: unchanged below `F` after both calls
  have m₂ : ∀ a < F, z₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, m₁ a ha]
  clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ k₁ k₂ keep hP₂r
  wram_exec [hres₂', hfr₂e, z₂dst, z₂one, z₂r]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [z₂ph], by wram_simp [z₂phi], by wram_simp [z₂px], by wram_simp [z₂one],
    by wram_simp [z₂dst], by wram_simp [z₂len], by wram_simp [z₂res], by wram_simp; exact hFe,
    by wram_simp; rw [m₂ f (by omega)]; exact ymf,
    fun a ha => by wram_simp; rw [m₂ a (by omega)]; exact ymem a ha, fun k' hk' hk'' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
  · obtain ⟨c1, c2⟩ := ycells k' hk' hk''
    have hA : f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1) + 1 + N ≤ F := by
      have : (k' + 1) * (2 * (N + 1)) ≤ k * (2 * (N + 1)) := Nat.mul_le_mul_right _ hk'
      rw [Nat.succ_mul] at this
      omega
    refine ⟨?_, ?_⟩
    · wram_simp; rw [m₂ _ (by omega)]; exact c1
    · wram_simp
      refine (c2.frame fun a ha₁ ha₂ => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), m₂ a (by omega)]
  · refine ⟨by wram_simp; omega, ?_⟩
    wram_simp
    rw [hFdef]
    refine PermAt.mono (f := F + (N + 1) + (N + 1)) (hP₂'.frame fun a ha₁ ha₂ => ?_) ?_
    · rw [Function.update_of_ne (by omega)]
    · omega

/-- **Conjugation of a list** (refines `conjList`). With `h` at `ph`, `h⁻¹` at `phi` and a list
`X` at `px` (`PermListAt`), all of degree `N` below the frontier `f`, and `f + alloc N |X|`
fitting a word, the program writes the list `conjList h X` (entries `h * x * h⁻¹`) at `f`
(`PermListAt`; the entry `k` is a fresh block at `f + 1 + |X| + 2 k (N + 1) + N + 1`), leaves `f`
in `res`, and advances the frontier to `f + alloc N |X|`, within `time N |X|` instructions.
Memory below `f` and the registers `ph`, `phi`, `px` are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {N f : ℕ} {X : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hf : x.regs frontier = f) (hh : PermAt w x.mem (x.regs ph) h f)
    (hhi : PermAt w x.mem (x.regs phi) h⁻¹ f) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w program x y (time N X.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (Algorithm.AltFactors.conjList h X) (y.regs frontier) ∧
      y.regs frontier = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs ph = x.regs ph ∧ y.regs phi = x.regs phi ∧ y.regs px = x.regs px := by
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * (N + 1)) := rfl
  have hXf := hX.1
  have hXlen := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hffn : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hXlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁r : y₁.regs r = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x X h f (y₁.regs r) y₁ := by
    rw [hy₁r]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      by wram_simp, by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf],
      fun a ha => by wram_simp, fun k' hk' => absurd hk' (by simp)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := r) (limit := len) (body := body)
    (Inv w x X h f) (fun y hy => hy.2.2.2.2.2.1) (body_step hh hhi hX hfit) (by omega) hI₁
  rw [hy₁r, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨yph, yphi, ypx, -, -, -, yres, yfr, ymf, ymem, ycells⟩ := hI₂
  have e : X.length * (18 * N + 38 + 2) = X.length * (18 * N + 40) := by ring
  refine ⟨by unfold time; omega, yres, ⟨?_, ?_, fun k hk => ?_⟩, by rw [yfr, hal]; ring,
    ymem, yph, yphi, ypx⟩
  · rw [yfr, Algorithm.AltFactors.conjList, List.length_map]; omega
  · rw [Algorithm.AltFactors.conjList, List.length_map]; exact ymf
  · rw [Algorithm.AltFactors.conjList, List.length_map] at hk
    obtain ⟨c1, c2⟩ := ycells k hk hk
    rw [c1]
    simp only [Algorithm.AltFactors.conjList, List.getElem_map]
    exact c2

/-- **Conjugation of a list on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 24 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {X : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hh : PermAt w x.mem (x.regs (g ph)) h f) (hhi : PermAt w x.mem (x.regs (g phi)) h⁻¹ f)
    (hX : PermListAt w x.mem (x.regs (g px)) X f) (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N X.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (Algorithm.AltFactors.conjList h X) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g ph) = x.regs (g ph) ∧ y.regs (g phi) = x.regs (g phi) ∧
      y.regs (g px) = x.regs (g px) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hh hhi hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ConjListW


/-! ### Level F: the alternating factors on natural indices -/

section AltIdxF

open Algorithm Algorithm.AltFactors

/-- The test of Lemma 10 for the factor `j`, on natural indices (`false` for `j ≥ |Ts|`). -/
def altF_isAltNat (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) (j : ℕ) : Bool :=
  if hj : j < Ts.length then isAltTest M O (Ts[j] ++ gR) gR else false

/-- **The alternating factor indices** `I_A = {i : isAltTest M O S̃ᵢ gR}`, in increasing order. -/
def altIdxF (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) : List ℕ :=
  ((List.finRange Ts.length).filter fun i => isAltTest M O (factorGens Ts gR i) gR).map Fin.val

/-- `altIdxF` as a filter of `List.range`. -/
theorem altIdxF_eq (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    altIdxF M O Ts gR = (List.range Ts.length).filter (altF_isAltNat M O Ts gR) := by
  unfold altIdxF
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Function.comp_apply, altF_isAltNat, dite_eq_left i.2]
  rfl

/-- One more index in a filter of `List.range`. -/
theorem altF_filter_range_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).filter p =
      (List.range j).filter p ++ (if p j = true then [j] else []) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : p j = true
  · rw [ite_eq_left h]; simp [List.filter, h]
  · rw [ite_eq_right h]; simp [List.filter, h]

/-- One more term of a prefix sum. -/
theorem altF_sum_take_succ {k : ℕ} (d : Fin k → ℕ) {j : ℕ} (hj : j < k) :
    ((List.ofFn d).take (j + 1)).sum = ((List.ofFn d).take j).sum + d ⟨j, hj⟩ := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.sum_append, List.getElem_ofFn]
  simp

/-- `altDeg` on natural indices. -/
theorem altF_altDeg_eq (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) (i : ℕ)
    (hi : i < Ts.length) :
    altDeg M O Ts gR ⟨i, hi⟩ =
      if isAltTest M O (Ts[i] ++ gR) gR = true then (O.run (Ts[i] ++ gR) gR).1 else 0 := rfl

/-- `altTotal` is the last offset. -/
theorem altF_altTotal_eq (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N))) :
    altTotal M O Ts gR = ((List.ofFn (altDeg M O Ts gR)).take Ts.length).sum := by
  rw [List.take_of_length_le (by simp), List.sum_ofFn]

/-- The block offsets of `finSigmaFinEquiv` as prefix sums of a list. -/
theorem altF_sum_castLE_eq {k : ℕ} (d : Fin k → ℕ) : ∀ (i : ℕ) (hi : i ≤ k),
    ∑ l : Fin i, d (Fin.castLE hi l) = ((List.ofFn d).take i).sum
  | 0, _ => by simp
  | i + 1, hi => by
    rw [Fin.sum_univ_castSucc]
    have e : ∀ l : Fin i, d (Fin.castLE hi (Fin.castSucc l)) = d (Fin.castLE (by omega) l) :=
      fun l => rfl
    simp only [e]
    rw [altF_sum_castLE_eq d i (by omega), altF_sum_take_succ d (by omega)]
    rfl

/-- **`finSigmaFinEquiv` by offsets**: the point `ω` of the block `i` is `Σ_{j < i} d j + ω`. -/
theorem altF_finSigma_val {k : ℕ} (d : Fin k → ℕ) (i : Fin k) (ω : Fin (d i)) :
    (finSigmaFinEquiv (n := d) ⟨i, ω⟩ : ℕ) = ((List.ofFn d).take i).sum + ω := by
  rw [finSigmaFinEquiv_apply, altF_sum_castLE_eq d i i.2.le]

/-- **The combined action of Lemma 10 by offsets** (the values written by a word-RAM
refinement of `altActionF`, through `altF_permOfFun_apply`): the point `ω` of the block `i` goes
to the point `β_{h,i}(ω)` of the block `hi` when it lies there, and stays otherwise. -/
theorem altF_altFun_val (M : MembershipOracle) (O : SimpleQuotientRepOracle) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (h : Equiv.Perm (Fin N)) (i : Fin Ts.length) (ω : Fin (altDeg M O Ts gR i)) :
    (altFun M O Ts gR h (finSigmaFinEquiv ⟨i, ω⟩) : ℕ) =
      if betaVal M O Ts gR h i ω < altDeg M O Ts gR (factorIndex M Ts gR h i) then
        ((List.ofFn (altDeg M O Ts gR)).take (factorIndex M Ts gR h i)).sum +
          betaVal M O Ts gR h i ω
      else ((List.ofFn (altDeg M O Ts gR)).take i).sum + ω := by
  unfold altFun altSigma
  rw [Equiv.symm_apply_apply]
  split_ifs with hv
  · exact altF_finSigma_val _ _ _
  · exact altF_finSigma_val _ _ _

/-- The test of a candidate bijection in `betaSearch`, unfolded. -/
theorem altF_betaTest_iff {t t' : ℕ} (a : List (Equiv.Perm (Fin t)))
    (b : List (Equiv.Perm (Fin t'))) (f : Fin t → Fin t') :
    betaTest a b f = true ↔ t = t' ∧ Function.Injective f ∧ Intertw a b f := by
  simp only [betaTest, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `Intertw` on indices: for `r < min |a| |b|` and every point `ω`,
`f (a[r] ω) = b[r] (f ω)`. -/
theorem altF_intertw_iff {t t' : ℕ} (a : List (Equiv.Perm (Fin t)))
    (b : List (Equiv.Perm (Fin t'))) (f : Fin t → Fin t') :
    Intertw a b f ↔ ∀ r (ha : r < a.length) (hb : r < b.length) (ω : Fin t),
      f (a[r] ω) = b[r] (f ω) := by
  constructor
  · intro hI r ha hb ω
    exact hI (a[r], b[r]) (List.mem_iff_getElem.2 ⟨r, by rw [List.length_zip]; omega,
      List.getElem_zip⟩) ω
  · intro hI pq hpq ω
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hpq
    rw [List.length_zip] at hr
    simp only [List.getElem_zip]
    exact hI r (by omega) (by omega) ω

/-- A search over `List.finRange` as a search over `List.range`. -/
theorem altF_find?_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).find? p).map Fin.val =
      (List.range n).find? (fun j => if hj : j < n then p ⟨j, hj⟩ else false) := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map]
  congr 2
  funext j
  simp only [Function.comp_apply, dite_eq_left j.2]

end AltIdxF

/-- Raising the bound keeps a list of lists of permutations valid. -/
theorem altF_permListListAt_mono {w : ℕ} {m : ℕ → ℕ} {q f f' N : ℕ}
    {L : List (List (Equiv.Perm (Fin N)))} (h : PermListListAt w m q L f) (hf : f ≤ f') :
    PermListListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-! ### The shared register file of the oracle-calling routines -/

namespace AltFactorsW

open Algorithm Algorithm.AltFactors

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The size of the shared bank: the registers of `IsAltTestW`, which contain those of the
membership code `CM` and of the [LST26] code `CQ`. -/
def bk (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : ℕ :=
  48 + IsAltTestW.bkA CM CQ

/-- The membership code fits the shared bank. -/
theorem leM (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : CM.r ≤ bk CM CQ := by
  unfold bk IsAltTestW.bkA OrderW.bk; omega

/-- The [LST26] code fits the shared bank. -/
theorem leQ (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : CQ.r ≤ bk CM CQ := by
  unfold bk IsAltTestW.bkA; omega

/-- `IsAltTestW` fits the shared bank. -/
theorem leA (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    48 + IsAltTestW.bkA CM CQ ≤ bk CM CQ := le_refl _

/-- Input: the address of the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT {K : ℕ} : Fin (96 + K) := ⟨0, by omega⟩
/-- Input: the address of the generators `gR` (`PermListAt`; preserved). -/
abbrev pR {K : ℕ} : Fin (96 + K) := ⟨1, by omega⟩
/-- Input: the address of the element `h` (`PermAt`; preserved). -/
abbrev ph {K : ℕ} : Fin (96 + K) := ⟨2, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {K : ℕ} : Fin (96 + K) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {K : ℕ} : Fin (96 + K) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {K : ℕ} : Fin (96 + K) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier {K : ℕ} : Fin (96 + K) := ⟨19, by omega⟩
/-- Output: the address of the result. -/
abbrev res {K : ℕ} : Fin (96 + K) := ⟨20, by omega⟩
/-- Constant one. -/
abbrev one {K : ℕ} : Fin (96 + K) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero {K : ℕ} : Fin (96 + K) := ⟨7, by omega⟩
/-- The address of the table of factor indices. -/
abbrev tab {K : ℕ} : Fin (96 + K) := ⟨8, by omega⟩
/-- The number `k` of factors. -/
abbrev kk {K : ℕ} : Fin (96 + K) := ⟨9, by omega⟩
/-- Outer loop index. -/
abbrev ii {K : ℕ} : Fin (96 + K) := ⟨12, by omega⟩
/-- Inner loop index. -/
abbrev jj {K : ℕ} : Fin (96 + K) := ⟨16, by omega⟩
/-- The address of `h⁻¹`. -/
abbrev pHi {K : ℕ} : Fin (96 + K) := ⟨10, by omega⟩
/-- The address of `Tsᵢ ++ gR`. -/
abbrev pXi {K : ℕ} : Fin (96 + K) := ⟨13, by omega⟩
/-- The address of the conjugated generators of factor `i`. -/
abbrev pAi {K : ℕ} : Fin (96 + K) := ⟨14, by omega⟩
/-- The address of `Tsⱼ ++ gR`. -/
abbrev pXj {K : ℕ} : Fin (96 + K) := ⟨21, by omega⟩
/-- The index found so far. -/
abbrev idx {K : ℕ} : Fin (96 + K) := ⟨17, by omega⟩
/-- `1` once an index is found. -/
abbrev found {K : ℕ} : Fin (96 + K) := ⟨18, by omega⟩
/-- The frontier at the start of the outer iterations. -/
abbrev F0 {K : ℕ} : Fin (96 + K) := ⟨11, by omega⟩
/-- The frontier at the start of the inner iterations. -/
abbrev F1 {K : ℕ} : Fin (96 + K) := ⟨15, by omega⟩
/-- First flag of a subgroup comparison. -/
abbrev fl1 {K : ℕ} : Fin (96 + K) := ⟨22, by omega⟩
/-- Second flag of a subgroup comparison. -/
abbrev fl2 {K : ℕ} : Fin (96 + K) := ⟨23, by omega⟩
/-- `memAll`: the address of the tested list. -/
abbrev mA {K : ℕ} : Fin (96 + K) := ⟨24, by omega⟩
/-- `memAll`: the address of the generators. -/
abbrev mB {K : ℕ} : Fin (96 + K) := ⟨25, by omega⟩
/-- `memAll`: the result flag. -/
abbrev mflag {K : ℕ} : Fin (96 + K) := ⟨26, by omega⟩
/-- `memAll`: loop index. -/
abbrev mk {K : ℕ} : Fin (96 + K) := ⟨27, by omega⟩
/-- `memAll`: the length of the tested list. -/
abbrev mlen {K : ℕ} : Fin (96 + K) := ⟨28, by omega⟩
/-- Scratch. -/
abbrev tmp {K : ℕ} : Fin (96 + K) := ⟨29, by omega⟩
/-- Scratch. -/
abbrev tmp2 {K : ℕ} : Fin (96 + K) := ⟨30, by omega⟩
/-- The address of the offset table. -/
abbrev offB {K : ℕ} : Fin (96 + K) := ⟨31, by omega⟩
/-- The address of the list of alternating indices. -/
abbrev idxB {K : ℕ} : Fin (96 + K) := ⟨32, by omega⟩
/-- The running sum of the degrees. -/
abbrev acc {K : ℕ} : Fin (96 + K) := ⟨33, by omega⟩
/-- The number of alternating indices found. -/
abbrev cnt {K : ℕ} : Fin (96 + K) := ⟨34, by omega⟩

/-- The fixed bank for the oracle-free routines: register `j` is register `48 + j`. -/
def fbank {K k : ℕ} (hk : k ≤ 48) (j : Fin k) : Fin (96 + K) :=
  ⟨48 + j.val, by have := j.2; omega⟩

/-- The shared bank for the codes: register `j` is register `96 + j`. -/
def obank {K k : ℕ} (hk : k ≤ K) (j : Fin k) : Fin (96 + K) :=
  ⟨96 + j.val, by have := j.2; omega⟩

theorem fbank_ne {K k : ℕ} (hk : k ≤ 48) (j : Fin k) (i : Fin (96 + K))
    (hi : i.val < 48 ∨ 96 ≤ i.val) : fbank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fbank] at h₁
  omega

theorem fbank_injective {K k : ℕ} (hk : k ≤ 48) : (fbank (K := K) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [fbank] at this
  exact Fin.ext (by omega)

theorem obank_ne {K k : ℕ} (hk : k ≤ K) (j : Fin k) (i : Fin (96 + K)) (hi : i.val < 96) :
    obank hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

theorem obank_injective {K k : ℕ} (hk : k ≤ K) : (obank hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

section Roles

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- The membership code in the shared bank. -/
abbrev obankM : Fin CM.r → Fin (96 + bk CM CQ) := obank (leM CM CQ)
/-- The [LST26] code in the shared bank. -/
abbrev obankQ : Fin CQ.r → Fin (96 + bk CM CQ) := obank (leQ CM CQ)
/-- `IsAltTestW` in the shared bank. -/
abbrev obankA : Fin (48 + IsAltTestW.bkA CM CQ) → Fin (96 + bk CM CQ) := obank (leA CM CQ)

/-- Bank register `CM.pS`. -/
abbrev cS : Fin (96 + bk CM CQ) := obankM CM.pS
/-- Bank register `CM.pg`. -/
abbrev cG : Fin (96 + bk CM CQ) := obankM CM.pg
/-- Bank register `CM.beta`. -/
abbrev cBeta : Fin (96 + bk CM CQ) := obankM CM.beta
/-- Bank register `CM.half`. -/
abbrev cHalf : Fin (96 + bk CM CQ) := obankM CM.half
/-- Bank register `CM.frontier`. -/
abbrev cFr : Fin (96 + bk CM CQ) := obankM CM.frontier
/-- Bank register `CM.flag`. -/
abbrev cFlag : Fin (96 + bk CM CQ) := obankM CM.flag
/-- Bank register `CM.res`. -/
abbrev cRes : Fin (96 + bk CM CQ) := obankM CM.res
/-- Bank register `IsAltTestW.pX`. -/
abbrev xX : Fin (96 + bk CM CQ) := obankA IsAltTestW.pX
/-- Bank register `IsAltTestW.pR`. -/
abbrev xR : Fin (96 + bk CM CQ) := obankA IsAltTestW.pR
/-- Bank register `IsAltTestW.nn`. -/
abbrev xN : Fin (96 + bk CM CQ) := obankA IsAltTestW.nn
/-- Bank register `IsAltTestW.beta`. -/
abbrev xBeta : Fin (96 + bk CM CQ) := obankA IsAltTestW.beta
/-- Bank register `IsAltTestW.half`. -/
abbrev xHalf : Fin (96 + bk CM CQ) := obankA IsAltTestW.half
/-- Bank register `IsAltTestW.frontier`. -/
abbrev xFr : Fin (96 + bk CM CQ) := obankA IsAltTestW.frontier
/-- Bank register `IsAltTestW.flag`. -/
abbrev xFlag : Fin (96 + bk CM CQ) := obankA IsAltTestW.flag
/-- Bank register `CQ.pG`. -/
abbrev rG : Fin (96 + bk CM CQ) := obankQ CQ.pG
/-- Bank register `CQ.pK`. -/
abbrev rK : Fin (96 + bk CM CQ) := obankQ CQ.pK
/-- Bank register `CQ.beta`. -/
abbrev rB : Fin (96 + bk CM CQ) := obankQ CQ.beta
/-- Bank register `CQ.half`. -/
abbrev rH : Fin (96 + bk CM CQ) := obankQ CQ.half
/-- Bank register `CQ.frontier`. -/
abbrev rF : Fin (96 + bk CM CQ) := obankQ CQ.frontier
/-- Bank register `CQ.res`. -/
abbrev rRes : Fin (96 + bk CM CQ) := obankQ CQ.res

end Roles

/-- The [LST26] roles are distinct registers. -/
theorem qroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (rG (CM := CM) (CQ := CQ)) ≠ rK ∧ (rG (CM := CM) (CQ := CQ)) ≠ rB ∧
      (rG (CM := CM) (CQ := CQ)) ≠ rH ∧ (rG (CM := CM) (CQ := CQ)) ≠ rF ∧
      (rK (CM := CM) (CQ := CQ)) ≠ rB ∧ (rK (CM := CM) (CQ := CQ)) ≠ rH ∧
      (rK (CM := CM) (CQ := CQ)) ≠ rF ∧ (rB (CM := CM) (CQ := CQ)) ≠ rH ∧
      (rB (CM := CM) (CQ := CQ)) ≠ rF ∧ (rH (CM := CM) (CQ := CQ)) ≠ rF := by
  have hnd := CQ.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := obank_injective (leQ CM CQ)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- The input roles of `IsAltTestW` are distinct registers. -/
theorem xroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (xX (CM := CM) (CQ := CQ)) ≠ xR ∧ (xX (CM := CM) (CQ := CQ)) ≠ xN ∧
      (xX (CM := CM) (CQ := CQ)) ≠ xBeta ∧ (xX (CM := CM) (CQ := CQ)) ≠ xHalf ∧
      (xX (CM := CM) (CQ := CQ)) ≠ xFr ∧ (xR (CM := CM) (CQ := CQ)) ≠ xN ∧
      (xR (CM := CM) (CQ := CQ)) ≠ xBeta ∧ (xR (CM := CM) (CQ := CQ)) ≠ xHalf ∧
      (xR (CM := CM) (CQ := CQ)) ≠ xFr ∧ (xN (CM := CM) (CQ := CQ)) ≠ xBeta ∧
      (xN (CM := CM) (CQ := CQ)) ≠ xHalf ∧ (xN (CM := CM) (CQ := CQ)) ≠ xFr ∧
      (xBeta (CM := CM) (CQ := CQ)) ≠ xHalf ∧ (xBeta (CM := CM) (CQ := CQ)) ≠ xFr ∧
      (xHalf (CM := CM) (CQ := CQ)) ≠ xFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro e; have := congrArg Fin.val e; simp [obank] at this)

/-- The degree of a factor is within the [LST26] bound. -/
theorem altDeg_le (CQ : SimpleQuotientRepCode OQ) {N L : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L) (j : Fin Ts.length) :
    altDeg OM OQ Ts gR j ≤ citedPolyBound CQ.c (N + 2 * L) := by
  have h := CQ.run_size (factorGens Ts gR j) gR
  have hps : permListsSize [factorGens Ts gR j, gR] =
      N + (factorGens Ts gR j).length + gR.length := SocleFactorsW.permListsSize_pair _ _
  have hlen : (factorGens Ts gR j).length + gR.length ≤ 2 * L := by
    have h1 : Ts[(j : ℕ)].length + gR.length ≤ L := hL _ (List.getElem_mem j.2)
    have h2 : (factorGens Ts gR j).length = Ts[(j : ℕ)].length + gR.length := by
      simp only [factorGens, List.length_append]; rfl
    omega
  have hmono := membership_citedPolyBound_le CQ.c
    (show permListsSize [factorGens Ts gR j, gR] ≤ N + 2 * L by rw [hps]; omega)
  unfold altDeg repDeg
  split_ifs
  · omega
  · exact Nat.zero_le _

/-- The offsets are within `j` times the [LST26] bound. -/
theorem altSum_le (CQ : SimpleQuotientRepCode OQ) {N L : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L) :
    ∀ j ≤ Ts.length, ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum ≤
      j * citedPolyBound CQ.c (N + 2 * L)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [altF_sum_take_succ _ (by omega), Nat.succ_mul]
    have := altSum_le CQ hL j (by omega)
    have := altDeg_le (OM := OM) CQ hL ⟨j, by omega⟩
    omega

/-- The membership roles are distinct registers. -/
theorem mroles (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (cS (CM := CM) (CQ := CQ)) ≠ cG ∧ (cS (CM := CM) (CQ := CQ)) ≠ cBeta ∧
      (cS (CM := CM) (CQ := CQ)) ≠ cHalf ∧ (cS (CM := CM) (CQ := CQ)) ≠ cFr ∧
      (cS (CM := CM) (CQ := CQ)) ≠ cFlag ∧ (cG (CM := CM) (CQ := CQ)) ≠ cBeta ∧
      (cG (CM := CM) (CQ := CQ)) ≠ cHalf ∧ (cG (CM := CM) (CQ := CQ)) ≠ cFr ∧
      (cG (CM := CM) (CQ := CQ)) ≠ cFlag ∧ (cBeta (CM := CM) (CQ := CQ)) ≠ cHalf ∧
      (cBeta (CM := CM) (CQ := CQ)) ≠ cFr ∧ (cBeta (CM := CM) (CQ := CQ)) ≠ cFlag ∧
      (cHalf (CM := CM) (CQ := CQ)) ≠ cFr ∧ (cHalf (CM := CM) (CQ := CQ)) ≠ cFlag ∧
      (cFr (CM := CM) (CQ := CQ)) ≠ cFlag := by
  have hnd := CM.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, -⟩, ⟨n23, n24, n25, n26, -⟩, ⟨n34, n35, n36, -⟩,
    ⟨n45, n46, -⟩, ⟨n56, -⟩, -, -⟩ := hnd
  have inj := obank_injective (leM CM CQ)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n23, inj.ne n24,
    inj.ne n25, inj.ne n26, inj.ne n34, inj.ne n35, inj.ne n36, inj.ne n45, inj.ne n46,
    inj.ne n56⟩

/-- The membership flag after a call, as `memTest`. -/
theorem cflag_eq {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}
    {z : Data (96 + bk CM CQ)} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {g : Equiv.Perm (Fin N)}
    (hout : match OM.run S g with
      | none => z.regs (cFlag (CM := CM) (CQ := CQ)) = 0
      | some P => z.regs (cFlag (CM := CM) (CQ := CQ)) = 1 ∧
          SLPAt z.mem (z.regs (cRes (CM := CM) (CQ := CQ))) P
            (z.regs (cFr (CM := CM) (CQ := CQ)))) :
    z.regs (cFlag (CM := CM) (CQ := CQ)) = (memTest OM S g).toNat := by
  unfold memTest
  cases hrun : OM.run S g with
  | none =>
    rw [hrun] at hout
    exact hout
  | some P =>
    rw [hrun] at hout
    exact hout.1

/-! #### `List.all` by membership tests -/

/-- The membership code in the shared bank. -/
def cmCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := CM.code.rename obankM

/-- One entry of `memAll`: clear `mflag` unless the entry lies in the group generated by the
list at `mB`. -/
def memBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  tmp ← mA + one; tmp ← tmp + mk; tmp ← *tmp;
  cS ← mB; cG ← tmp; cBeta ← beta; cHalf ← half; cFr ← frontier; ⟪cmCode CM CQ⟫;
  tmp ← cFlag; if tmp = zero then [ mflag ← zero ] else [ tmp ← tmp ]; mk ← mk + one ]

/-- All entries. -/
def memLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt mk mlen) (memBody CM CQ)

/-- **`A.all (memTest M B)`** for the lists at `mA` and `mB`: one membership call per entry of
`A`, with the oracle's scratch above the frontier (not advanced). -/
def memAll (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[ mflag ← one; mk ← #0; mlen ← *mA; ⟪memLoop CM CQ⟫ ]

/-- The instruction bound of `memAll` for `a` tested entries and `b` generators of degree `N`. -/
def memAllTime (CM : MembershipCode OM) (N a b : ℕ) : ℕ :=
  a * (citedPolyBound CM.c (N + b) + 16) + 5

/-- The invariant of `memAll` after `r` entries, from the state `y₀` at its start. -/
def MInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {N : ℕ}
    (y₀ : Data (96 + bk CM CQ)) (A B : List (Equiv.Perm (Fin N))) (F : ℕ) (r : ℕ)
    (y : Data (96 + bk CM CQ)) : Prop :=
  y.regs mflag = ((A.take r).all (memTest OM B)).toNat ∧ y.regs mlen = A.length ∧
    (∀ a < F, y.mem a = y₀.mem a) ∧
    ∀ i : Fin (96 + bk CM CQ), i.val < 48 → i ≠ mflag → i ≠ mk → i ≠ mlen → i ≠ tmp →
      y.regs i = y₀.regs i

theorem memBody_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) {y₀ : Data (96 + bk CM CQ)} {N F : ℕ} {A B : List (Equiv.Perm (Fin N))}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hF : y₀.regs frontier = F) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hA : PermListAt w y₀.mem (y₀.regs mA) A F) (hB : PermListAt w y₀.mem (y₀.regs mB) B F)
    (hfit : Fits w (F + citedPolyBound CM.c (N + B.length))) (y : Data (96 + bk CM CQ))
    (hy : MInv CM CQ y₀ A B F (y.regs mk) y) (hlt : y.regs mk < A.length) :
    ∃ z, ExecWithin w (memBody CM CQ) y z (citedPolyBound CM.c (N + B.length) + 14) ∧
      MInv CM CQ y₀ A B F (y.regs mk + 1) z ∧ z.regs mk = y.regs mk + 1 := by
  obtain ⟨r, hr⟩ : ∃ r, y.regs mk = r := ⟨_, rfl⟩
  rw [hr] at hy hlt ⊢
  obtain ⟨yfl, ylen, ymem, ykeep⟩ := hy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := mroles CM CQ
  have hAf := hA.1
  have hBf := hB.1
  have yA : y.regs mA = y₀.regs mA := ykeep mA (by simp) (by simp) (by simp) (by simp) (by simp)
  have yB : y.regs mB = y₀.regs mB := ykeep mB (by simp) (by simp) (by simp) (by simp) (by simp)
  have yone : y.regs one = 1 :=
    (ykeep one (by simp) (by simp) (by simp) (by simp) (by simp)).trans hone
  have yzero : y.regs zero = 0 :=
    (ykeep zero (by simp) (by simp) (by simp) (by simp) (by simp)).trans hzero
  have ybeta : y.regs beta = radix w :=
    (ykeep beta (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 :=
    (ykeep half (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
  have yF : y.regs frontier = F :=
    (ykeep frontier (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF
  have hpr : y.mem (y₀.regs mA + 1 + r) = y₀.mem (y₀.regs mA + 1 + r) := ymem _ (by omega)
  have f1 : Fits w (y₀.regs mA + 1) := hfit.of_le (by omega)
  have f2 : Fits w (y₀.regs mA + 1 + r) := hfit.of_le (by omega)
  have f3 : Fits w (r + 1) := hfit.of_le (by omega)
  have hBy : PermListAt w y.mem (y₀.regs mB) B F := hB.mono_mem ymem
  have hAr : PermAt w y.mem (y₀.mem (y₀.regs mA + 1 + r)) A[r] F := (hA.2.2 r hlt).mono_mem ymem
  unfold memBody
  wram_exec [yA, yone, hr, hpr, yB, ybeta, yhalf, yF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (CM.exec (y₁.comap obankM) (N := N) (f := F) (S := B)
      (g := A[r]) hw
      (by show y₁.regs cBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs cHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs cFr = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs cS) B F; rw [em₁]; subst hy₁; wram_simp; exact hBy)
      (by show PermAt w y₁.mem (y₁.regs cG) A[r] F; rw [em₁]; subst hy₁; wram_simp; exact hAr)
      (by rw [PruneW.permListsSize_singleton]; exact hfit))
    renamed (obank_injective _) with z₁ ⟨⟨hout₁, -, -, hmem₁, -⟩, hframe₁⟩
  have hfl : z₁.regs cFlag = (memTest OM B A[r]).toNat := cflag_eq hout₁
  have k₁ : ∀ i : Fin (96 + bk CM CQ), i.val < 96 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => obank_ne _ j i hi
  have z₁mk : z₁.regs mk = r := by rw [k₁ mk (by simp)]; subst hy₁; wram_simp [hr]
  have z₁zero : z₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hy₁; wram_simp [yzero]
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp [yone]
  have z₁fl : z₁.regs mflag = ((A.take r).all (memTest OM B)).toNat := by
    rw [k₁ mflag (by simp)]; subst hy₁; wram_simp [yfl]
  have zkeep : ∀ i : Fin (96 + bk CM CQ), i.val < 48 → i ≠ mflag → i ≠ mk → i ≠ mlen →
      i ≠ tmp → z₁.regs i = y₀.regs i := by
    intro i hi h₁ h₂ h₃ h₄
    rw [k₁ i (by omega)]; subst hy₁; wram_simp; exact ykeep i hi h₁ h₂ h₃ h₄
  have zlen : z₁.regs mlen = A.length := by rw [k₁ mlen (by simp)]; subst hy₁; wram_simp [ylen]
  have zmem : ∀ a < F, z₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a ha, em₁, ymem a ha]
  have hsucc := altF_all_take_succ (memTest OM B) A hlt
  have hps : permListsSize [B] = N + B.length := PruneW.permListsSize_singleton B
  clear hframe₁ hmem₁ hout₁
  wram_exec [hfl, z₁zero, z₁mk, z₁one]
  · -- not a member
    have hq : memTest OM B A[r] = false := by
      cases hq : memTest OM B A[r]
      · rfl
      · rw [hq] at hc; simp at hc
    refine ⟨by rw [hps]; omega, ⟨by wram_simp; rw [hsucc, hq]; simp, by wram_simp [zlen],
      fun a ha => by wram_simp; exact zmem a ha,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩
  · -- a member
    have hq : memTest OM B A[r] = true := by
      cases hq : memTest OM B A[r]
      · rw [hq] at hc; simp at hc
      · rfl
    refine ⟨by rw [hps]; omega, ⟨by wram_simp; rw [z₁fl, hsucc, hq]; simp, by wram_simp [zlen],
      fun a ha => by wram_simp; exact zmem a ha,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩

/-- **`A.all (memTest M B)` by membership calls.** With the lists `A` at `mA` and `B` at `mB`
(`PermListAt`, degree `N`) below the frontier `F`, `radix w` in `beta`, `w / 2` in `half`, the
constants in `one` and `zero`, and `F + (CM.c (N + |B| + 1))^CM.c` fitting a word, `memAll` sets
`mflag` to `(A.all (memTest M B)).toNat` (one call of the membership code per entry of `A`, its
scratch above `F`) within `memAllTime CM N |A| |B|` instructions. Memory below `F` and the own
registers other than `mflag`, `mk`, `mlen`, `tmp` are unchanged. -/
theorem memAll_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (y : Data (96 + bk CM CQ)) {N F : ℕ} {A B : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hA : PermListAt w y.mem (y.regs mA) A F) (hB : PermListAt w y.mem (y.regs mB) B F)
    (hfit : Fits w (F + citedPolyBound CM.c (N + B.length))) :
    ∃ z, ExecWithin w (memAll CM CQ) y z (memAllTime CM N A.length B.length) ∧
      z.regs mflag = (A.all (memTest OM B)).toNat ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ i : Fin (96 + bk CM CQ), i.val < 48 → i ≠ mflag → i ≠ mk → i ≠ mlen → i ≠ tmp →
        z.regs i = y.regs i := by
  have hAf := hA.1
  have hAlen := hA.2.1
  unfold memAll
  wram_exec [hone, hAlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs mk = 0 := by subst hy₁; wram_simp
  have hI₁ : MInv CM CQ y A B F (y₁.regs mk) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp; simp, by wram_simp, fun a _ => by wram_simp,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp⟩
  obtain ⟨y₂, hy₂, ⟨yfl, -, ymem, ykeep⟩, -⟩ := ExecWithin.loop_count (index := mk)
    (limit := mlen) (body := memBody CM CQ) (MInv CM CQ y A B F) (fun z hz => hz.2.1)
    (memBody_step CM CQ hw hbeta hhalf hF hone hzero hA hB hfit) (by omega) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  rw [List.take_length] at yfl
  have e : A.length * (citedPolyBound CM.c (N + B.length) + 14 + 2) =
      A.length * (citedPolyBound CM.c (N + B.length) + 16) := by ring
  refine ⟨by unfold memAllTime; omega, yfl, ymem, ykeep⟩


/-! #### Oracle-free routines in the fixed bank -/

/-- The fixed bank for 12-register routines (`PermInv`, `PermListAppendW`). -/
abbrev bank12 {K : ℕ} : Fin 12 → Fin (96 + K) := fbank (by norm_num)
/-- The fixed bank for `PermOfFunW`. -/
abbrev bank13 {K : ℕ} : Fin 13 → Fin (96 + K) := fbank (by norm_num)
/-- The fixed bank for `ConjListW`. -/
abbrev bank24 {K : ℕ} : Fin 24 → Fin (96 + K) := fbank (by norm_num)

/-- `PermInv` in the fixed bank. -/
def invCode {K : ℕ} : Code .standard (96 + K) := PermInv.program.rename bank12
/-- `PermListAppendW` in the fixed bank. -/
def appendCode {K : ℕ} : Code .standard (96 + K) := PermListAppendW.program.rename bank12
/-- `ConjListW` in the fixed bank. -/
def conjCode {K : ℕ} : Code .standard (96 + K) := ConjListW.program.rename bank24
/-- `PermOfFunW` in the fixed bank. -/
def pofCode {K : ℕ} : Code .standard (96 + K) := PermOfFunW.program.rename bank13

/-- Bank register `PermInv.pa`. -/
abbrev iPa {K : ℕ} : Fin (96 + K) := bank12 PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr {K : ℕ} : Fin (96 + K) := bank12 PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes {K : ℕ} : Fin (96 + K) := bank12 PermInv.res
/-- Bank register `PermListAppendW.pa`. -/
abbrev aA {K : ℕ} : Fin (96 + K) := bank12 PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aB {K : ℕ} : Fin (96 + K) := bank12 PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aF {K : ℕ} : Fin (96 + K) := bank12 PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aR {K : ℕ} : Fin (96 + K) := bank12 PermListAppendW.res
/-- Bank register `ConjListW.ph`. -/
abbrev qH {K : ℕ} : Fin (96 + K) := bank24 ConjListW.ph
/-- Bank register `ConjListW.phi`. -/
abbrev qHi {K : ℕ} : Fin (96 + K) := bank24 ConjListW.phi
/-- Bank register `ConjListW.px`. -/
abbrev qX {K : ℕ} : Fin (96 + K) := bank24 ConjListW.px
/-- Bank register `ConjListW.frontier`. -/
abbrev qF {K : ℕ} : Fin (96 + K) := bank24 ConjListW.frontier
/-- Bank register `ConjListW.res`. -/
abbrev qR {K : ℕ} : Fin (96 + K) := bank24 ConjListW.res
/-- Bank register `PermOfFunW.pa`. -/
abbrev pPa {K : ℕ} : Fin (96 + K) := bank13 PermOfFunW.pa
/-- Bank register `PermOfFunW.nn`. -/
abbrev pNn {K : ℕ} : Fin (96 + K) := bank13 PermOfFunW.nn
/-- Bank register `PermOfFunW.frontier`. -/
abbrev pFr {K : ℕ} : Fin (96 + K) := bank13 PermOfFunW.frontier
/-- Bank register `PermOfFunW.res`. -/
abbrev pRes {K : ℕ} : Fin (96 + K) := bank13 PermOfFunW.res

/-- `memAllTime` is monotone. -/
theorem memAllTime_mono (CM : MembershipCode OM) (N : ℕ) {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    memAllTime CM N a b ≤ memAllTime CM N L L := by
  unfold memAllTime
  have := membership_citedPolyBound_le CM.c (show N + b ≤ N + L by omega)
  have := Nat.mul_le_mul ha (show citedPolyBound CM.c (N + b) + 16 ≤
    citedPolyBound CM.c (N + L) + 16 by omega)
  omega

/-! #### The factor index -/

/-- **One comparison** of the inner search: `Tsⱼ ++ gR` (`PermListAppendW`) at the frontier `F1`,
then `A.all (memTest M (Tsⱼ ++ gR))` and `(Tsⱼ ++ gR).all (memTest M A)` (`memAll`), and the
index `j` is recorded when both hold (`subgroupEqTest`). -/
def testCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  frontier ← F1; tmp ← pT + one; tmp ← tmp + jj; tmp ← *tmp;
  aA ← tmp; aB ← pR; aF ← frontier; ⟪appendCode⟫; pXj ← aR; frontier ← aF;
  mA ← pAi; mB ← pXj; ⟪memAll CM CQ⟫; fl1 ← mflag;
  mA ← pXj; mB ← pAi; ⟪memAll CM CQ⟫; fl2 ← mflag;
  if fl1 = one then [ if fl2 = one then [ idx ← jj; found ← one ] else [ tmp ← tmp ] ]
    else [ tmp ← tmp ] ]

/-- The instruction bound of one comparison, for lists of at most `L` entries of degree `N`. -/
def testTime (CM : MembershipCode OM) (N L : ℕ) : ℕ := 2 * memAllTime CM N L L + 7 * L + 40

theorem test_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (96 + bk CM CQ)) {N F₁ PT j L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR A : List (Equiv.Perm (Fin N))} (hF1 : y.regs F1 = F₁) (hpT : y.regs pT = PT)
    (hj : y.regs jj = j) (hjk : j < Ts.length) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hT : PermListListAt w y.mem PT Ts F₁) (hR : PermListAt w y.mem (y.regs pR) gR F₁)
    (hA : PermListAt w y.mem (y.regs pAi) A F₁) (hL : Ts[j].length + gR.length ≤ L)
    (hAL : A.length ≤ L) (hfit : Fits w (F₁ + 1 + L + citedPolyBound CM.c (N + L))) :
    ∃ z, ExecWithin w (testCode CM CQ) y z (testTime CM N L) ∧
      (subgroupEqTest OM A (Ts[j] ++ gR) = true → z.regs idx = j ∧ z.regs found = 1) ∧
      (subgroupEqTest OM A (Ts[j] ++ gR) = false →
        z.regs idx = y.regs idx ∧ z.regs found = y.regs found) ∧
      (∀ a < F₁, z.mem a = y.mem a) ∧
      ∀ i : Fin (96 + bk CM CQ), i.val < 17 → z.regs i = y.regs i := by
  have hTf := hT.1
  have hTj : PermListAt w y.mem (y.mem (PT + 1 + j)) Ts[j] F₁ := hT.2.2 j hjk
  have f1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PT + 1 + j) := hfit.of_le (by omega)
  have fA : Fits w (F₁ + 1 + Ts[j].length + gR.length) := hfit.of_le (by omega)
  have hPB1 := membership_citedPolyBound_le CM.c
    (show N + (Ts[j] ++ gR).length ≤ N + L by rw [List.length_append]; omega)
  have hPB2 := membership_citedPolyBound_le CM.c (show N + A.length ≤ N + L by omega)
  unfold testCode
  wram_exec [hF1, hpT, hone, hj]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec (y₁.comap bank12) (f := F₁) (l₁ := Ts[j]) (l₂ := gR)
      (by show y₁.regs aF = F₁; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aA) Ts[j] F₁; rw [em₁]; subst hy₁; wram_simp;
          exact hTj)
      (by show PermListAt w y₁.mem (y₁.regs aB) gR F₁; rw [em₁]; subst hy₁; wram_simp; exact hR)
      fA)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  obtain ⟨FX, hFX⟩ : ∃ F', F₁ + 1 + Ts[j].length + gR.length = F' := ⟨_, rfl⟩
  have hres₁' : z₁.regs aR = F₁ := hres₁
  have hfr₁' : z₁.regs aF = FX := by rw [← hFX]; exact hfr₁
  have hcat₁' : PermListAt w z₁.mem F₁ (Ts[j] ++ gR) FX := by rw [← hfr₁']; exact hcat₁
  have k₁ : ∀ i : Fin (96 + bk CM CQ), i.val < 48 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => fbank_ne _ j i (Or.inl hi)
  have m₁ : ∀ a < F₁, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ i : Fin (96 + bk CM CQ), i.val < 19 → z₁.regs i = y.regs i := by
    intro i hi
    rw [k₁ i (by omega)]; subst hy₁; wram_simp
  have z₁pAi : z₁.regs pAi = y.regs pAi := z₁keep pAi (by simp)
  have hA₁ : PermListAt w z₁.mem (y.regs pAi) A FX := (hA.mono_mem m₁).mono (by omega)
  clear hframe₁ hmem₁ hcat₁ hfr₁ hres₁
  wram_exec [hres₁', hfr₁', z₁pAi]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (memAll_exec CM CQ hw y₂ (N := N) (F := FX) (A := A) (B := Ts[j] ++ gR)
      (by subst hy₂; wram_simp [z₁keep beta (by simp), hbeta])
      (by subst hy₂; wram_simp [z₁keep half (by simp), hhalf])
      (by subst hy₂; wram_simp)
      (by subst hy₂; wram_simp [z₁keep one (by simp), hone])
      (by subst hy₂; wram_simp [z₁keep zero (by simp), hzero])
      (by rw [em₂]; subst hy₂; wram_simp; exact hA₁)
      (by rw [em₂]; subst hy₂; wram_simp; exact hcat₁')
      (hfit.of_le (by omega)))
    with z₂ ⟨hfl₂, hmem₂, hkeep₂⟩
  have z₂keep : ∀ i : Fin (96 + bk CM CQ), i.val < 19 → z₂.regs i = y.regs i := by
    intro i hi
    rw [hkeep₂ i (by omega) (by intro e; subst e; simp at hi) (by intro e; subst e; simp at hi)
      (by intro e; subst e; simp at hi) (by intro e; subst e; simp at hi)]
    subst hy₂; wram_simp; exact z₁keep i hi
  have z₂pXj : z₂.regs pXj = F₁ := by
    rw [hkeep₂ pXj (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₂; wram_simp
  have z₂fr : z₂.regs frontier = FX := by
    rw [hkeep₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₂; wram_simp
  have m₂ : ∀ a < FX, z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hA₂ : PermListAt w z₂.mem (y.regs pAi) A FX := hA₁.mono_mem m₂
  have hX₂ : PermListAt w z₂.mem F₁ (Ts[j] ++ gR) FX := hcat₁'.mono_mem m₂
  clear hkeep₂ hmem₂
  wram_exec [z₂pXj, z₂keep pAi (by simp)]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  wram_call (memAll_exec CM CQ hw y₃ (N := N) (F := FX) (A := Ts[j] ++ gR) (B := A)
      (by subst hy₃; wram_simp [z₂keep beta (by simp), hbeta])
      (by subst hy₃; wram_simp [z₂keep half (by simp), hhalf])
      (by subst hy₃; wram_simp [z₂fr])
      (by subst hy₃; wram_simp [z₂keep one (by simp), hone])
      (by subst hy₃; wram_simp [z₂keep zero (by simp), hzero])
      (by rw [em₃]; subst hy₃; wram_simp; exact hX₂)
      (by rw [em₃]; subst hy₃; wram_simp; exact hA₂)
      (hfit.of_le (by omega)))
    with z₃ ⟨hfl₃, hmem₃, hkeep₃⟩
  have z₃keep : ∀ i : Fin (96 + bk CM CQ), i.val < 19 → z₃.regs i = y.regs i := by
    intro i hi
    rw [hkeep₃ i (by omega) (by intro e; subst e; simp at hi) (by intro e; subst e; simp at hi)
      (by intro e; subst e; simp at hi) (by intro e; subst e; simp at hi)]
    subst hy₃; wram_simp; exact z₂keep i hi
  have z₃fl1 : z₃.regs fl1 = (A.all (memTest OM (Ts[j] ++ gR))).toNat := by
    rw [hkeep₃ fl1 (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₃; wram_simp [hfl₂]
  have z₃one : z₃.regs one = 1 := (z₃keep one (by simp)).trans hone
  have z₃jj : z₃.regs jj = j := (z₃keep jj (by simp)).trans hj
  have m₃ : ∀ a < F₁, z₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, m₂ a (by omega), m₁ a ha]
  have hsub : subgroupEqTest OM A (Ts[j] ++ gR) =
      (A.all (memTest OM (Ts[j] ++ gR)) && (Ts[j] ++ gR).all (memTest OM A)) := rfl
  have hT₀ : PermListAppendW.time Ts[j].length gR.length ≤ 7 * L + 18 := by
    unfold PermListAppendW.time; omega
  have hM1 := memAllTime_mono CM N (a := A.length) (b := (Ts[j] ++ gR).length) (L := L) hAL
    (by rw [List.length_append]; omega)
  have hM2 := memAllTime_mono CM N (a := (Ts[j] ++ gR).length) (b := A.length) (L := L)
    (by rw [List.length_append]; omega) hAL
  clear hkeep₃ hmem₃
  wram_exec [hfl₃, z₃fl1, z₃one, z₃jj]
  · -- both flags hold
    rename_i hc1
    have h1 : A.all (memTest OM (Ts[j] ++ gR)) = true := by
      cases e : A.all (memTest OM (Ts[j] ++ gR))
      · rw [e] at hc1; simp at hc1
      · rfl
    have h2 : (Ts[j] ++ gR).all (memTest OM A) = true := by
      cases e : (Ts[j] ++ gR).all (memTest OM A)
      · rw [e] at hc; simp at hc
      · rfl
    refine ⟨by unfold testTime; omega, fun _ => ⟨by wram_simp, by wram_simp [z₃one]⟩,
      fun hf => by rw [hsub, h1, h2] at hf; simp at hf, fun a ha => by wram_simp; exact m₃ a ha,
      fun i hi => by wram_simp; exact z₃keep i (by omega)⟩
  · -- the second flag fails
    have h2 : (Ts[j] ++ gR).all (memTest OM A) = false := by
      cases e : (Ts[j] ++ gR).all (memTest OM A)
      · rfl
      · rw [e] at hc; simp at hc
    refine ⟨by unfold testTime; omega, fun ht => by rw [hsub, h2] at ht; simp at ht,
      fun _ => ⟨by wram_simp; exact z₃keep idx (by simp), by wram_simp; exact z₃keep found (by simp)⟩,
      fun a ha => by wram_simp; exact m₃ a ha, fun i hi => by wram_simp; exact z₃keep i (by omega)⟩
  · -- the first flag fails
    have h1 : A.all (memTest OM (Ts[j] ++ gR)) = false := by
      cases e : A.all (memTest OM (Ts[j] ++ gR))
      · rfl
      · rw [e] at hc; simp at hc
    refine ⟨by unfold testTime; omega, fun ht => by rw [hsub, h1] at ht; simp at ht,
      fun _ => ⟨by wram_simp; exact z₃keep idx (by simp), by wram_simp; exact z₃keep found (by simp)⟩,
      fun a ha => by wram_simp; exact m₃ a ha, fun i hi => by wram_simp; exact z₃keep i (by omega)⟩


/-- One index of the inner search: compare unless an index was found. -/
def innerBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  if found = zero then [ ⟪testCode CM CQ⟫ ] else [ tmp ← tmp ]; jj ← jj + one ]

/-- **The inner search** over `j < k`: the first `j` with `subgroupEqTest M A (Tsⱼ ++ gR)`. -/
def innerLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt jj kk) (innerBody CM CQ)

/-- The invariant of the inner search after `j` indices, from the state `y₀` at its start: the
registers below `jj` are unchanged; `found`/`idx` record the first index below `j` passing the
test (`idx` keeps its initial value when there is none); memory below `F₁` is unchanged. -/
def IInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR A : List (Equiv.Perm (Fin N)))
    (y₀ : Data (96 + bk CM CQ)) (F₁ : ℕ) (j : ℕ) (y : Data (96 + bk CM CQ)) : Prop :=
  (∀ i : Fin (96 + bk CM CQ), i.val < 16 → y.regs i = y₀.regs i) ∧
    ((List.range j).find? (altF_fiTest OM Ts gR A) = none →
      y.regs found = 0 ∧ y.regs idx = y₀.regs idx) ∧
    (∀ c, (List.range j).find? (altF_fiTest OM Ts gR A) = some c →
      y.regs found = 1 ∧ y.regs idx = c) ∧
    (∀ a < F₁, y.mem a = y₀.mem a)

theorem inner_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (96 + bk CM CQ)} {N F₁ PT L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR A : List (Equiv.Perm (Fin N))} (hF1 : y₀.regs F1 = F₁) (hpT : y₀.regs pT = PT)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hbeta : y₀.regs beta = radix w)
    (hhalf : y₀.regs half = w / 2)
    (hT : PermListListAt w y₀.mem PT Ts F₁) (hR : PermListAt w y₀.mem (y₀.regs pR) gR F₁)
    (hA : PermListAt w y₀.mem (y₀.regs pAi) A F₁) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hAL : A.length ≤ L) (hfit : Fits w (F₁ + 1 + L + citedPolyBound CM.c (N + L)))
    (y : Data (96 + bk CM CQ)) (hy : IInv CM CQ Ts gR A y₀ F₁ (y.regs jj) y)
    (hlt : y.regs jj < Ts.length) :
    ∃ z, ExecWithin w (innerBody CM CQ) y z (testTime CM N L + 4) ∧
      IInv CM CQ Ts gR A y₀ F₁ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ykeep, ynone, ysome, ymem⟩ := hy
  have yzero : y.regs zero = 0 := (ykeep zero (by simp)).trans hzero
  have yone : y.regs one = 1 := (ykeep one (by simp)).trans hone
  have hstep := altF_find?_range_succ (altF_fiTest OM Ts gR A) j
  have hpj : altF_fiTest OM Ts gR A j = subgroupEqTest OM A (Ts[j] ++ gR) := by
    simp only [altF_fiTest, dite_eq_left hlt]
  have f1 : Fits w (j + 1) := hfit.of_le (by have := hT.1; omega)
  unfold innerBody
  wram_exec [yzero]
  · -- no index found yet: compare
    have hnone : (List.range j).find? (altF_fiTest OM Ts gR A) = none := by
      cases e : (List.range j).find? (altF_fiTest OM Ts gR A) with
      | none => rfl
      | some c => have := (ysome c e).1; omega
    obtain ⟨yfound, yidx⟩ := ynone hnone
    wram_call (test_exec CM CQ hw y (N := N) (F₁ := F₁) (PT := PT) (j := j) (L := L) (Ts := Ts)
        (gR := gR) (A := A) ((ykeep F1 (by simp)).trans hF1) ((ykeep pT (by simp)).trans hpT) hj
        hlt yone yzero ((ykeep beta (by simp)).trans hbeta) ((ykeep half (by simp)).trans hhalf)
        (hT.mono_mem ymem) (by rw [ykeep pR (by simp)]; exact hR.mono_mem ymem)
        (by rw [ykeep pAi (by simp)]; exact hA.mono_mem ymem) (hL _ (List.getElem_mem hlt)) hAL
        hfit)
      with z ⟨htrue, hfalse, hzmem, hzkeep⟩
    have zone : z.regs one = 1 := (hzkeep one (by simp)).trans yone
    have zjj : z.regs jj = j := (hzkeep jj (by simp)).trans hj
    wram_exec [zone, zjj]
    refine ⟨⟨fun i hi => by wram_simp; exact (hzkeep i (by omega)).trans (ykeep i hi), ?_, ?_,
      fun a ha => by wram_simp; exact (hzmem a ha).trans (ymem a ha)⟩, by wram_simp⟩
    · intro hn
      rw [hstep, hnone, Option.none_or] at hn
      have hpf : subgroupEqTest OM A (Ts[j] ++ gR) = false := by
        rw [← hpj]
        by_contra hc
        rw [ite_eq_left (by simpa using hc)] at hn
        simp at hn
      obtain ⟨e1, e2⟩ := hfalse hpf
      exact ⟨by wram_simp; rw [e2, yfound], by wram_simp; rw [e1, yidx]⟩
    · intro c hc
      rw [hstep, hnone, Option.none_or] at hc
      have hpt : subgroupEqTest OM A (Ts[j] ++ gR) = true := by
        rw [← hpj]
        by_contra hc'
        rw [ite_eq_right hc'] at hc
        simp at hc
      have hcj : c = j := by
        rw [ite_eq_left (by rw [hpj]; exact hpt)] at hc
        simpa using hc.symm
      obtain ⟨e1, e2⟩ := htrue hpt
      exact ⟨by wram_simp; exact e2, by wram_simp; rw [e1, hcj]⟩
  · -- an index was found: skip
    obtain ⟨c, hc'⟩ : ∃ c, (List.range j).find? (altF_fiTest OM Ts gR A) = some c := by
      cases e : (List.range j).find? (altF_fiTest OM Ts gR A) with
      | none => exact absurd (ynone e).1 hc
      | some c => exact ⟨c, rfl⟩
    refine ⟨⟨fun i hi => by wram_simp; exact ykeep i hi, ?_, ?_,
      fun a ha => by wram_simp; exact ymem a ha⟩, by wram_simp [yone, hj]⟩
    · intro hn
      rw [hstep, hc'] at hn
      simp at hn
    · intro c' hc''
      rw [hstep, hc'] at hc''
      simp only [Option.some_or, Option.some.injEq] at hc''
      obtain ⟨e1, e2⟩ := ysome c hc'
      exact ⟨by wram_simp; exact e1, by wram_simp; rw [e2, hc'']⟩

/-- The instruction bound of the inner search over `k` indices. -/
def innerTime (CM : MembershipCode OM) (N k L : ℕ) : ℕ := k * (testTime CM N L + 6) + 2

/-- **The inner search**: from `found = 0`, `jj = 0` and the conjugated list `A` at `pAi`, the loop
leaves in `idx` the first `j < k` with `subgroupEqTest M A (Tsⱼ ++ gR)`, or the initial `idx`. -/
theorem inner_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (y₀ : Data (96 + bk CM CQ)) {N F₁ PT L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR A : List (Equiv.Perm (Fin N))} (hF1 : y₀.regs F1 = F₁) (hpT : y₀.regs pT = PT)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hbeta : y₀.regs beta = radix w)
    (hhalf : y₀.regs half = w / 2) (hkk : y₀.regs kk = Ts.length) (hjj : y₀.regs jj = 0)
    (hfound : y₀.regs found = 0)
    (hT : PermListListAt w y₀.mem PT Ts F₁) (hR : PermListAt w y₀.mem (y₀.regs pR) gR F₁)
    (hA : PermListAt w y₀.mem (y₀.regs pAi) A F₁) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hAL : A.length ≤ L) (hfit : Fits w (F₁ + 1 + L + citedPolyBound CM.c (N + L))) :
    ∃ z, ExecWithin w (innerLoop CM CQ) y₀ z (innerTime CM N Ts.length L) ∧
      z.regs idx = ((List.range Ts.length).find? (altF_fiTest OM Ts gR A)).getD (y₀.regs idx) ∧
      (∀ i : Fin (96 + bk CM CQ), i.val < 16 → z.regs i = y₀.regs i) ∧
      (∀ a < F₁, z.mem a = y₀.mem a) := by
  have hI₀ : IInv CM CQ Ts gR A y₀ F₁ (y₀.regs jj) y₀ := by
    rw [hjj]
    exact ⟨fun i _ => rfl, fun _ => ⟨hfound, rfl⟩, fun c hc => by simp at hc, fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨zkeep, znone, zsome, zmem⟩, -⟩ := ExecWithin.loop_count (index := jj)
    (limit := kk) (body := innerBody CM CQ) (IInv CM CQ Ts gR A y₀ F₁)
    (fun y hy => (hy.1 kk (by simp)).trans hkk)
    (inner_step CM CQ hw hF1 hpT hone hzero hbeta hhalf hT hR hA hL hAL hfit)
    (by omega) hI₀
  rw [hjj, Nat.sub_zero] at hz
  refine ⟨z, hz.mono (by unfold innerTime; nlinarith), ?_, zkeep, zmem⟩
  cases e : (List.range Ts.length).find? (altF_fiTest OM Ts gR A) with
  | none => rw [Option.getD_none]; exact (znone e).2
  | some c => rw [Option.getD_some]; exact (zsome c e).2


/-! #### The factor permutation -/

/-- **One factor `i`**: `Tsᵢ ++ gR` (`PermListAppendW`) and its conjugate by `h` (`ConjListW`) at
the frontier `F0`, the inner search, and the index in the table. -/
def outerBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  frontier ← F0; tmp ← pT + one; tmp ← tmp + ii; tmp ← *tmp;
  aA ← tmp; aB ← pR; aF ← frontier; ⟪appendCode⟫; pXi ← aR; frontier ← aF;
  qH ← ph; qHi ← pHi; qX ← pXi; qF ← frontier; ⟪conjCode⟫; pAi ← qR; frontier ← qF;
  F1 ← frontier; idx ← ii; found ← zero; jj ← #0; ⟪innerLoop CM CQ⟫;
  tmp ← tab + ii; *tmp ← idx; ii ← ii + one ]

/-- All factors. -/
def outerLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt ii kk) (outerBody CM CQ)

/-- The instruction bound of one factor. -/
def outerTime (CM : MembershipCode OM) (N k L : ℕ) : ℕ :=
  7 * L + ConjListW.time N L + innerTime CM N k L + 40

/-- The cells used above `F0` by one factor, besides the oracle's scratch. -/
def outerAlloc (N L : ℕ) : ℕ := 2 * (1 + L) + ConjListW.alloc N L

/-- The invariant of the loop over the factors after `i` of them, from the state `y₀` at its
start: the registers below `ii` are unchanged; memory below `F0` outside the table is unchanged;
the table holds the indices `factorIndex M Ts gR h i'` for `i' < i`. -/
def OInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (h : Equiv.Perm (Fin N)) (y₀ : Data (96 + bk CM CQ)) (F₀ T0 : ℕ) (i : ℕ)
    (y : Data (96 + bk CM CQ)) : Prop :=
  (∀ r : Fin (96 + bk CM CQ), r.val < 12 → y.regs r = y₀.regs r) ∧
    (∀ a < F₀, (a < T0 ∨ T0 + Ts.length ≤ a) → y.mem a = y₀.mem a) ∧
    ∀ i' < i, ∀ (hk : i' < Ts.length),
      y.mem (T0 + i') = factorIndex OM Ts gR h ⟨i', hk⟩

theorem conjTime_mono (N : ℕ) {a L : ℕ} (h : a ≤ L) : ConjListW.time N a ≤ ConjListW.time N L := by
  unfold ConjListW.time
  have := Nat.mul_le_mul_right (18 * N + 40) h
  omega

theorem conjAlloc_mono (N : ℕ) {a L : ℕ} (h : a ≤ L) :
    ConjListW.alloc N a ≤ ConjListW.alloc N L := by
  unfold ConjListW.alloc
  have := Nat.mul_le_mul_right (2 * (N + 1)) h
  omega

theorem outer_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (96 + bk CM CQ)} {N F₀ T0 PT L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (hF0 : y₀.regs F0 = F₀)
    (htab : y₀.regs tab = T0) (hkk : y₀.regs kk = Ts.length) (hTF : T0 + Ts.length ≤ F₀)
    (hpT : y₀.regs pT = PT) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hT : PermListListAt w y₀.mem PT Ts T0) (hR : PermListAt w y₀.mem (y₀.regs pR) gR T0)
    (hh : PermAt w y₀.mem (y₀.regs ph) h T0) (hhi : PermAt w y₀.mem (y₀.regs pHi) h⁻¹ F₀)
    (hhiT : T0 + Ts.length ≤ y₀.regs pHi) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (F₀ + outerAlloc N L + citedPolyBound CM.c (N + L)))
    (y : Data (96 + bk CM CQ)) (hy : OInv CM CQ Ts gR h y₀ F₀ T0 (y.regs ii) y)
    (hlt : y.regs ii < Ts.length) :
    ∃ z, ExecWithin w (outerBody CM CQ) y z (outerTime CM N Ts.length L) ∧
      OInv CM CQ Ts gR h y₀ F₀ T0 (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨ykeep, ymem, ytab⟩ := hy
  have hoa : outerAlloc N L = 2 * (1 + L) + ConjListW.alloc N L := rfl
  have hTf := hT.1
  have hLi : Ts[i].length + gR.length ≤ L := hL _ (List.getElem_mem hlt)
  have hCA := conjAlloc_mono N (show (Ts[i] ++ gR).length ≤ L by rw [List.length_append]; omega)
  have hCT := conjTime_mono N (show (Ts[i] ++ gR).length ≤ L by rw [List.length_append]; omega)
  have ymemT : ∀ a < T0, y.mem a = y₀.mem a := fun a ha => ymem a (by omega) (Or.inl ha)
  have yF0 : y.regs F0 = F₀ := (ykeep F0 (by simp)).trans hF0
  have ypT : y.regs pT = PT := (ykeep pT (by simp)).trans hpT
  have yone : y.regs one = 1 := (ykeep one (by simp)).trans hone
  have hpi : y.mem (PT + 1 + i) = y₀.mem (PT + 1 + i) := ymemT _ (by omega)
  have hTi : PermListAt w y.mem (y₀.mem (PT + 1 + i)) Ts[i] F₀ :=
    ((hT.2.2 i hlt).mono_mem ymemT).mono (by omega)
  have hRy : PermListAt w y.mem (y.regs pR) gR F₀ := by
    rw [ykeep pR (by simp)]; exact (hR.mono_mem ymemT).mono (by omega)
  have f1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PT + 1 + i) := hfit.of_le (by omega)
  have fA : Fits w (F₀ + 1 + Ts[i].length + gR.length) := hfit.of_le (by omega)
  unfold outerBody
  wram_exec [yF0, ypT, yone, hi, hpi]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec (y₁.comap bank12) (f := F₀) (l₁ := Ts[i]) (l₂ := gR)
      (by show y₁.regs aF = F₀; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aA) Ts[i] F₀; rw [em₁]; subst hy₁; wram_simp;
          exact hTi)
      (by show PermListAt w y₁.mem (y₁.regs aB) gR F₀; rw [em₁]; subst hy₁; wram_simp; exact hRy)
      fA)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  obtain ⟨FX, hFX⟩ : ∃ F', F₀ + 1 + Ts[i].length + gR.length = F' := ⟨_, rfl⟩
  have hres₁' : z₁.regs aR = F₀ := hres₁
  have hfr₁' : z₁.regs aF = FX := by rw [← hFX]; exact hfr₁
  have hcat₁' : PermListAt w z₁.mem F₀ (Ts[i] ++ gR) FX := by rw [← hfr₁']; exact hcat₁
  have k₁ : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₁.regs r = y₁.regs r :=
    fun r hr => hframe₁ r fun j => fbank_ne _ j r (Or.inl hr)
  have m₁ : ∀ a < F₀, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ r : Fin (96 + bk CM CQ), r.val < 19 → z₁.regs r = y.regs r := by
    intro r hr
    rw [k₁ r (by omega)]; subst hy₁; wram_simp
  have hh₁ : PermAt w z₁.mem (y.regs ph) h FX := by
    rw [ykeep ph (by simp)]
    exact ((hh.mono_mem fun a ha => by rw [m₁ a (by omega), ymemT a ha]).mono (by omega))
  have hhi₁ : PermAt w z₁.mem (y.regs pHi) h⁻¹ FX := by
    rw [ykeep pHi (by simp)]
    refine (hhi.frame fun a ha₁ ha₂ => ?_).mono (by omega)
    have := hhi.1
    rw [m₁ a (by omega), ymem a (by omega) (Or.inr (by omega))]
  clear hframe₁ hmem₁ hcat₁ hfr₁ hres₁
  have fC : Fits w (FX + ConjListW.alloc N (Ts[i] ++ gR).length) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁']
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (ConjListW.exec (y₂.comap bank24) (N := N) (f := FX) (X := Ts[i] ++ gR) (h := h)
      (by show y₂.regs qF = FX; subst hy₂; wram_simp)
      (by show PermAt w y₂.mem (y₂.regs qH) h FX; rw [em₂]; subst hy₂; wram_simp
          rw [z₁keep ph (by simp)]; exact hh₁)
      (by show PermAt w y₂.mem (y₂.regs qHi) h⁻¹ FX; rw [em₂]; subst hy₂; wram_simp
          rw [z₁keep pHi (by simp)]; exact hhi₁)
      (by show PermListAt w y₂.mem (y₂.regs qX) (Ts[i] ++ gR) FX; rw [em₂]; subst hy₂; wram_simp
          exact hcat₁')
      fC)
    renamed (fbank_injective _) with z₂ ⟨⟨hres₂, hconj₂, hfr₂, hmem₂, -, -, -⟩, hframe₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', FX + ConjListW.alloc N (Ts[i] ++ gR).length = F' := ⟨_, rfl⟩
  have hres₂' : z₂.regs qR = FX := hres₂
  have hfr₂' : z₂.regs qF = F₁ := by rw [← hF₁]; exact hfr₂
  have hconj₂' : PermListAt w z₂.mem FX (conjList h (Ts[i] ++ gR)) F₁ := by
    rw [← hfr₂']; exact hconj₂
  have k₂ : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₂.regs r = y₂.regs r :=
    fun r hr => hframe₂ r fun j => fbank_ne _ j r (Or.inl hr)
  have m₂ : ∀ a < FX, z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have z₂keep : ∀ r : Fin (96 + bk CM CQ), r.val < 12 → z₂.regs r = y.regs r := by
    intro r hr
    rw [k₂ r (by omega)]; subst hy₂; wram_simp; exact z₁keep r (by omega)
  have z₂ii : z₂.regs ii = i := by
    rw [k₂ ii (by simp)]; subst hy₂; wram_simp; rw [z₁keep ii (by simp)]; exact hi
  clear hframe₂ hmem₂ hconj₂ hfr₂ hres₂ k₂
  wram_exec [hres₂', hfr₂', z₂ii]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  have m₃ : ∀ a < F₀, y₃.mem a = y.mem a := fun a ha => by
    rw [em₃, m₂ a (by omega), m₁ a ha]
  have y₃keep : ∀ r : Fin (96 + bk CM CQ), r.val < 12 → y₃.regs r = y₀.regs r := by
    intro r hr
    subst hy₃; wram_simp; rw [z₂keep r hr]; exact ykeep r hr
  have hconjL : (conjList h (Ts[i] ++ gR)).length ≤ L := by
    rw [conjList, List.length_map, List.length_append]; omega
  wram_call (inner_exec CM CQ hw y₃ (N := N) (F₁ := F₁) (PT := PT) (L := L) (Ts := Ts) (gR := gR)
      (A := conjList h (Ts[i] ++ gR)) (by subst hy₃; wram_simp) ((y₃keep pT (by simp)).trans hpT)
      ((y₃keep one (by simp)).trans hone) ((y₃keep zero (by simp)).trans hzero)
      ((y₃keep beta (by simp)).trans hbeta) ((y₃keep half (by simp)).trans hhalf)
      ((y₃keep kk (by simp)).trans hkk) (by subst hy₃; wram_simp)
      (by subst hy₃; wram_simp [(z₂keep zero (by simp)).trans ((ykeep zero (by simp)).trans hzero)])
      (altF_permListListAt_mono (hT.mono_mem fun a ha => by rw [m₃ a (by omega), ymemT a ha])
        (by omega))
      (by rw [y₃keep pR (by simp)]
          exact (hR.mono_mem fun a ha => by rw [m₃ a (by omega), ymemT a ha]).mono (by omega))
      (by rw [em₃]; subst hy₃; wram_simp; exact hconj₂')
      hL hconjL (hfit.of_le (by omega)))
    with z₃ ⟨hidx₃, hkeep₃, hmem₃⟩
  have hidx₃' : z₃.regs idx = (factorIndex OM Ts gR h ⟨i, hlt⟩ : ℕ) := by
    rw [hidx₃, altF_factorIndex_val]
    congr 1
    subst hy₃; wram_simp
  have z₃tab : z₃.regs tab = T0 := (hkeep₃ tab (by simp)).trans ((y₃keep tab (by simp)).trans htab)
  have z₃ii : z₃.regs ii = i := by rw [hkeep₃ ii (by simp)]; subst hy₃; wram_simp; exact z₂ii
  have z₃one : z₃.regs one = 1 := (hkeep₃ one (by simp)).trans ((y₃keep one (by simp)).trans hone)
  have f3 : Fits w (T0 + i) := hfit.of_le (by omega)
  have f4 : Fits w (i + 1) := hfit.of_le (by omega)
  have m₄ : ∀ a < F₀, z₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), m₃ a ha]
  clear hidx₃ hmem₃
  wram_exec [z₃tab, z₃ii, hidx₃', z₃one]
  refine ⟨by unfold outerTime PermListAppendW.time at *; omega, ⟨fun r hr => ?_, fun a ha hout => ?_,
    fun i' hi' hk => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hkeep₃ r (by omega), y₃keep r hr]
  · wram_simp
    rw [m₄ a ha]
    exact ymem a ha hout
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
    · wram_simp
      rw [m₄ _ (by omega)]
      exact ytab i' hi' hk
    · wram_simp


/-- **The factor permutation** (refines `factorPermF`): reserve the table of factor indices at
the frontier, write `h⁻¹` (`PermInv`), compute `factorIndex M Ts gR h i` for every factor `i`
(`outerLoop`), and the permutation of the table (`PermOfFunW`). -/
def factorPerm (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  one ← #1; zero ← #0; tab ← frontier; kk ← *pT; tmp ← tab + kk; frontier ← tmp;
  iPa ← ph; iFr ← frontier; ⟪invCode⟫; pHi ← iRes; frontier ← iFr;
  F0 ← frontier; ii ← #0; ⟪outerLoop CM CQ⟫;
  pPa ← tab; pNn ← kk; pFr ← F0; ⟪pofCode⟫; res ← pRes; frontier ← pFr ]

/-- **The instruction bound of `factorPerm`** for `k` factors of degree `N` whose generator lists
`Tsᵢ ++ gR` have at most `L` entries: per pair of factors two `memAll` calls (at most `L`
membership calls each, `memAllTime`), and per factor a concatenation and a conjugation. -/
def factorPermTime (CM : MembershipCode OM) (N k L : ℕ) : ℕ :=
  k * (outerTime CM N k L + 2) + 7 * N + 25 * k + 60

/-- **The cells used by `factorPerm`**: the table, `h⁻¹`, one factor's lists, the oracle's
scratch and the seen array of `PermOfFunW`. -/
def factorPermAlloc (CM : MembershipCode OM) (N k L : ℕ) : ℕ :=
  k + N + 1 + outerAlloc N L + citedPolyBound CM.c (N + L) + 2 * k + 1

/-- **The factor permutation on the word RAM** (refines `factorPermF`, and `factorIndex`). With
the factor generators `Ts` at `pT` (`PermListListAt`), `gR` at `pR` (`PermListAt`) and `h` at `ph`
(`PermAt`), of degree `N`, below the frontier `f`, every `Tsᵢ ++ gR` of at most `L` entries,
`radix w` in `beta`, `w / 2` in `half`, and `f + factorPermAlloc CM N |Ts| L` fitting a word, the
program writes the table of `factorIndex M Ts gR h i` at `f, …, f + |Ts| - 1` and the permutation
`factorPermF M Ts gR h` at the address in `res` (above the table), within
`factorPermTime CM N |Ts| L` instructions, calling the membership code `CM` on the same arguments
as `subgroupEqTest`. Memory below `f` and the input registers are unchanged. -/
theorem factorPerm_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (96 + bk CM CQ)) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hh : PermAt w x.mem (x.regs ph) h f) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + factorPermAlloc CM N Ts.length L)) :
    ∃ y, ExecWithin w (factorPerm CM CQ) x y (factorPermTime CM N Ts.length L) ∧
      (∀ i : Fin Ts.length, y.mem (f + i) = factorIndex OM Ts gR h i) ∧
      PermAt w y.mem (y.regs res) (factorPermF OM Ts gR h) (y.regs frontier) ∧
      f + Ts.length ≤ y.regs res ∧ y.regs frontier ≤ f + factorPermAlloc CM N Ts.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs tab = f ∧ y.regs kk = Ts.length ∧
      y.regs one = 1 ∧ y.regs zero = 0 ∧
      ∀ i : Fin (96 + bk CM CQ), i.val < 6 → y.regs i = x.regs i := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  rw [hPT] at hT
  have hTf := hT.1
  have hTlen := hT.2.1
  have hhf := hh.1
  have hfa : factorPermAlloc CM N Ts.length L =
      Ts.length + N + 1 + outerAlloc N L + citedPolyBound CM.c (N + L) + 2 * Ts.length + 1 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hffk : Fits w (f + Ts.length) := hfit.of_le (by omega)
  have hInv : Fits w (f + Ts.length + PermInv.alloc N) :=
    hfit.of_le (by unfold PermInv.alloc; omega)
  unfold factorPerm
  wram_exec [hf, hPT, hTlen]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermInv.exec (y₁.comap bank12) (σ := h) (f := f + Ts.length)
      (by show y₁.regs iFr = f + Ts.length; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs iPa) h (f + Ts.length); rw [em₁]; subst hy₁; wram_simp
          exact hh.mono (by omega))
      hInv)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have hres₁' : z₁.regs iRes = f + Ts.length := hres₁
  have hP₁r : PermAt w z₁.mem (f + Ts.length) h⁻¹ (z₁.regs iFr) := hP₁
  have hfr₁' : z₁.regs iFr ≤ f + Ts.length + PermInv.alloc N := hfr₁
  have hfr₁e : z₁.regs iFr = f + Ts.length + N + 1 := by
    have := hP₁r.1
    unfold PermInv.alloc at hfr₁'
    omega
  have hP₁' : PermAt w z₁.mem (f + Ts.length) h⁻¹ (f + Ts.length + N + 1) := by
    rw [← hfr₁e]; exact hP₁r
  have k₁ : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₁.regs r = y₁.regs r :=
    fun r hr => hframe₁ r fun j => fbank_ne _ j r (Or.inl hr)
  have m₁ : ∀ a < f + Ts.length, z₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ r : Fin (96 + bk CM CQ), r.val < 6 → z₁.regs r = x.regs r := by
    intro r hr
    rw [k₁ r (by omega)]; subst hy₁; wram_simp
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp
  have z₁zero : z₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hy₁; wram_simp
  have z₁tab : z₁.regs tab = f := by rw [k₁ tab (by simp)]; subst hy₁; wram_simp
  have z₁kk : z₁.regs kk = Ts.length := by rw [k₁ kk (by simp)]; subst hy₁; wram_simp
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r k₁
  wram_exec [hres₁', hfr₁e]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  obtain ⟨F₀, hF₀⟩ : ∃ F', f + Ts.length + N + 1 = F' := ⟨_, rfl⟩
  rw [hF₀] at hP₁'
  have y₂F0 : y₂.regs F0 = F₀ := by subst hy₂; wram_simp [hF₀]
  have y₂tab : y₂.regs tab = f := by subst hy₂; wram_simp [z₁tab]
  have y₂kk : y₂.regs kk = Ts.length := by subst hy₂; wram_simp [z₁kk]
  have y₂pT : y₂.regs pT = PT := by subst hy₂; wram_simp [z₁keep pT (by simp), hPT]
  have y₂one : y₂.regs one = 1 := by subst hy₂; wram_simp [z₁one]
  have y₂zero : y₂.regs zero = 0 := by subst hy₂; wram_simp [z₁zero]
  have y₂beta : y₂.regs beta = radix w := by subst hy₂; wram_simp [z₁keep beta (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by subst hy₂; wram_simp [z₁keep half (by simp), hhalf]
  have y₂pHi : y₂.regs pHi = f + Ts.length := by subst hy₂; wram_simp
  have y₂ii : y₂.regs ii = 0 := by subst hy₂; wram_simp
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [em₂, m₁ a (by omega)]
  have y₂keep : ∀ r : Fin (96 + bk CM CQ), r.val < 6 → y₂.regs r = x.regs r := by
    intro r hr
    subst hy₂; wram_simp; exact z₁keep r hr
  have hO₀ : OInv CM CQ Ts gR h y₂ F₀ f (y₂.regs ii) y₂ := by
    rw [y₂ii]
    exact ⟨fun r _ => rfl, fun a _ _ => rfl, fun i' hi' => absurd hi' (by simp)⟩
  have hfitO : Fits w (F₀ + outerAlloc N L + citedPolyBound CM.c (N + L)) :=
    hfit.of_le (by omega)
  obtain ⟨z₂, hz₂, ⟨zkeep, zmem, ztab⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk)
    (body := outerBody CM CQ) (OInv CM CQ Ts gR h y₂ F₀ f)
    (fun y hy => (hy.1 kk (by simp)).trans y₂kk)
    (outer_step CM CQ hw y₂F0 y₂tab y₂kk (by omega) y₂pT y₂one y₂zero y₂beta y₂half
      (altF_permListListAt_mono (hT.mono_mem m₂) le_rfl)
      (by rw [y₂keep pR (by simp)]; exact hR.mono_mem m₂)
      (by rw [y₂keep ph (by simp)]; exact hh.mono_mem m₂)
      (by rw [y₂pHi, em₂]; exact hP₁')
      (by rw [y₂pHi]) hL hfitO)
    (by omega) hO₀
  rw [y₂ii, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ?_
  have z₂tab : z₂.regs tab = f := (zkeep tab (by simp)).trans y₂tab
  have z₂kk : z₂.regs kk = Ts.length := (zkeep kk (by simp)).trans y₂kk
  have z₂F0 : z₂.regs F0 = F₀ := (zkeep F0 (by simp)).trans y₂F0
  have hF2 : Fits w (F₀ + PermOfFunW.alloc Ts.length) :=
    hfit.of_le (by unfold PermOfFunW.alloc; omega)
  have htab₂ : ∀ i' : Fin Ts.length, z₂.mem (f + i') = factorIndex OM Ts gR h i' :=
    fun i' => ztab i' i'.2 i'.2
  wram_exec [z₂tab, z₂kk, z₂F0]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
  wram_call (PermOfFunW.exec (y₃.comap bank13) (n := Ts.length) (f := F₀)
      (factorIndex OM Ts gR h)
      (by show y₃.regs pFr = F₀; subst hy₃; wram_simp)
      (by show y₃.regs pNn = Ts.length; subst hy₃; wram_simp)
      (by show y₃.regs pPa + Ts.length ≤ F₀; subst hy₃; wram_simp; omega)
      (by
        intro i'
        show y₃.mem (y₃.regs pPa + i') = _
        rw [em₃]
        subst hy₃; wram_simp
        exact htab₂ i')
      hF2)
    renamed (fbank_injective _) with z₃ ⟨⟨hres₃, hP₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have hres₃' : z₃.regs pRes = F₀ := hres₃
  have hfr₃' : z₃.regs pFr = F₀ + 1 + Ts.length := hfr₃
  have hP₃' : PermAt w z₃.mem F₀ (factorPermF OM Ts gR h) (F₀ + 1 + Ts.length) := by
    rw [← hfr₃']; exact hP₃
  have k₃ : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₃.regs r = y₃.regs r :=
    fun r hr => hframe₃ r fun j => fbank_ne _ j r (Or.inl hr)
  have z₃keep : ∀ r : Fin (96 + bk CM CQ), r.val < 12 → z₃.regs r = y₂.regs r := by
    intro r hr
    rw [k₃ r (by omega)]; subst hy₃; wram_simp; exact zkeep r hr
  have m₃ : ∀ a < F₀, z₃.mem a = z₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  clear hframe₃ hmem₃ hP₃ hfr₃ hres₃ k₃
  wram_exec [hres₃', hfr₃']
  refine ⟨?_, fun i' => ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · unfold factorPermTime PermInv.time PermOfFunW.time at *
    omega
  · wram_simp
    rw [m₃ _ (by omega)]
    exact htab₂ i'
  · wram_simp; exact hP₃'
  · wram_simp; omega
  · wram_simp; rw [hfa]; omega
  · wram_simp
    rw [m₃ a (by omega), zmem a (by omega) (Or.inl ha), m₂ a ha]
  · wram_simp; rw [z₃keep tab (by simp)]; exact y₂tab
  · wram_simp; rw [z₃keep kk (by simp)]; exact y₂kk
  · wram_simp; rw [z₃keep one (by simp)]; exact y₂one
  · wram_simp; rw [z₃keep zero (by simp)]; exact y₂zero
  · wram_simp
    rw [z₃keep r (by omega)]
    exact y₂keep r hr

/-- **The factor permutation on renamed registers.** -/
theorem factorPerm_exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ)
    {r' w : ℕ} (g : Fin (96 + bk CM CQ) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hT : PermListListAt w x.mem (x.regs (g pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (g pR)) gR f) (hh : PermAt w x.mem (x.regs (g ph)) h f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + factorPermAlloc CM N Ts.length L)) :
    ∃ y, ExecWithin w ((factorPerm CM CQ).rename g) x y (factorPermTime CM N Ts.length L) ∧
      (∀ i : Fin Ts.length, y.mem (f + i) = factorIndex OM Ts gR h i) ∧
      PermAt w y.mem (y.regs (g res)) (factorPermF OM Ts gR h) (y.regs (g frontier)) ∧
      f + Ts.length ≤ y.regs (g res) ∧
      y.regs (g frontier) ≤ f + factorPermAlloc CM N Ts.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g tab) = f ∧ y.regs (g kk) = Ts.length ∧
      y.regs (g one) = 1 ∧ y.regs (g zero) = 0 ∧
      (∀ i : Fin (96 + bk CM CQ), i.val < 6 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (factorPerm_exec CM CQ hw (x.comap g) hf hbeta hhalf hT hR hh hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩


/-! #### The alternating factors, their degrees and offsets -/

/-- `IsAltTestW` in the shared bank. -/
def altCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := (IsAltTestW.program CM CQ).rename obankA

/-- The [LST26] code in the shared bank. -/
def cqCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := CQ.code.rename obankQ

/-- A closed-form bound on `IsAltTestW.time` (from `IsAltTestW.time_le`), monotone in the total
number `s` of generators. -/
def altTestBound (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N s : ℕ) : ℕ :=
  2 * (s + N ^ 4 + 1) * (citedPolyBound CM.c (N + s + N ^ 3) + 1000 * (N + 1) ^ 5) +
    400 * (N + 1) ^ 4 + 300 * (citedPolyBound CQ.c (N + s) + 1) ^ 3

/-- A closed-form bound on `IsAltTestW.alloc` (from `IsAltTestW.alloc_le`), monotone in `s`. -/
def altAllocBound (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N s : ℕ) : ℕ :=
  2 * (s + N + 1) * (citedPolyBound CM.c (N + s + N ^ 3) + 100 * (N + 1) ^ 5) +
    20 * (N + 1) ^ 4 + 20 * (citedPolyBound CQ.c (N + s) + 1) ^ 3

theorem altTest_time_le (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) :
    IsAltTestW.time CM CQ N sX sR ≤ altTestBound CM CQ N (sX + sR) := by
  have := IsAltTestW.time_le CM CQ N sX sR
  unfold altTestBound
  have e1 : N + (sX + sR) + N ^ 3 = N + sX + sR + N ^ 3 := by ring
  have e2 : N + (sX + sR) = N + sX + sR := by ring
  rw [e1, e2]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem altTest_alloc_le (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N sX sR : ℕ) :
    IsAltTestW.alloc CM CQ N sX sR ≤ altAllocBound CM CQ N (sX + sR) := by
  have := IsAltTestW.alloc_le CM CQ N sX sR
  unfold altAllocBound
  have e1 : N + (sX + sR) + N ^ 3 = N + sX + sR + N ^ 3 := by ring
  have e2 : N + (sX + sR) = N + sX + sR := by ring
  rw [e1, e2]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem altTestBound_mono (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N : ℕ)
    {s s' : ℕ} (h : s ≤ s') : altTestBound CM CQ N s ≤ altTestBound CM CQ N s' := by
  unfold altTestBound
  have h1 := membership_citedPolyBound_le CM.c (show N + s + N ^ 3 ≤ N + s' + N ^ 3 by omega)
  have h2 := membership_citedPolyBound_le CQ.c (show N + s ≤ N + s' by omega)
  have h3 : 2 * (s + N ^ 4 + 1) ≤ 2 * (s' + N ^ 4 + 1) := by omega
  have h4 := Nat.mul_le_mul h3 (Nat.add_le_add_right h1 (1000 * (N + 1) ^ 5))
  have h5 := Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) 3
  have h6 := Nat.mul_le_mul_left 300 h5
  omega

theorem altAllocBound_mono (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N : ℕ)
    {s s' : ℕ} (h : s ≤ s') : altAllocBound CM CQ N s ≤ altAllocBound CM CQ N s' := by
  unfold altAllocBound
  have h1 := membership_citedPolyBound_le CM.c (show N + s + N ^ 3 ≤ N + s' + N ^ 3 by omega)
  have h2 := membership_citedPolyBound_le CQ.c (show N + s ≤ N + s' by omega)
  have h3 : 2 * (s + N + 1) ≤ 2 * (s' + N + 1) := by omega
  have h4 := Nat.mul_le_mul h3 (Nat.add_le_add_right h1 (100 * (N + 1) ^ 5))
  have h5 := Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) 3
  have h6 := Nat.mul_le_mul_left 20 h5
  omega

/-- The degree of an alternating factor from [LST26], and its index in the list `I_A`. -/
def degPart (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  rG ← pXi; rK ← pR; rB ← beta; rH ← half; rF ← frontier; ⟪cqCode CM CQ⟫; tmp ← rRes;
  tmp ← *tmp; tmp2 ← idxB + one; tmp2 ← tmp2 + cnt; *tmp2 ← ii; cnt ← cnt + one ]

/-- **One factor `i`**: `Tsᵢ ++ gR` at `F0`, the test of Lemma 10 (`IsAltTestW`), and, if it
holds, the degree `tᵢ` ([LST26]) and the index `i` in `I_A`; then `altDeg i` in the degree table,
and the next offset. -/
def altBody (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  frontier ← F0; tmp ← pT + one; tmp ← tmp + ii; tmp ← *tmp;
  aA ← tmp; aB ← pR; aF ← frontier; ⟪appendCode⟫; pXi ← aR; frontier ← aF;
  xX ← pXi; xR ← pR; xN ← nn; xBeta ← beta; xHalf ← half; xFr ← frontier; ⟪altCode CM CQ⟫;
  fl1 ← xFlag; if fl1 = one then [ ⟪degPart CM CQ⟫ ] else [ tmp ← zero ];
  tmp2 ← tab + ii; *tmp2 ← tmp; acc ← acc + tmp; tmp2 ← offB + ii; tmp2 ← tmp2 + one;
  *tmp2 ← acc; ii ← ii + one ]

/-- All factors. -/
def altLoop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := .loop (.lt ii kk) (altBody CM CQ)

/-- The instruction bound of one factor. -/
def altIterTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N L : ℕ) : ℕ :=
  7 * L + altTestBound CM CQ N (2 * L) + citedPolyBound CQ.c (N + 2 * L) + 60

/-- The invariant of the loop over the factors after `i` of them, from the state `y₀` at its
start (tables at `T0`: degrees, offsets, alternating indices). -/
def AInv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {N : ℕ}
    (Ts : List (List (Equiv.Perm (Fin N)))) (gR : List (Equiv.Perm (Fin N)))
    (y₀ : Data (96 + bk CM CQ)) (F₀ T0 : ℕ) (i : ℕ) (y : Data (96 + bk CM CQ)) : Prop :=
  (∀ r : Fin (96 + bk CM CQ), r.val < 12 → y.regs r = y₀.regs r) ∧
    y.regs offB = T0 + Ts.length ∧ y.regs idxB = T0 + 2 * Ts.length + 1 ∧
    y.regs acc = ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum ∧
    y.regs cnt = ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length ∧
    (∀ a < F₀, (a < T0 ∨ T0 + 3 * Ts.length + 2 ≤ a) → y.mem a = y₀.mem a) ∧
    (∀ j < i, ∀ (hk : j < Ts.length), y.mem (T0 + j) = altDeg OM OQ Ts gR ⟨j, hk⟩) ∧
    (∀ j ≤ i, y.mem (T0 + Ts.length + j) = ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum) ∧
    ∀ c (hc : c < ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length),
      y.mem (T0 + 2 * Ts.length + 2 + c) = ((List.range i).filter (altF_isAltNat OM OQ Ts gR))[c]

theorem filter_range_length_le (p : ℕ → Bool) (i : ℕ) :
    ((List.range i).filter p).length ≤ i := by
  have := List.length_filter_le p (List.range i)
  rwa [List.length_range] at this


/-- **The invariant after one more factor**, from the facts about the state after its
iteration. -/
theorem ainv_succ (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {N : ℕ}
    {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    {y₀ y Z : Data (96 + bk CM CQ)} {F₀ T0 i : ℕ} (hTF : T0 + 3 * Ts.length + 2 ≤ F₀)
    (hlt : i < Ts.length) (hy : AInv CM CQ Ts gR y₀ F₀ T0 i y)
    (hkeep : ∀ r : Fin (96 + bk CM CQ), r.val < 12 → Z.regs r = y.regs r)
    (hoff : Z.regs offB = y.regs offB) (hidx : Z.regs idxB = y.regs idxB)
    (hacc : Z.regs acc = y.regs acc + altDeg OM OQ Ts gR ⟨i, hlt⟩)
    (hcnt : Z.regs cnt = y.regs cnt + if altF_isAltNat OM OQ Ts gR i = true then 1 else 0)
    (hmem : ∀ a < F₀, a ≠ T0 + i → a ≠ T0 + Ts.length + (i + 1) →
      a ≠ T0 + 2 * Ts.length + 2 + y.regs cnt → Z.mem a = y.mem a)
    (hdeg : Z.mem (T0 + i) = altDeg OM OQ Ts gR ⟨i, hlt⟩)
    (hoffs : Z.mem (T0 + Ts.length + (i + 1)) = y.regs acc + altDeg OM OQ Ts gR ⟨i, hlt⟩)
    (hidxs : altF_isAltNat OM OQ Ts gR i = true →
      Z.mem (T0 + 2 * Ts.length + 2 + y.regs cnt) = i)
    (hidxs' : altF_isAltNat OM OQ Ts gR i = false →
      Z.mem (T0 + 2 * Ts.length + 2 + y.regs cnt) = y.mem (T0 + 2 * Ts.length + 2 + y.regs cnt)) :
    AInv CM CQ Ts gR y₀ F₀ T0 (i + 1) Z := by
  obtain ⟨ykeep, yoff, yidx, yacc, ycnt, ymem, ydeg, yoffs, yidxs⟩ := hy
  have hcl := filter_range_length_le (altF_isAltNat OM OQ Ts gR) i
  have hfs := altF_filter_range_succ (altF_isAltNat OM OQ Ts gR) i
  refine ⟨fun r hr => (hkeep r hr).trans (ykeep r hr), hoff.trans yoff, hidx.trans yidx, ?_, ?_,
    fun a ha hout => ?_, fun j hj hk => ?_, fun j hj => ?_, fun c hc => ?_⟩
  · rw [hacc, yacc, altF_sum_take_succ _ hlt]
  · rw [hcnt, ycnt, hfs, List.length_append]
    by_cases hp : altF_isAltNat OM OQ Ts gR i = true
    · rw [ite_eq_left hp, ite_eq_left hp]; rfl
    · rw [ite_eq_right hp, ite_eq_right hp]; rfl
  · rw [hmem a ha (by omega) (by omega) (by omega)]
    exact ymem a ha hout
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [hmem _ (by omega) (by omega) (by omega) (by omega)]
      exact ydeg j hj hk
    · exact hdeg
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
    · rw [hmem _ (by omega) (by omega) (by omega) (by omega)]
      exact yoffs j (by omega)
    · rw [hoffs, yacc, altF_sum_take_succ _ hlt]
  · by_cases hp : altF_isAltNat OM OQ Ts gR i = true
    · have hfs' : (List.range (i + 1)).filter (altF_isAltNat OM OQ Ts gR) =
          (List.range i).filter (altF_isAltNat OM OQ Ts gR) ++ [i] := by
        rw [hfs, ite_eq_left hp]
      have hc' : c < ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length + 1 := by
        rw [hfs', List.length_append] at hc; simpa using hc
      rw [List.getElem_of_eq hfs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc'' | hc''
      · rw [List.getElem_append_left hc'', hmem _ (by omega) (by omega) (by omega)
          (by rw [ycnt]; omega)]
        exact yidxs c hc''
      · subst hc''
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← ycnt]
        exact hidxs hp
    · have hfs' : (List.range (i + 1)).filter (altF_isAltNat OM OQ Ts gR) =
          (List.range i).filter (altF_isAltNat OM OQ Ts gR) := by
        rw [hfs, ite_eq_right hp, List.append_nil]
      have hc' : c < ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length := by
        rw [hfs'] at hc; exact hc
      rw [List.getElem_of_eq hfs', hmem _ (by omega) (by omega) (by omega) (by rw [ycnt]; omega)]
      exact yidxs c hc'


/-- Registers below `12` differ from the scratch registers of `altBody`. -/
theorem lt12_ne {K : ℕ} {r : Fin (96 + K)} (hr : r.val < 12) :
    r ≠ tmp ∧ r ≠ tmp2 ∧ r ≠ cnt ∧ r ≠ acc ∧ r ≠ ii ∧ r ≠ frontier ∧ r ≠ pXi ∧ r ≠ fl1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; simp at hr)

theorem alt_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (96 + bk CM CQ)} {N F₀ T0 PT L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} (hF0 : y₀.regs F0 = F₀) (htab : y₀.regs tab = T0)
    (hTF : T0 + 3 * Ts.length + 2 ≤ F₀) (hpT : y₀.regs pT = PT) (hnn : y₀.regs nn = N)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (hbeta : y₀.regs beta = radix w)
    (hhalf : y₀.regs half = w / 2) (hT : PermListListAt w y₀.mem PT Ts T0)
    (hR : PermListAt w y₀.mem (y₀.regs pR) gR T0) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (F₀ + 1 + L + altAllocBound CM CQ N (2 * L) +
      citedPolyBound CQ.c (N + 2 * L)))
    (hfitS : Fits w (Ts.length * citedPolyBound CQ.c (N + 2 * L)))
    (y : Data (96 + bk CM CQ)) (hy : AInv CM CQ Ts gR y₀ F₀ T0 (y.regs ii) y)
    (hlt : y.regs ii < Ts.length) :
    ∃ z, ExecWithin w (altBody CM CQ) y z (altIterTime CM CQ N L) ∧
      AInv CM CQ Ts gR y₀ F₀ T0 (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hy' := hy
  obtain ⟨ykeep, yoff, yidx, yacc, ycnt, ymem, -, -, -⟩ := hy
  have hTf := hT.1
  have hLi : Ts[i].length + gR.length ≤ L := hL _ (List.getElem_mem hlt)
  have hcl := filter_range_length_le (altF_isAltNat OM OQ Ts gR) i
  have ymemT : ∀ a < T0, y.mem a = y₀.mem a := fun a ha => ymem a (by omega) (Or.inl ha)
  have yF0 : y.regs F0 = F₀ := (ykeep F0 (by simp)).trans hF0
  have ypT : y.regs pT = PT := (ykeep pT (by simp)).trans hpT
  have yone : y.regs one = 1 := (ykeep one (by simp)).trans hone
  have yzero : y.regs zero = 0 := (ykeep zero (by simp)).trans hzero
  have ytab : y.regs tab = T0 := (ykeep tab (by simp)).trans htab
  have hpi : y.mem (PT + 1 + i) = y₀.mem (PT + 1 + i) := ymemT _ (by omega)
  have hTi : PermListAt w y.mem (y₀.mem (PT + 1 + i)) Ts[i] F₀ :=
    ((hT.2.2 i hlt).mono_mem ymemT).mono (by omega)
  have hRy : PermListAt w y.mem (y.regs pR) gR F₀ := by
    rw [ykeep pR (by simp)]; exact (hR.mono_mem ymemT).mono (by omega)
  have hlen : (Ts[i] ++ gR).length + gR.length ≤ 2 * L := by rw [List.length_append]; omega
  have hAB := altAllocBound_mono CM CQ N hlen
  have hATB := altTestBound_mono CM CQ N hlen
  have hA := altTest_alloc_le CM CQ N (Ts[i] ++ gR).length gR.length
  have hTt := altTest_time_le CM CQ N (Ts[i] ++ gR).length gR.length
  have hps : permListsSize [Ts[i] ++ gR, gR] = N + (Ts[i] ++ gR).length + gR.length :=
    SocleFactorsW.permListsSize_pair _ _
  have hCQ := membership_citedPolyBound_le CQ.c
    (show permListsSize [Ts[i] ++ gR, gR] ≤ N + 2 * L by rw [hps]; omega)
  have f1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PT + 1 + i) := hfit.of_le (by omega)
  have fA : Fits w (F₀ + 1 + Ts[i].length + gR.length) := hfit.of_le (by omega)
  have hpN : altF_isAltNat OM OQ Ts gR i = isAltTest OM OQ (Ts[i] ++ gR) gR := by
    simp only [altF_isAltNat, dite_eq_left hlt]
  have hS1 : ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum + altDeg OM OQ Ts gR ⟨i, hlt⟩ ≤
      Ts.length * citedPolyBound CQ.c (N + 2 * L) := by
    rw [← altF_sum_take_succ _ hlt]
    exact (altSum_le (OM := OM) CQ hL (i + 1) hlt).trans (Nat.mul_le_mul_right _ hlt)
  have fS1 : Fits w (((List.ofFn (altDeg OM OQ Ts gR)).take i).sum +
      altDeg OM OQ Ts gR ⟨i, hlt⟩) := hfitS.of_le hS1
  have fS0 : Fits w ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum := hfitS.of_le (by omega)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := xroles CM CQ
  unfold altBody degPart
  wram_exec [yF0, ypT, yone, hi, hpi]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec (y₁.comap bank12) (f := F₀) (l₁ := Ts[i]) (l₂ := gR)
      (by show y₁.regs aF = F₀; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aA) Ts[i] F₀; rw [em₁]; subst hy₁; wram_simp;
          exact hTi)
      (by show PermListAt w y₁.mem (y₁.regs aB) gR F₀; rw [em₁]; subst hy₁; wram_simp; exact hRy)
      fA)
    renamed (fbank_injective _) with z₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  obtain ⟨FX, hFX⟩ : ∃ F', F₀ + 1 + Ts[i].length + gR.length = F' := ⟨_, rfl⟩
  have hres₁' : z₁.regs aR = F₀ := hres₁
  have hfr₁' : z₁.regs aF = FX := by rw [← hFX]; exact hfr₁
  have hcat₁' : PermListAt w z₁.mem F₀ (Ts[i] ++ gR) FX := by rw [← hfr₁']; exact hcat₁
  have k₁ : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₁.regs r = y₁.regs r :=
    fun r hr => hframe₁ r fun j => fbank_ne _ j r (Or.inl hr)
  have m₁ : ∀ a < F₀, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁keep : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → r ≠ frontier → r ≠ tmp →
      z₁.regs r = y.regs r := by
    intro r hr h₁ h₂
    rw [k₁ r hr]; subst hy₁; wram_simp
  have hR₁ : PermListAt w z₁.mem (y.regs pR) gR FX := (hRy.mono_mem m₁).mono (by omega)
  clear hframe₁ hmem₁ hcat₁ hfr₁ hres₁ k₁
  wram_exec [hres₁', hfr₁', z₁keep nn (by simp) (by simp) (by simp),
    z₁keep beta (by simp) (by simp) (by simp), z₁keep half (by simp) (by simp) (by simp),
    z₁keep pR (by simp) (by simp) (by simp)]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have q1 : y₂.regs xFr = FX := by subst hy₂; wram_simp
  have q2 : y₂.regs xN = N := by subst hy₂; wram_simp; exact (ykeep nn (by simp)).trans hnn
  have q3 : y₂.regs xBeta = radix w := by
    subst hy₂; wram_simp; exact (ykeep beta (by simp)).trans hbeta
  have q4 : y₂.regs xHalf = w / 2 := by
    subst hy₂; wram_simp; exact (ykeep half (by simp)).trans hhalf
  have q5 : PermListAt w y₂.mem (y₂.regs xX) (Ts[i] ++ gR) FX := by
    rw [em₂]; subst hy₂; wram_simp; exact hcat₁'
  have q6 : PermListAt w y₂.mem (y₂.regs xR) gR FX := by
    rw [em₂]; subst hy₂; wram_simp; exact hR₁
  wram_call (IsAltTestW.exec CM CQ hw (y₂.comap obankA) (N := N) (f := FX)
      (X := Ts[i] ++ gR) (gR := gR) q1 q2 q3 q4 q5 q6 (hfit.of_le (by omega)))
    renamed (obank_injective _) with z₂ ⟨⟨hfl₂, -, -, hmem₂, -, -, -, -, -⟩, hframe₂⟩
  have hfl₂' : z₂.regs xFlag = (isAltTest OM OQ (Ts[i] ++ gR) gR).toNat := hfl₂
  have k₂ : ∀ r : Fin (96 + bk CM CQ), r.val < 96 → z₂.regs r = y₂.regs r :=
    fun r hr => hframe₂ r fun j => obank_ne _ j r hr
  have z₂keep : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → r ≠ frontier → r ≠ tmp → r ≠ pXi →
      z₂.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    rw [k₂ r (by omega)]; subst hy₂; wram_simp; exact z₁keep r hr h₁ h₂
  have z₂fr : z₂.regs frontier = FX := by rw [k₂ frontier (by simp)]; subst hy₂; wram_simp
  have z₂pXi : z₂.regs pXi = F₀ := by rw [k₂ pXi (by simp)]; subst hy₂; wram_simp
  have m₂ : ∀ a < F₀, z₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, m₁ a ha]
  have hX₂ : PermListAt w z₂.mem F₀ (Ts[i] ++ gR) FX := hcat₁'.mono_mem fun a ha => by
    rw [hmem₂ a ha, em₂]
  have hR₂ : PermListAt w z₂.mem (y.regs pR) gR FX := hR₁.mono_mem fun a ha => by
    rw [hmem₂ a ha, em₂]
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles CM CQ
  have z₂one : z₂.regs one = 1 := (z₂keep one (by simp) (by simp) (by simp) (by simp)).trans yone
  have z₂zero : z₂.regs zero = 0 :=
    (z₂keep zero (by simp) (by simp) (by simp) (by simp)).trans yzero
  have z₂ii : z₂.regs ii = i := (z₂keep ii (by simp) (by simp) (by simp) (by simp)).trans hi
  have z₂tab : z₂.regs tab = T0 := (z₂keep tab (by simp) (by simp) (by simp) (by simp)).trans ytab
  have z₂off : z₂.regs offB = T0 + Ts.length :=
    (z₂keep offB (by simp) (by simp) (by simp) (by simp)).trans yoff
  have z₂idx : z₂.regs idxB = T0 + 2 * Ts.length + 1 :=
    (z₂keep idxB (by simp) (by simp) (by simp) (by simp)).trans yidx
  have z₂acc : z₂.regs acc = ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum :=
    (z₂keep acc (by simp) (by simp) (by simp) (by simp)).trans yacc
  have z₂cnt : z₂.regs cnt = ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length :=
    (z₂keep cnt (by simp) (by simp) (by simp) (by simp)).trans ycnt
  have hdeg := altF_altDeg_eq OM OQ Ts gR i hlt
  have f3 : Fits w (T0 + 2 * Ts.length + 1 + 1 + y.regs cnt) := hfit.of_le (by omega)
  have f4 : Fits w (T0 + i) := hfit.of_le (by omega)
  have f5 : Fits w (T0 + Ts.length + i + 1) := hfit.of_le (by omega)
  have f6 : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
  have f7 : Fits w (i + 1) := hfit.of_le (by omega)
  clear hframe₂ hmem₂ hfl₂
  wram_exec [hfl₂', z₂one, z₂zero, z₂pXi, z₂fr, z₂ii, z₂tab, z₂off, z₂idx, z₂acc, z₂cnt]
  · -- an alternating factor: its degree from [LST26]
    have hp : isAltTest OM OQ (Ts[i] ++ gR) gR = true := by
      cases e : isAltTest OM OQ (Ts[i] ++ gR) gR
      · rw [e] at hc; simp at hc
      · rfl
    rw [ite_eq_left hp] at hdeg
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
    wram_call (CQ.exec (y₃.comap obankQ) (N := N) (f := FX) (gG := Ts[i] ++ gR) (gK := gR) hw
        (by show y₃.regs rB = radix w; subst hy₃; wram_simp
            rw [z₂keep beta (by simp) (by simp) (by simp) (by simp)]
            exact (ykeep beta (by simp)).trans hbeta)
        (by show y₃.regs rH = w / 2; subst hy₃; wram_simp
            rw [z₂keep half (by simp) (by simp) (by simp) (by simp)]
            exact (ykeep half (by simp)).trans hhalf)
        (by show y₃.regs rF = FX; subst hy₃; wram_simp [z₂fr])
        (by show PermListAt w y₃.mem (y₃.regs rG) (Ts[i] ++ gR) FX; rw [em₃]; subst hy₃
            wram_simp [z₂pXi]; exact hX₂)
        (by show PermListAt w y₃.mem (y₃.regs rK) gR FX; rw [em₃]; subst hy₃; wram_simp
            rw [z₂keep pR (by simp) (by simp) (by simp) (by simp)]; exact hR₂)
        (hfit.of_le (by omega)))
      renamed (obank_injective _) with z₃ ⟨⟨hout₃, -, -, hmem₃, -⟩, hframe₃⟩
    obtain ⟨P3, hP3⟩ : ∃ p, z₃.regs rRes = p := ⟨_, rfl⟩
    have hout₃' : DegPermListAt w z₃.mem P3 (OQ.run (Ts[i] ++ gR) gR) (z₃.regs rF) := by
      rw [← hP3]; exact hout₃
    have ht : z₃.mem P3 = (OQ.run (Ts[i] ++ gR) gR).1 := hout₃'.2.1
    have k₃ : ∀ r : Fin (96 + bk CM CQ), r.val < 96 → z₃.regs r = y₃.regs r :=
      fun r hr => hframe₃ r fun j => obank_ne _ j r hr
    have z₃keep : ∀ r : Fin (96 + bk CM CQ), r.val < 48 → z₃.regs r = z₂.regs r ∨ r = fl1 := by
      intro r hr
      by_cases h : r = fl1
      · exact Or.inr h
      · left; rw [k₃ r (by omega)]; subst hy₃; wram_simp
    have z₃one : z₃.regs one = 1 := by
      rw [(z₃keep one (by simp)).resolve_right (by simp)]; exact z₂one
    have z₃ii : z₃.regs ii = i := by rw [(z₃keep ii (by simp)).resolve_right (by simp)]; exact z₂ii
    have z₃tab : z₃.regs tab = T0 := by
      rw [(z₃keep tab (by simp)).resolve_right (by simp)]; exact z₂tab
    have z₃off : z₃.regs offB = T0 + Ts.length := by
      rw [(z₃keep offB (by simp)).resolve_right (by simp)]; exact z₂off
    have z₃idx : z₃.regs idxB = T0 + 2 * Ts.length + 1 := by
      rw [(z₃keep idxB (by simp)).resolve_right (by simp)]; exact z₂idx
    have z₃acc : z₃.regs acc = ((List.ofFn (altDeg OM OQ Ts gR)).take i).sum := by
      rw [(z₃keep acc (by simp)).resolve_right (by simp)]; exact z₂acc
    have z₃cnt : z₃.regs cnt = ((List.range i).filter (altF_isAltNat OM OQ Ts gR)).length := by
      rw [(z₃keep cnt (by simp)).resolve_right (by simp)]; exact z₂cnt
    have m₃ : ∀ a < F₀, z₃.mem a = y.mem a := fun a ha => by
      rw [hmem₃ a (by omega), em₃, m₂ a ha]
    clear hframe₃ hmem₃ hout₃ k₃
    wram_exec [hP3, ht, z₃one, z₃ii, z₃tab, z₃off, z₃idx, z₃acc, z₃cnt]
    refine ⟨by unfold altIterTime PermListAppendW.time at *; omega, ?_, by wram_simp⟩
    refine ainv_succ CM CQ hTF hlt hy' (fun r hr => ?_) (by wram_simp [z₃off, yoff])
      (by wram_simp [z₃idx, yidx]) (by wram_simp [yacc]; rw [hdeg]) ?_ (fun a ha h₁ h₂ h₃ => ?_)
      (by wram_simp; rw [hdeg]) (by wram_simp; rw [yacc, hdeg]) (fun _ => by wram_simp [ycnt])
      (fun hf => by rw [hpN, hp] at hf; simp at hf)
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := lt12_ne hr
      wram_simp
      rw [(z₃keep r (by omega)).resolve_right n8, z₂keep r (by omega) n6 n1 n7]
    · wram_simp [ycnt]; rw [hpN, hp]; simp
    · wram_simp
      rw [m₃ a ha]
  · -- not an alternating factor
    have hp : isAltTest OM OQ (Ts[i] ++ gR) gR = false := by
      cases e : isAltTest OM OQ (Ts[i] ++ gR) gR
      · rfl
      · rw [e] at hc; simp at hc
    rw [ite_eq_right (by rw [hp]; simp)] at hdeg
    refine ⟨by unfold altIterTime PermListAppendW.time at *; omega, ?_, by wram_simp⟩
    refine ainv_succ CM CQ hTF hlt hy' (fun r hr => ?_) (by wram_simp [z₂off, yoff])
      (by wram_simp [z₂idx, yidx]) (by wram_simp [yacc]; rw [hdeg, Nat.add_zero]) ?_
      (fun a ha h₁ h₂ h₃ => ?_) (by wram_simp; rw [hdeg])
      (by wram_simp; rw [yacc, hdeg, Nat.add_zero])
      (fun ht => by rw [hpN, hp] at ht; simp at ht) (fun _ => by wram_simp; rw [m₂ _ (by omega)])
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := lt12_ne hr
      wram_simp
      rw [z₂keep r (by omega) n6 n1 n7]
    · wram_simp [ycnt, z₂cnt]; rw [hpN, hp]; simp
    · wram_simp
      rw [m₂ a ha]


/-- **The alternating factors, their degrees and the offsets of `Ω_A`** (refines `altIdxF`,
`altDeg` and the block offsets of `finSigmaFinEquiv`): reserve at the frontier the degree table
(`k` cells), the offsets (`k + 1` cells) and the list `I_A` (length cell and `k` cells), then
process every factor (`altLoop`). -/
def altIdx (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (96 + bk CM CQ) := ram[
  one ← #1; zero ← #0; tab ← frontier; kk ← *pT; offB ← tab + kk; idxB ← offB + kk;
  idxB ← idxB + one; tmp ← idxB + one; tmp ← tmp + kk; frontier ← tmp; F0 ← frontier;
  *offB ← zero; acc ← #0; cnt ← #0; ii ← #0; ⟪altLoop CM CQ⟫; *idxB ← cnt; frontier ← F0 ]

/-- **The instruction bound of `altIdx`** for `k` factors of degree `N` whose generator lists
`Tsᵢ ++ gR` have at most `L` entries: per factor a concatenation, the test of Lemma 10
(`IsAltTestW`, bounded by `altTestBound`) and one call of [LST26]. -/
def altIdxTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  k * (altIterTime CM CQ N L + 2) + 25

/-- **The cells used by `altIdx`**: the three tables, one factor's list and the scratch of the
calls, plus room for the offsets (each at most `k` times the [LST26] bound). -/
def altIdxAlloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (N k L : ℕ) : ℕ :=
  3 * k + 3 + L + altAllocBound CM CQ N (2 * L) + citedPolyBound CQ.c (N + 2 * L) +
    k * citedPolyBound CQ.c (N + 2 * L)

/-- **The alternating factors on the word RAM.** With the factor generators `Ts` at `pT`
(`PermListListAt`) and `gR` at `pR` (`PermListAt`), of degree `N` (in `nn`), below the frontier `f`,
every `Tsᵢ ++ gR` of at most `L` entries, `radix w` in `beta`, `w / 2` in `half`, and
`f + altIdxAlloc CM CQ N |Ts| L` fitting a word, the program writes at `f` the degrees
`altDeg M O Ts gR i` (`tᵢ` for `i ∈ I_A`, `0` otherwise), at `f + |Ts|` the offsets
`Σ_{j < i} altDeg j` for `i ≤ |Ts|`, and at `f + 2 |Ts| + 1` the list `I_A = altIdxF M O Ts gR`
(length, then the indices in increasing order), within `altIdxTime CM CQ N |Ts| L` instructions;
the frontier ends at `f + 3 |Ts| + 2`. Each factor is tested by `IsAltTestW` on
`(Tsᵢ ++ gR, gR)`; the degree is read from the output of [LST26] right after the call (the hazard
of `docs/BIGNUM_BRIEF.md` does not arise: no output of a call is used after a later write).
Memory below `f` and the input registers are unchanged. -/
theorem altIdx_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (96 + bk CM CQ)) {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))}
    {gR : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListListAt w x.mem (x.regs pT) Ts f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + altIdxAlloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w (altIdx CM CQ) x y (altIdxTime CM CQ N Ts.length L) ∧
      (∀ i : Fin Ts.length, y.mem (f + i) = altDeg OM OQ Ts gR i) ∧
      (∀ j ≤ Ts.length,
        y.mem (f + Ts.length + j) = ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum) ∧
      y.mem (f + 2 * Ts.length + 1) = (altIdxF OM OQ Ts gR).length ∧
      (∀ c (hc : c < (altIdxF OM OQ Ts gR).length),
        y.mem (f + 2 * Ts.length + 2 + c) = (altIdxF OM OQ Ts gR)[c]) ∧
      y.regs frontier = f + 3 * Ts.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs tab = f ∧ y.regs kk = Ts.length ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      ∀ i : Fin (96 + bk CM CQ), i.val < 6 → y.regs i = x.regs i := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  rw [hPT] at hT
  have hTf := hT.1
  have hTlen := hT.2.1
  have hal : altIdxAlloc CM CQ N Ts.length L = 3 * Ts.length + 3 + L +
      altAllocBound CM CQ N (2 * L) + citedPolyBound CQ.c (N + 2 * L) +
      Ts.length * citedPolyBound CQ.c (N + 2 * L) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (f + Ts.length + Ts.length + 1 + 1 + Ts.length) := hfit.of_le (by omega)
  have hfitS : Fits w (Ts.length * citedPolyBound CQ.c (N + 2 * L)) := hfit.of_le (by omega)
  unfold altIdx
  wram_exec [hf, hPT, hTlen]
  refine WP.name fun y₁ hy₁ => ?_
  have y₁F0 : y₁.regs F0 = f + 3 * Ts.length + 2 := by subst hy₁; wram_simp; omega
  have y₁tab : y₁.regs tab = f := by subst hy₁; wram_simp
  have y₁pT : y₁.regs pT = PT := by subst hy₁; wram_simp [hPT]
  have y₁nn : y₁.regs nn = N := by subst hy₁; wram_simp [hn]
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp
  have y₁zero : y₁.regs zero = 0 := by subst hy₁; wram_simp
  have y₁beta : y₁.regs beta = radix w := by subst hy₁; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by subst hy₁; wram_simp [hhalf]
  have y₁kk : y₁.regs kk = Ts.length := by subst hy₁; wram_simp
  have y₁ii : y₁.regs ii = 0 := by subst hy₁; wram_simp
  have y₁keep : ∀ r : Fin (96 + bk CM CQ), r.val < 6 → y₁.regs r = x.regs r := by
    intro r hr; subst hy₁; wram_simp
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have hA₀ : AInv CM CQ Ts gR y₁ (f + 3 * Ts.length + 2) f (y₁.regs ii) y₁ := by
    rw [y₁ii]
    refine ⟨fun r _ => rfl, by subst hy₁; wram_simp, by subst hy₁; wram_simp; omega,
      by subst hy₁; wram_simp; simp, by subst hy₁; wram_simp; simp, fun a _ _ => rfl,
      fun j hj => absurd hj (by simp), fun j hj => ?_, fun c hc => absurd hc (by simp)⟩
    rw [Nat.le_zero.1 hj]
    subst hy₁; wram_simp; simp
  obtain ⟨y₂, hy₂, hA₂, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk)
    (body := altBody CM CQ) (AInv CM CQ Ts gR y₁ (f + 3 * Ts.length + 2) f)
    (fun y hy => (hy.1 kk (by simp)).trans y₁kk)
    (alt_step CM CQ hw y₁F0 y₁tab (by omega) y₁pT y₁nn y₁one y₁zero y₁beta y₁half
      (altF_permListListAt_mono (hT.mono_mem m₁) le_rfl)
      (by rw [y₁keep pR (by simp)]; exact hR.mono_mem m₁) hL (hfit.of_le (by omega)) hfitS)
    (by omega) hA₀
  rw [y₁ii, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨zkeep, zoff, zidx, zacc, zcnt, zmem, zdeg, zoffs, zidxs⟩ := hA₂
  have hidxEq := altIdxF_eq OM OQ Ts gR
  have z₂F0 : y₂.regs F0 = f + 3 * Ts.length + 2 := (zkeep F0 (by simp)).trans y₁F0
  have hcl := filter_range_length_le (altF_isAltNat OM OQ Ts gR) Ts.length
  wram_exec [zidx, zcnt, z₂F0]
  refine ⟨by unfold altIdxTime; omega, fun i => ?_, fun j hj => ?_, ?_, fun c hc => ?_,
    by wram_simp, fun a ha => ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · have hi := i.2
    wram_simp
    exact zdeg i i.2 i.2
  · wram_simp
    exact zoffs j hj
  · wram_simp
    rw [hidxEq]
  · have hc' : c < ((List.range Ts.length).filter (altF_isAltNat OM OQ Ts gR)).length := by
      rw [← hidxEq]; exact hc
    wram_simp
    rw [zidxs c hc', List.getElem_of_eq hidxEq]
  · wram_simp
    rw [zmem a (by omega) (Or.inl ha), m₁ a ha]
  · wram_simp; rw [zkeep tab (by simp)]; exact y₁tab
  · wram_simp; rw [zkeep kk (by simp)]; exact y₁kk
  · wram_simp; rw [zkeep one (by simp)]; exact y₁one
  · wram_simp; rw [zkeep zero (by simp)]; exact y₁zero
  · wram_simp; rw [zkeep r (by omega)]; exact y₁keep r hr

/-- **The alternating factors on renamed registers.** -/
theorem altIdx_exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r' w : ℕ}
    (g : Fin (96 + bk CM CQ) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f L : ℕ} {Ts : List (List (Equiv.Perm (Fin N)))} {gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hT : PermListListAt w x.mem (x.regs (g pT)) Ts f)
    (hR : PermListAt w x.mem (x.regs (g pR)) gR f) (hL : ∀ T ∈ Ts, T.length + gR.length ≤ L)
    (hfit : Fits w (f + altIdxAlloc CM CQ N Ts.length L)) :
    ∃ y, ExecWithin w ((altIdx CM CQ).rename g) x y (altIdxTime CM CQ N Ts.length L) ∧
      (∀ i : Fin Ts.length, y.mem (f + i) = altDeg OM OQ Ts gR i) ∧
      (∀ j ≤ Ts.length,
        y.mem (f + Ts.length + j) = ((List.ofFn (altDeg OM OQ Ts gR)).take j).sum) ∧
      y.mem (f + 2 * Ts.length + 1) = (altIdxF OM OQ Ts gR).length ∧
      (∀ c (hc : c < (altIdxF OM OQ Ts gR).length),
        y.mem (f + 2 * Ts.length + 2 + c) = (altIdxF OM OQ Ts gR)[c]) ∧
      y.regs (g frontier) = f + 3 * Ts.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g tab) = f ∧ y.regs (g kk) = Ts.length ∧ y.regs (g one) = 1 ∧
      y.regs (g zero) = 0 ∧ (∀ i : Fin (96 + bk CM CQ), i.val < 6 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (altIdx_exec CM CQ hw (x.comap g) hf hn hbeta hhalf hT hR hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end AltFactorsW

end SingleExponentialLIP.WordRAM
