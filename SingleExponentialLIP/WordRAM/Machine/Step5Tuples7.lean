import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4

/-!
# Step 5 of `Shell_D`: comparing keys and looking up stored answers on the word RAM

The table of the cosets `M_{z,z'}` of Step 5 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (§3.3, Eq. (16)) reads the answers of the level comparisons
`R_D(F_{z,a}, F'_{z',a})` through the finite solver `step5CoSolver ans` (`Algorithm/Step5Co.lean`):
the answer stored for the key `(Y, Y')`, found by **first match** in the list of stored answers
(`List.lookup`). This file gives the two routines of that lookup on the word RAM:

* `VecListEqW`: the equality test of two lists of vectors (`VecListAt`), entry by entry with
  `ShellW.VecEqW`;
* `LookupW`: the walk along the stored answers (`Step5CoW.AnsChainAt`) comparing both components
  of each key with `VecListEqW`, stopping at the first match; the result is
  `step5CoSolver ans Y Y'` (`OptCosetAt`), a pointer to the stored answer or a fresh record of
  `none`.

No numbered statement of the paper is proved here; the definitions of Level F are unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ}

/-! ### The equality of two lists of vectors: `VecListEqW` -/

namespace VecListEqW

open ShellW

/-- Bank register `VecEqW.pa`. -/
abbrev qPa : Fin 100 := 77
/-- Bank register `VecEqW.pb`. -/
abbrev qPb : Fin 100 := 78
/-- Bank register `VecEqW.beta`. -/
abbrev qBeta : Fin 100 := 79
/-- Bank register `VecEqW.frontier`. -/
abbrev qFrontier : Fin 100 := 80
/-- Bank register `VecEqW.flag`. -/
abbrev qFlag : Fin 100 := 81
/-- Input: the list `A` (`VecListAt`; preserved). -/
abbrev pa : Fin 100 := 87
/-- Input: the list `B` (`VecListAt`; preserved). -/
abbrev pb : Fin 100 := 88
/-- The radix (preserved). -/
abbrev beta : Fin 100 := 89
/-- The frontier (preserved: only scratch above it is used). -/
abbrev frontier : Fin 100 := 90
/-- Output: `1` if `A = B`, else `0`. -/
abbrev flag : Fin 100 := 91
/-- Constant one. -/
abbrev one : Fin 100 := 92
/-- Constant zero. -/
abbrev zero : Fin 100 := 93
/-- Constant two. -/
abbrev two : Fin 100 := 94
/-- `|A|`. -/
abbrev na : Fin 100 := 95
/-- The index. -/
abbrev j : Fin 100 := 96
/-- Scratch. -/
abbrev s : Fin 100 := 97
/-- Scratch. -/
abbrev t : Fin 100 := 98
/-- Scratch. -/
abbrev u : Fin 100 := 99

/-- One comparison: `A[j]` with `B[j]` (`VecEqW`); the flag is cleared on a difference. -/
def body : Code .standard 100 := ram[
  s ← pa + two; s ← s + j; s ← *s; t ← pb + two; t ← t + j; t ← *t;
  qPa ← s; qPb ← t; qBeta ← beta; qFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  u ← qFlag; if u = zero then [ flag ← zero ] else [ u ← u ]; j ← j + one ]

/-- **The equality test** of the lists at `pa` and `pb`. -/
def program : Code .standard 100 := ram[
  one ← #1; zero ← #0; two ← #2; flag ← #1; na ← *pa; s ← *pb;
  if na = s then [ j ← #0; while j < na do [ ⟪body⟫ ] ] else [ flag ← zero ] ]

/-- The instruction bound of one comparison, for vectors of length `k` with entries of at most `ℓ`
digits. -/
def innerTime (k ℓ : ℕ) : ℕ := VecEqW.time k ℓ + 18

/-- The instruction bound, for lists of `N` vectors. -/
def time (k N ℓ : ℕ) : ℕ := N * (innerTime k ℓ + 2) + 20

/-- The invariant after the entries `i < J`. -/
def EInv (y₀ : Data 100) {k : ℕ} (A B : List (Fin k → ℚ)) (f J : ℕ) (y : Data 100) : Prop :=
  (∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → q ≠ u → q ≠ flag → q ≠ j →
      y.regs q = y₀.regs q) ∧
    (∀ a < f, y.mem a = y₀.mem a) ∧
    y.regs flag = if ∀ i < J, A.getD i 0 = B.getD i 0 then 1 else 0

set_option maxHeartbeats 3200000 in
/-- **One comparison on the word RAM.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 100) {k : ℕ} {A B : List (Fin k → ℚ)}
    {PA PB f ℓ : ℕ} (hpa : y₀.regs pa = PA) (hpb : y₀.regs pb = PB)
    (hA : VecListAt w y₀.mem PA A.get f) (hB : VecListAt w y₀.mem PB B.get f)
    (hlen : A.length = B.length) (hbeta : y₀.regs beta = radix w) (hfr : y₀.regs frontier = f)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0) (htwo : y₀.regs two = 2)
    (hAd : ∀ v ∈ A, ∀ i, ratDigits w (v i) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + VecEqW.alloc ℓ)) (y : Data 100)
    (hy : EInv y₀ A B f (y.regs j) y) (hlt : y.regs j < A.length) :
    ∃ z, ExecWithin w body y z (innerTime k ℓ) ∧ EInv y₀ A B f (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨J, hJ⟩ : ∃ J, y.regs j = J := ⟨_, rfl⟩
  rw [hJ] at hy hlt ⊢
  obtain ⟨hregs, hmem, hfl⟩ := hy
  have r_pa : y.regs pa = PA := by
    rw [hregs pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpa]
  have r_pb : y.regs pb = PB := by
    rw [hregs pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have r_fr : y.regs frontier = f := by
    rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_zero : y.regs zero = 0 := by
    rw [hregs zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have r_two : y.regs two = 2 := by
    rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have hA' := hA
  obtain ⟨hAf, -, -, hAV⟩ := hA'
  have hB' := hB
  obtain ⟨hBf, -, -, hBV⟩ := hB'
  have hltB : J < B.length := by omega
  have hAJ : VecAt w y.mem (y.mem (PA + 2 + J)) A[J] f := by
    have := hAV ⟨J, hlt⟩
    simp only [List.get_eq_getElem] at this
    rw [hmem _ (by omega)]
    exact this.mono_mem fun a ha => hmem a ha
  have hBJ : VecAt w y.mem (y.mem (PB + 2 + J)) B[J] f := by
    have := hBV ⟨J, hltB⟩
    simp only [List.get_eq_getElem] at this
    rw [hmem _ (by omega)]
    exact this.mono_mem fun a ha => hmem a ha
  have fA : Fits w (PA + 2 + J) := hfit.of_le (by omega)
  have fB : Fits w (PB + 2 + J) := hfit.of_le (by omega)
  have fJ : Fits w (J + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_pa, r_pb, hJ, r_beta, r_fr, r_two]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨e₁, e₂, e₃, e₄, em₁, k₁⟩ : x₁.regs qPa = y.mem (PA + 2 + J) ∧
      x₁.regs qPb = y.mem (PB + 2 + J) ∧ x₁.regs qBeta = radix w ∧ x₁.regs qFrontier = f ∧
      x₁.mem = y.mem ∧ (∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → x₁.regs q = y.regs q) := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp [r_beta], by wram_simp [r_fr], rfl,
      fun q hq h₁ h₂ => by
        have n₁ : q ≠ qPa := RatVec.fin_ne_of_lt hq (by decide)
        have n₂ : q ≠ qPb := RatVec.fin_ne_of_lt hq (by decide)
        have n₃ : q ≠ qBeta := RatVec.fin_ne_of_lt hq (by decide)
        have n₄ : q ≠ qFrontier := RatVec.fin_ne_of_lt hq (by decide)
        wram_simp⟩
  clear hx₁
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 100) (by norm_num)))
      (u := A[J]) (v := B[J]) (f := f) (ℓ := ℓ)
      (by show x₁.regs qBeta = radix w; exact e₃) (by show x₁.regs qFrontier = f; exact e₄)
      (by show VecAt w x₁.mem (x₁.regs qPa) A[J] f; rw [e₁, em₁]; exact hAJ)
      (by show VecAt w x₁.mem (x₁.regs qPb) B[J] f; rw [e₂, em₁]; exact hBJ)
      (hAd _ (List.getElem_mem hlt)) (hBd _ (List.getElem_mem hltB)) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hflag, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag' : y₁.regs qFlag = if A[J] = B[J] then 1 else 0 := hflag
  have o₁ : ∀ q : Fin 100, 87 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have y₁one : y₁.regs one = 1 := by
    rw [o₁ one (by decide), k₁ one (by decide) (by decide) (by decide), r_one]
  have y₁zero : y₁.regs zero = 0 := by
    rw [o₁ zero (by decide), k₁ zero (by decide) (by decide) (by decide), r_zero]
  have y₁j : y₁.regs j = J := by
    rw [o₁ j (by decide), k₁ j (by decide) (by decide) (by decide), hJ]
  have y₁fl : y₁.regs flag = y.regs flag := by
    rw [o₁ flag (by decide), k₁ flag (by decide) (by decide) (by decide)]
  have hk : ∀ q : Fin 100, 87 ≤ q.val → q ≠ s → q ≠ t → q ≠ u → q ≠ flag → q ≠ j →
      y₁.regs q = y₀.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [o₁ q hq, k₁ q hq h₁ h₂, hregs q hq h₁ h₂ h₃ h₄ h₅]
  have hm : ∀ a < f, y₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have hgA : A.getD J 0 = A[J] := List.getD_eq_getElem _ _ hlt
  have hgB : B.getD J 0 = B[J] := List.getD_eq_getElem _ _ hltB
  have hiff : (∀ i < J + 1, A.getD i 0 = B.getD i 0) ↔
      (∀ i < J, A.getD i 0 = B.getD i 0) ∧ A[J] = B[J] := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), by rw [← hgA, ← hgB]; exact h J (by omega)⟩
    · rintro ⟨h₁, h₂⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
      · exact h₁ i h'
      · rw [h', hgA, hgB]; exact h₂
  by_cases hEq : A[J] = B[J]
  · rw [ite_eq_left hEq] at hflag'
    have h10 : (1 : ℕ) ≠ 0 := by omega
    wram_exec [hflag', y₁zero, y₁one, y₁j, h10]
    refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ => by
        wram_simp; exact hk q hq h₁ h₂ h₃ h₄ h₅,
      fun a ha => by wram_simp; exact hm a ha, ?_⟩, by wram_simp⟩
    wram_simp
    rw [y₁fl, hfl]
    by_cases hall : ∀ i < J, A.getD i 0 = B.getD i 0
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, hEq⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · rw [ite_eq_right hEq] at hflag'
    wram_exec [hflag', y₁zero, y₁one, y₁j]
    refine ⟨by unfold innerTime; omega, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ => by
        wram_simp; exact hk q hq h₁ h₂ h₃ h₄ h₅,
      fun a ha => by wram_simp; exact hm a ha, ?_⟩, by wram_simp⟩
    wram_simp
    rw [ite_eq_right fun h => hEq (hiff.1 h).2]

/-- Two lists of equal length are equal exactly when their entries agree. -/
theorem eq_iff_getD {k : ℕ} {A B : List (Fin k → ℚ)} (hlen : A.length = B.length) :
    (∀ i < A.length, A.getD i 0 = B.getD i 0) ↔ A = B := by
  constructor
  · intro h
    apply List.ext_getElem hlen
    intro i h₁ h₂
    have := h i h₁
    rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this
  · rintro rfl i _; rfl

set_option maxHeartbeats 3200000 in
/-- **The equality test on the word RAM.** For lists `A`, `B` of vectors of length `k` at `pa`,
`pb` (`VecListAt`) with entries of at most `ℓ` digits, below the frontier `f`, the program leaves
`flag = 1` exactly when `A = B`; it uses scratch above `f` only. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 100) {k : ℕ} {A B : List (Fin k → ℚ)} {f ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hA : VecListAt w x.mem (x.regs pa) A.get f) (hB : VecListAt w x.mem (x.regs pb) B.get f)
    (hAd : ∀ v ∈ A, ∀ i, ratDigits w (v i) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + VecEqW.alloc ℓ)) :
    ∃ y, ExecWithin w program x y (time k A.length ℓ) ∧ y.regs flag = (if A = B then 1 else 0) ∧
      y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb ∧ y.regs beta = x.regs beta := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hA
  rw [hPB] at hB
  have hA' := hA
  obtain ⟨-, hAn, -, -⟩ := hA'
  have hB' := hB
  obtain ⟨-, hBn, -, -⟩ := hB'
  have c2 : Fits w 2 := by
    show 2 < 2 ^ w
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  unfold program
  by_cases hlen : A.length = B.length
  · have heq : x.mem PA = x.mem PB := by rw [hAn, hBn, hlen]
    wram_exec [hPA, hPB, heq]
    refine WP.name fun y₀ hy₀ => ?_
    have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
    have e_regs : ∀ q : Fin 100, q ≠ one → q ≠ zero → q ≠ two → q ≠ flag → q ≠ na → q ≠ s →
        q ≠ j → y₀.regs q = x.regs q := by
      intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇; subst hy₀; wram_simp
    have e_na : y₀.regs na = A.length := by
      subst hy₀; wram_simp [hAn, hPA]
      rw [hBn, hlen]
    have e_fl : y₀.regs flag = 1 := by subst hy₀; wram_simp
    have e_j : y₀.regs j = 0 := by subst hy₀; wram_simp
    have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
    have e_zero : y₀.regs zero = 0 := by subst hy₀; wram_simp
    have e_two : y₀.regs two = 2 := by subst hy₀; wram_simp
    have E : ∀ q : Fin 100, q.val < 92 → q ≠ flag → y₀.regs q = x.regs q := fun q hq h =>
      e_regs q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) h (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    obtain ⟨y₁, hrun, ⟨k₁, hm₁, hfl₁⟩, -⟩ := ExecWithin.loop_count (index := j) (limit := na)
      (N := A.length) (T := innerTime k ℓ) (body := body) (x := y₀) (EInv y₀ A B f)
      (fun z hz => by
        rw [hz.1 na (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          e_na])
      (body_exec hw y₀ (PA := PA) (PB := PB)
        (by rw [E pa (by decide) (by decide), hPA]) (by rw [E pb (by decide) (by decide), hPB])
        (by rw [em₀]; exact hA) (by rw [em₀]; exact hB) hlen
        (by rw [E beta (by decide) (by decide), hbeta])
        (by rw [E frontier (by decide) (by decide), hf]) e_one e_zero e_two hAd hBd hfit)
      (by rw [e_j]; omega)
      (by
        rw [e_j]
        exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, by
          rw [e_fl, ite_eq_left fun i hi => absurd hi (Nat.not_lt_zero _)]⟩)
    rw [e_j, Nat.sub_zero] at hrun
    refine WP.of_execWithin hrun ⟨by unfold time; omega, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [hfl₁]
      by_cases hall : ∀ i < A.length, A.getD i 0 = B.getD i 0
      · rw [ite_eq_left hall, ite_eq_left ((eq_iff_getD hlen).1 hall)]
      · rw [ite_eq_right hall, ite_eq_right fun h => hall ((eq_iff_getD hlen).2 h)]
    · rw [k₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        E frontier (by decide) (by decide), hf]
    · rw [hm₁ a ha, em₀]
    · rw [k₁ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        E pa (by decide) (by decide)]
    · rw [k₁ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        E pb (by decide) (by decide)]
    · rw [k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        E beta (by decide) (by decide)]
  · have hne : x.mem PA ≠ x.mem PB := by rw [hAn, hBn]; exact hlen
    wram_exec [hPA, hPB, hne]
    refine ⟨by unfold time; omega, by wram_simp; rw [ite_eq_right fun h => hlen (by rw [h])],
      by wram_simp [hf], fun a ha => by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- **The equality test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 100 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k : ℕ} {A B : List (Fin k → ℚ)} {f ℓ : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hf : x.regs (g frontier) = f) (hA : VecListAt w x.mem (x.regs (g pa)) A.get f)
    (hB : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hAd : ∀ v ∈ A, ∀ i, ratDigits w (v i) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + VecEqW.alloc ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k A.length ℓ) ∧
      y.regs (g flag) = (if A = B then 1 else 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g beta) = x.regs (g beta) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hA hB hAd hBd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VecListEqW

/-! ### Looking up a stored answer: `LookupW` -/

namespace LookupW

/-- The largest digit count of the entries of a list of vectors. -/
def vdig (w : ℕ) {k : ℕ} (L : List (Fin k → ℚ)) : ℕ :=
  (L.map fun v => (List.ofFn fun i => ratDigits w (v i)).foldr max 0).foldr max 0

/-- An entry of a list is at most the `foldr max 0` of the list. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The entries of a list of vectors have at most `vdig` digits. -/
theorem le_vdig {w k : ℕ} {L : List (Fin k → ℚ)} {v : Fin k → ℚ} (hv : v ∈ L) (i : Fin k) :
    ratDigits w (v i) ≤ vdig w L := by
  have h₁ : ratDigits w (v i) ≤ (List.ofFn fun i => ratDigits w (v i)).foldr max 0 :=
    le_foldr_max (List.mem_ofFn.2 ⟨i, rfl⟩)
  exact h₁.trans (le_foldr_max (List.mem_map.2 ⟨v, hv, rfl⟩))

/-- The digit bound of the comparison of two lists. -/
abbrev dig2 (w : ℕ) {k : ℕ} (L L' : List (Fin k → ℚ)) : ℕ := max (vdig w L) (vdig w L')

/-- Bank register `VecListEqW.pa`. -/
abbrev ePa : Fin 140 := 87
/-- Bank register `VecListEqW.pb`. -/
abbrev ePb : Fin 140 := 88
/-- Bank register `VecListEqW.beta`. -/
abbrev eBeta : Fin 140 := 89
/-- Bank register `VecListEqW.frontier`. -/
abbrev eFrontier : Fin 140 := 90
/-- Bank register `VecListEqW.flag`. -/
abbrev eFlag : Fin 140 := 91
/-- Input: the stored answers (`AnsChainAt`; preserved). -/
abbrev pans : Fin 140 := 100
/-- Input: the first component `Y` of the key (`VecListAt`; preserved). -/
abbrev pY : Fin 140 := 101
/-- Input: the second component `Y'` of the key (`VecListAt`; preserved). -/
abbrev pY2 : Fin 140 := 102
/-- The radix (preserved). -/
abbrev beta : Fin 140 := 103
/-- The frontier. -/
abbrev frontier : Fin 140 := 104
/-- Output: the optional coset (`OptCosetAt`). -/
abbrev res : Fin 140 := 105
/-- Constant one. -/
abbrev one : Fin 140 := 106
/-- Constant zero. -/
abbrev zero : Fin 140 := 107
/-- Constant two. -/
abbrev two : Fin 140 := 108
/-- Constant three. -/
abbrev three : Fin 140 := 109
/-- The current entry. -/
abbrev p : Fin 140 := 110
/-- The loop flag. -/
abbrev go : Fin 140 := 111
/-- `1` once a match is found. -/
abbrev fd : Fin 140 := 112
/-- The comparison flag. -/
abbrev fl : Fin 140 := 113
/-- Scratch. -/
abbrev t : Fin 140 := 114

/-- **One entry**: compare `Y` with the first component of its key and, if equal, `Y'` with the
second; on a match, its answer is the result and the walk stops; otherwise the next entry. -/
def body : Code .standard 140 := ram[
  t ← *p; ePa ← t; ePb ← pY; eBeta ← beta; eFrontier ← frontier;
  ⟪VecListEqW.program.rename (natBank (by norm_num))⟫;
  fl ← eFlag;
  if fl = one then [ t ← p + one; t ← *t; ePa ← t; ePb ← pY2; eBeta ← beta;
    eFrontier ← frontier; ⟪VecListEqW.program.rename (natBank (by norm_num))⟫; fl ← eFlag ]
  else [ fl ← fl ];
  if fl = one then [ t ← p + two; res ← *t; fd ← one; go ← zero ]
  else [ t ← p + three; p ← *t; if p = zero then [ go ← zero ] else [ go ← go ] ] ]

/-- The walk along the stored answers. -/
def loop : Code .standard 140 := .loop (.eq go one) body

/-- The constants and the start of the walk. -/
def setup : Code .standard 140 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; p ← pans; fd ← #0; go ← #1;
  if p = zero then [ go ← zero ] else [ go ← go ] ]

/-- The record of `none` when no key matches. -/
def finish : Code .standard 140 := ram[
  if fd = zero then [ res ← frontier; *res ← zero; t ← res + two; frontier ← t ]
  else [ fd ← fd ] ]

/-- **The lookup** of the key `(Y, Y')` in the stored answers, by first match. -/
def program : Code .standard 140 := ram[ t ← #0; ⟪setup⟫; ⟪loop⟫; ⟪finish⟫ ]

/-- The instruction bound (and scratch) of one entry. -/
def entryTime (w : ℕ) (Y : List (Vec n)) (Y' : List (Vec n'))
    (e : (List (Vec n) × List (Vec n')) × Ans n n') : ℕ :=
  VecListEqW.time n e.1.1.length (dig2 w e.1.1 Y) +
    ShellW.VecEqW.alloc (dig2 w e.1.1 Y) +
    VecListEqW.time n' e.1.2.length (dig2 w e.1.2 Y') +
    ShellW.VecEqW.alloc (dig2 w e.1.2 Y') + 40

/-- The instruction bound of the walk from an entry on. -/
def loopTime (w : ℕ) (Y : List (Vec n)) (Y' : List (Vec n')) : Step5CoAnswers n n' → ℕ
  | [] => 2
  | e :: es => entryTime w Y Y' e + 2 + (if e.1 = (Y, Y') then 2 else loopTime w Y Y' es)

/-- The instruction bound of the lookup. -/
def time (w : ℕ) (Y : List (Vec n)) (Y' : List (Vec n')) (ans : Step5CoAnswers n n') : ℕ :=
  loopTime w Y Y' ans + 30

/-- The outcome of one entry: on a match, the result and the stop; otherwise the next entry. -/
def Out (w : ℕ) (Y : List (Vec n)) (Y' : List (Vec n'))
    (e : (List (Vec n) × List (Vec n')) × Ans n n') (es : Step5CoAnswers n n') (f : ℕ)
    (y z : Data 140) : Prop :=
  if e.1 = (Y, Y') then z.regs fd = 1 ∧ z.regs go = 0 ∧ OptCosetAt w z.mem (z.regs res) e.2 f
  else z.regs fd = y.regs fd ∧ Step5CoW.AnsChainAt w z.mem (z.regs p) es f ∧
    z.regs go = (if z.regs p = 0 then 0 else y.regs go)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **One entry on the word RAM.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 140) {Y : List (Vec n)} {Y' : List (Vec n')}
    {e : (List (Vec n) × List (Vec n')) × Ans n n'} {es : Step5CoAnswers n n'} {f : ℕ}
    (hbeta : y.regs beta = radix w) (hf : y.regs frontier = f) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (htwo : y.regs two = 2) (hthree : y.regs three = 3)
    (hY : VecListAt w y.mem (y.regs pY) Y.get f) (hY' : VecListAt w y.mem (y.regs pY2) Y'.get f)
    (hch : Step5CoW.AnsChainAt w y.mem (y.regs p) (e :: es) f)
    (hfit : Fits w (f + entryTime w Y Y' e)) :
    ∃ z, ExecWithin w body y z (entryTime w Y Y' e) ∧ (∀ a < f, z.mem a = y.mem a) ∧
      z.regs frontier = f ∧
      (∀ q : Fin 140, 100 ≤ q.val → q ≠ p → q ≠ go → q ≠ fd → q ≠ fl → q ≠ t → q ≠ res →
        z.regs q = y.regs q) ∧ Out w Y Y' e es f y z := by
  obtain ⟨P, hP⟩ : ∃ q, y.regs p = q := ⟨_, rfl⟩
  rw [hP] at hch
  obtain ⟨hP0, hPf, hK1, hK2, hA, hrest⟩ := hch
  obtain ⟨PY, hPY⟩ : ∃ q, y.regs pY = q := ⟨_, rfl⟩
  obtain ⟨PY2, hPY2⟩ : ∃ q, y.regs pY2 = q := ⟨_, rfl⟩
  rw [hPY] at hY
  rw [hPY2] at hY'
  have hET : entryTime w Y Y' e = VecListEqW.time n e.1.1.length (dig2 w e.1.1 Y) +
      ShellW.VecEqW.alloc (dig2 w e.1.1 Y) + VecListEqW.time n' e.1.2.length (dig2 w e.1.2 Y') +
      ShellW.VecEqW.alloc (dig2 w e.1.2 Y') + 40 := rfl
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  unfold body
  wram_exec [hP, hPY, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs ePa = y.mem P := by subst hx₁; wram_simp
  have a₂ : x₁.regs ePb = PY := by subst hx₁; wram_simp
  have a₃ : x₁.regs eBeta = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs eFrontier = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 140, 100 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ ePa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ ePb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ eBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ eFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  clear hx₁
  wram_call (VecListEqW.exec hw (x₁.comap (natBank (k := 100) (n := 140) (by norm_num)))
      (A := e.1.1) (B := Y) (f := f) (ℓ := dig2 w e.1.1 Y)
      (by show x₁.regs eBeta = radix w; exact a₃) (by show x₁.regs eFrontier = f; exact a₄)
      (by show VecListAt w x₁.mem (x₁.regs ePa) e.1.1.get f; rw [a₁, em₁]; exact hK1)
      (by show VecListAt w x₁.mem (x₁.regs ePb) Y.get f; rw [a₂, em₁]; exact hY)
      (fun v hv i => (le_vdig hv i).trans (le_max_left _ _))
      (fun v hv i => (le_vdig hv i).trans (le_max_right _ _)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, -, hm₁, -, -, -⟩, hout₁⟩
  have hfl₁' : y₁.regs eFlag = if e.1.1 = Y then 1 else 0 := hfl₁
  have o₁ : ∀ q : Fin 140, 100 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have Y₁ : ∀ q : Fin 140, 100 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h =>
    (o₁ q hq).trans (g₁ q hq h)
  have mm₁ : ∀ a < f, y₁.mem a = y.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [Y₁ one (by decide) (by decide), hone]
  have y₁zero : y₁.regs zero = 0 := by rw [Y₁ zero (by decide) (by decide), hzero]
  have y₁two : y₁.regs two = 2 := by rw [Y₁ two (by decide) (by decide), htwo]
  have y₁three : y₁.regs three = 3 := by rw [Y₁ three (by decide) (by decide), hthree]
  have y₁p : y₁.regs p = P := by rw [Y₁ p (by decide) (by decide), hP]
  have y₁pY2 : y₁.regs pY2 = PY2 := by rw [Y₁ pY2 (by decide) (by decide), hPY2]
  have y₁beta : y₁.regs beta = radix w := by rw [Y₁ beta (by decide) (by decide), hbeta]
  have y₁fr : y₁.regs frontier = f := by rw [Y₁ frontier (by decide) (by decide), hf]
  have y₁m1 : y₁.mem (P + 1) = y.mem (P + 1) := mm₁ _ (by omega)
  have y₁m2 : y₁.mem (P + 2) = y.mem (P + 2) := mm₁ _ (by omega)
  have y₁m3 : y₁.mem (P + 3) = y.mem (P + 3) := mm₁ _ (by omega)
  have hrest₁ : Step5CoW.AnsChainAt w y₁.mem (y.mem (P + 3)) es f :=
    Step5CoW.AnsChainAt.mono_mem mm₁ hrest
  have hA₁ : OptCosetAt w y₁.mem (y.mem (P + 2)) e.2 f := OptCosetAt.mono_mem hA mm₁
  by_cases h1 : e.1.1 = Y
  · rw [ite_eq_left h1] at hfl₁'
    wram_exec [hfl₁', y₁one, y₁p, y₁pY2, y₁beta, y₁fr, y₁m1]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have b₁ : x₂.regs ePa = y.mem (P + 1) := by subst hx₂; wram_simp
    have b₂ : x₂.regs ePb = PY2 := by subst hx₂; wram_simp
    have b₃ : x₂.regs eBeta = radix w := by subst hx₂; wram_simp
    have b₄ : x₂.regs eFrontier = f := by subst hx₂; wram_simp
    have g₂ : ∀ q : Fin 140, 100 ≤ q.val → q ≠ t → q ≠ fl → x₂.regs q = y₁.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ ePa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ ePb := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ eBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ eFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    clear hx₂
    wram_call (VecListEqW.exec hw (x₂.comap (natBank (k := 100) (n := 140) (by norm_num)))
        (A := e.1.2) (B := Y') (f := f) (ℓ := dig2 w e.1.2 Y')
        (by show x₂.regs eBeta = radix w; exact b₃) (by show x₂.regs eFrontier = f; exact b₄)
        (by show VecListAt w x₂.mem (x₂.regs ePa) e.1.2.get f
            rw [b₁, em₂]; exact hK2.mono_mem mm₁)
        (by show VecListAt w x₂.mem (x₂.regs ePb) Y'.get f
            rw [b₂, em₂]; exact hY'.mono_mem mm₁)
        (fun v hv i => (le_vdig hv i).trans (le_max_left _ _))
        (fun v hv i => (le_vdig hv i).trans (le_max_right _ _)) (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, -, hm₂, -, -, -⟩, hout₂⟩
    have hfl₂' : y₂.regs eFlag = if e.1.2 = Y' then 1 else 0 := hfl₂
    have o₂ : ∀ q : Fin 140, 100 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
      hout₂ q (natBank_ne _ hq)
    have Y₂ : ∀ q : Fin 140, 100 ≤ q.val → q ≠ t → q ≠ fl → y₂.regs q = y.regs q :=
      fun q hq h₁ h₂ => by rw [o₂ q hq, g₂ q hq h₁ h₂, Y₁ q hq h₁]
    have mm₂ : ∀ a < f, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₂, mm₁ a ha]
    have y₂one : y₂.regs one = 1 := by rw [Y₂ one (by decide) (by decide) (by decide), hone]
    have y₂zero : y₂.regs zero = 0 := by
      rw [Y₂ zero (by decide) (by decide) (by decide), hzero]
    have y₂two : y₂.regs two = 2 := by rw [Y₂ two (by decide) (by decide) (by decide), htwo]
    have y₂three : y₂.regs three = 3 := by
      rw [Y₂ three (by decide) (by decide) (by decide), hthree]
    have y₂p : y₂.regs p = P := by rw [Y₂ p (by decide) (by decide) (by decide), hP]
    have y₂fr : y₂.regs frontier = f := by
      rw [Y₂ frontier (by decide) (by decide) (by decide), hf]
    have y₂m2 : y₂.mem (P + 2) = y.mem (P + 2) := mm₂ _ (by omega)
    have y₂m3 : y₂.mem (P + 3) = y.mem (P + 3) := mm₂ _ (by omega)
    by_cases h2 : e.1.2 = Y'
    · rw [ite_eq_left h2] at hfl₂'
      have hkey : e.1 = (Y, Y') := Prod.ext h1 h2
      wram_exec [hfl₂', y₂one, y₂zero, y₂two, y₂p, y₂m2]
      and_intros
      all_goals try (first | omega | (intro a ha; wram_simp; exact mm₂ a ha) |
        (wram_simp; exact y₂fr) |
        (intro q hq a₁ a₂ a₃ a₄ a₅ a₆; wram_simp; exact Y₂ q hq a₅ a₄))
      unfold Out
      rw [ite_eq_left hkey]
      refine ⟨by wram_simp, by wram_simp, ?_⟩
      wram_simp
      exact OptCosetAt.mono_mem hA mm₂
    · rw [ite_eq_right h2] at hfl₂'
      have hkey : ¬ e.1 = (Y, Y') := fun h => h2 (by rw [h])
      have h01 : (0 : ℕ) ≠ 1 := by omega
      by_cases hp0 : y.mem (P + 3) = 0
      · wram_exec [hfl₂', y₂one, y₂zero, y₂three, y₂p, y₂m3, hp0, h01]
        and_intros
        all_goals try (first | omega | (intro a ha; wram_simp; exact mm₂ a ha) |
          (wram_simp; exact y₂fr) |
          (intro q hq a₁ a₂ a₃ a₄ a₅ a₆; wram_simp; exact Y₂ q hq a₅ a₄))
        unfold Out
        rw [ite_eq_right hkey]
        refine ⟨by wram_simp; rw [Y₂ fd (by decide) (by decide) (by decide)], ?_, ?_⟩
        · wram_simp
          rw [← hp0]
          exact Step5CoW.AnsChainAt.mono_mem mm₂ hrest
        · wram_simp
      · wram_exec [hfl₂', y₂one, y₂zero, y₂three, y₂p, y₂m3, hp0, h01]
        and_intros
        all_goals try (first | omega | (intro a ha; wram_simp; exact mm₂ a ha) |
          (wram_simp; exact y₂fr) |
          (intro q hq a₁ a₂ a₃ a₄ a₅ a₆; wram_simp; exact Y₂ q hq a₅ a₄))
        unfold Out
        rw [ite_eq_right hkey]
        refine ⟨by wram_simp; rw [Y₂ fd (by decide) (by decide) (by decide)], ?_, ?_⟩
        · wram_simp
          exact Step5CoW.AnsChainAt.mono_mem mm₂ hrest
        · wram_simp
          rw [ite_eq_right hp0, Y₂ go (by decide) (by decide) (by decide)]
  · rw [ite_eq_right h1] at hfl₁'
    have hkey : ¬ e.1 = (Y, Y') := fun h => h1 (by rw [h])
    have h01 : (0 : ℕ) ≠ 1 := by omega
    by_cases hp0 : y.mem (P + 3) = 0
    · wram_exec [hfl₁', y₁one, y₁zero, y₁three, y₁p, y₁m3, hp0, h01]
      and_intros
      all_goals try (first | omega | (intro a ha; wram_simp; exact mm₁ a ha) |
        (wram_simp; exact y₁fr) |
        (intro q hq a₁ a₂ a₃ a₄ a₅ a₆; wram_simp; exact Y₁ q hq a₅))
      unfold Out
      rw [ite_eq_right hkey]
      refine ⟨by wram_simp; rw [Y₁ fd (by decide) (by decide)], ?_, ?_⟩
      · wram_simp
        rw [← hp0]
        exact hrest₁
      · wram_simp
    · wram_exec [hfl₁', y₁one, y₁zero, y₁three, y₁p, y₁m3, hp0, h01]
      and_intros
      all_goals try (first | omega | (intro a ha; wram_simp; exact mm₁ a ha) |
        (wram_simp; exact y₁fr) |
        (intro q hq a₁ a₂ a₃ a₄ a₅ a₆; wram_simp; exact Y₁ q hq a₅))
      unfold Out
      rw [ite_eq_right hkey]
      refine ⟨by wram_simp; rw [Y₁ fd (by decide) (by decide)], ?_, ?_⟩
      · wram_simp
        exact hrest₁
      · wram_simp
        rw [ite_eq_right hp0, Y₁ go (by decide) (by decide)]

/-- The lookup at an entry with a matching key. -/
theorem lookup_cons_of_eq {Y : List (Vec n)} {Y' : List (Vec n')}
    {e : (List (Vec n) × List (Vec n')) × Ans n n'} {es : Step5CoAnswers n n'}
    (h : e.1 = (Y, Y')) : (e :: es).lookup (Y, Y') = some e.2 := by
  obtain ⟨⟨K, K'⟩, a⟩ := e
  simp only at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simp [List.lookup]

/-- The lookup at an entry with another key. -/
theorem lookup_cons_of_ne {Y : List (Vec n)} {Y' : List (Vec n')}
    {e : (List (Vec n) × List (Vec n')) × Ans n n'} {es : Step5CoAnswers n n'}
    (h : ¬ e.1 = (Y, Y')) : (e :: es).lookup (Y, Y') = es.lookup (Y, Y') := by
  obtain ⟨⟨K, K'⟩, a⟩ := e
  simp only at h
  have h' : ((Y, Y') == (K, K')) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h'' => h h''.symm
  simp only [List.lookup, h']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The walk on the word RAM**: from an entry on, the first entry with the key `(Y, Y')`. -/
theorem loop_exec {w : ℕ} (hw : 2 ≤ w) {Y : List (Vec n)} {Y' : List (Vec n')} :
    ∀ (rest : Step5CoAnswers n n') (y : Data 140) (f : ℕ),
      y.regs beta = radix w → y.regs frontier = f → y.regs one = 1 → y.regs zero = 0 →
      y.regs two = 2 → y.regs three = 3 →
      VecListAt w y.mem (y.regs pY) Y.get f → VecListAt w y.mem (y.regs pY2) Y'.get f →
      Step5CoW.AnsChainAt w y.mem (y.regs p) rest f →
      y.regs go = (if y.regs p = 0 then 0 else 1) → y.regs fd = 0 →
      Fits w (f + loopTime w Y Y' rest) →
      ∃ z, ExecWithin w loop y z (loopTime w Y Y' rest) ∧ (∀ a < f, z.mem a = y.mem a) ∧
        z.regs frontier = f ∧
        (∀ q : Fin 140, 100 ≤ q.val → q ≠ p → q ≠ go → q ≠ fd → q ≠ fl → q ≠ t → q ≠ res →
          z.regs q = y.regs q) ∧
        (match rest.lookup (Y, Y') with
          | some a => z.regs fd = 1 ∧ OptCosetAt w z.mem (z.regs res) a f
          | none => z.regs fd = 0) := by
  intro rest
  induction rest with
  | nil =>
    intro y f hbeta hf hone hzero htwo hthree hY hY' hch hgo hfd hfit
    have hp : y.regs p = 0 := hch
    have hstop : ¬ (Cond.eq (go : Fin 140) one).Holds y := by
      rw [Cond.holds_eq, hgo, hp, ite_eq_left rfl, hone]; omega
    refine ⟨y, ExecWithin.loop_exit hstop, fun a _ => rfl, hf, fun q _ _ _ _ _ _ _ => rfl, ?_⟩
    simp only [List.lookup]
    exact hfd
  | cons e es ih =>
    intro y f hbeta hf hone hzero htwo hthree hY hY' hch hgo hfd hfit
    have hp0 : 0 < y.regs p := hch.1
    have hgo' : (Cond.eq (go : Fin 140) one).Holds y := by
      rw [Cond.holds_eq, hgo, ite_eq_right (by omega), hone]
    have hLT : loopTime w Y Y' (e :: es) =
        entryTime w Y Y' e + 2 + (if e.1 = (Y, Y') then 2 else loopTime w Y Y' es) := rfl
    obtain ⟨z₁, hz₁, hm₁, hf₁, hr₁, hout⟩ := body_exec hw y (Y := Y) (Y' := Y') (e := e)
      (es := es) (f := f) hbeta hf hone hzero htwo hthree hY hY' hch
      (hfit.of_le (by rw [hLT]; omega))
    have R₁ : ∀ q : Fin 140, 100 ≤ q.val → q ≠ p → q ≠ go → q ≠ fd → q ≠ fl → q ≠ t →
        q ≠ res → z₁.regs q = y.regs q := hr₁
    unfold Out at hout
    by_cases hkey : e.1 = (Y, Y')
    · rw [ite_eq_left hkey] at hout hLT
      obtain ⟨hfd₁, hgo₁, hres₁⟩ := hout
      have hstop : ¬ (Cond.eq (go : Fin 140) one).Holds z₁ := by
        rw [Cond.holds_eq, hgo₁, R₁ one (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hone]; omega
      refine ⟨z₁, (ExecWithin.loop_iter hgo' hz₁ (ExecWithin.loop_exit hstop)).mono
        (by rw [hLT]), hm₁, hf₁, R₁, ?_⟩
      rw [lookup_cons_of_eq hkey]
      exact ⟨hfd₁, hres₁⟩
    · rw [ite_eq_right hkey] at hout hLT
      obtain ⟨hfd₁, hch₁, hgo₁⟩ := hout
      have g1 : y.regs go = 1 := by rw [hgo, ite_eq_right (by omega)]
      rw [g1] at hgo₁
      obtain ⟨z, hz, hm, hfz, hrz, hres⟩ := ih z₁ f
        (by rw [R₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hbeta]) hf₁
        (by rw [R₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hone])
        (by rw [R₁ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hzero])
        (by rw [R₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), htwo])
        (by rw [R₁ three (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), hthree])
        (by rw [R₁ pY (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hY.mono_mem hm₁)
        (by rw [R₁ pY2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]; exact hY'.mono_mem hm₁)
        hch₁ hgo₁ (by rw [hfd₁, hfd]) (hfit.of_le (by rw [hLT]; omega))
      refine ⟨z, (ExecWithin.loop_iter hgo' hz₁ hz).mono (by rw [hLT]; omega),
        fun a ha => by rw [hm a ha, hm₁ a ha], hfz,
        fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => by rw [hrz q hq a₁ a₂ a₃ a₄ a₅ a₆, R₁ q hq a₁ a₂ a₃ a₄ a₅ a₆],
        ?_⟩
      rw [lookup_cons_of_ne hkey]
      exact hres

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The lookup on the word RAM**: for the stored answers `ans` at `pans` (`AnsChainAt`) and the
key `(Y, Y')` at `pY`, `pY2` (`VecListAt`), below the frontier `f`, the program leaves
`step5CoSolver ans Y Y'` (`OptCosetAt`, address in `res`): the answer of the first entry with the
key `(Y, Y')`, or a fresh record of `none`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {Y : List (Vec n)} {Y' : List (Vec n')}
    {ans : Step5CoAnswers n n'} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hf : x.regs frontier = f) (hY : VecListAt w x.mem (x.regs pY) Y.get f)
    (hY' : VecListAt w x.mem (x.regs pY2) Y'.get f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs pans) ans f)
    (hfit : Fits w (f + time w Y Y' ans)) :
    ∃ y, ExecWithin w program x y (time w Y Y' ans) ∧
      OptCosetAt w y.mem (y.regs res) (step5CoSolver ans Y Y') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pans = x.regs pans ∧ y.regs pY = x.regs pY ∧ y.regs pY2 = x.regs pY2 ∧
      y.regs beta = x.regs beta := by
  have hT : time w Y Y' ans = loopTime w Y Y' ans + 30 := rfl
  have c3 : Fits w 3 := hfit.of_le (by omega)
  have c0 : Fits w 0 := hfit.of_le (by omega)
  obtain ⟨PA, hPA⟩ : ∃ q, x.regs pans = q := ⟨_, rfl⟩
  rw [hPA] at hans
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ q : Fin 140, q ≠ t → x₁.regs q = x.regs q := by
    intro q h; subst hx₁; wram_simp
  have x₁pans : x₁.regs pans = PA := by rw [k₁ pans (by decide), hPA]
  clear hx₁
  -- the setup
  obtain ⟨y₀, hy₀, e_one, e_zero, e_two, e_three, e_p, e_fd, e_go, e_mem, e_regs⟩ :
      ∃ y₀, ExecWithin w setup x₁ y₀ 10 ∧ y₀.regs one = 1 ∧ y₀.regs zero = 0 ∧
        y₀.regs two = 2 ∧ y₀.regs three = 3 ∧ y₀.regs p = PA ∧ y₀.regs fd = 0 ∧
        y₀.regs go = (if PA = 0 then 0 else 1) ∧ y₀.mem = x₁.mem ∧
        ∀ q : Fin 140, q ≠ one → q ≠ zero → q ≠ two → q ≠ three → q ≠ p → q ≠ fd → q ≠ go →
          y₀.regs q = x₁.regs q := by
    unfold setup
    by_cases hPA0 : PA = 0
    · wram_exec [x₁pans, hPA0]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [x₁pans]; omega,
        by wram_simp, by wram_simp [hPA0], rfl, fun q a₁ a₂ a₃ a₄ a₅ a₆ a₇ => by wram_simp⟩
    · wram_exec [x₁pans, hPA0]
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [x₁pans],
        by wram_simp, by wram_simp [hPA0], rfl, fun q a₁ a₂ a₃ a₄ a₅ a₆ a₇ => by wram_simp⟩
  have E : ∀ q : Fin 140, 100 ≤ q.val → q.val < 106 → y₀.regs q = x.regs q := fun q h₁ h₂ => by
    rw [e_regs q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), k₁ q (Fin.ne_of_val_ne (by simp; omega))]
  have e_mem' : y₀.mem = x.mem := by rw [e_mem, em₁]
  refine WP.of_execWithin hy₀ ?_
  wram_exec
  -- the walk
  obtain ⟨z, hz, hzm, hzf, hzr, hzres⟩ := loop_exec hw ans y₀ f
    (by rw [E beta (by decide) (by decide), hbeta]) (by rw [E frontier (by decide) (by decide), hf])
    e_one e_zero e_two e_three
    (by rw [E pY (by decide) (by decide), e_mem']; exact hY)
    (by rw [E pY2 (by decide) (by decide), e_mem']; exact hY')
    (by rw [e_p, e_mem']; exact hans) (by rw [e_p, e_go]) e_fd (hfit.of_le (by omega))
  have Z : ∀ q : Fin 140, 100 ≤ q.val → q.val < 105 → z.regs q = x.regs q := fun q h₁ h₂ => by
    rw [hzr q h₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), E q h₁ (by omega)]
  have z_zero : z.regs zero = 0 := by
    rw [hzr zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_zero]
  have z_two : z.regs two = 2 := by
    rw [hzr two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e_two]
  have mz : ∀ a < f, z.mem a = x.mem a := fun a ha => by rw [hzm a ha, e_mem']
  refine WP.of_execWithin hz ?_
  unfold finish
  unfold step5CoSolver
  cases hl : ans.lookup (Y, Y') with
  | none =>
    rw [hl] at hzres
    simp only at hzres
    have c2 : Fits w (f + 2) := hfit.of_le (by omega)
    wram_exec [hzres, z_zero, z_two, hzf]
    and_intros
    all_goals try (first
      | omega
      | (intro a ha; wram_simp; exact mz a ha)
      | (wram_simp; exact Z pans (by decide) (by decide))
      | (wram_simp; exact Z pY (by decide) (by decide))
      | (wram_simp; exact Z pY2 (by decide) (by decide))
      | (wram_simp; exact Z beta (by decide) (by decide))
      | (wram_simp; omega))
    wram_simp
  | some a =>
    rw [hl] at hzres
    simp only at hzres
    obtain ⟨hfd1, hres⟩ := hzres
    have h10 : (1 : ℕ) ≠ 0 := by omega
    wram_exec [hfd1, z_zero, h10]
    and_intros
    all_goals try (first
      | omega
      | (intro a ha; wram_simp; exact mz a ha)
      | (wram_simp; exact Z pans (by decide) (by decide))
      | (wram_simp; exact Z pY (by decide) (by decide))
      | (wram_simp; exact Z pY2 (by decide) (by decide))
      | (wram_simp; exact Z beta (by decide) (by decide))
      | (wram_simp; omega))
    wram_simp; rw [hzf]; exact hres

/-- **The lookup on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 140 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {Y : List (Vec n)} {Y' : List (Vec n')} {ans : Step5CoAnswers n n'} {f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hY : VecListAt w x.mem (x.regs (g pY)) Y.get f)
    (hY' : VecListAt w x.mem (x.regs (g pY2)) Y'.get f)
    (hans : Step5CoW.AnsChainAt w x.mem (x.regs (g pans)) ans f)
    (hfit : Fits w (f + time w Y Y' ans)) :
    ∃ y, ExecWithin w (program.rename g) x y (time w Y Y' ans) ∧
      OptCosetAt w y.mem (y.regs (g res)) (step5CoSolver ans Y Y') (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pans) = x.regs (g pans) ∧ y.regs (g pY) = x.regs (g pY) ∧
      y.regs (g pY2) = x.regs (g pY2) ∧ y.regs (g beta) = x.regs (g beta) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hY hY' hans hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end LookupW

end Step5TuplesW

end SingleExponentialLIP.WordRAM
