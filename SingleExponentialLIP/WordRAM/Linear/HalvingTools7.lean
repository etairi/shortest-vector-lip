import SingleExponentialLIP.WordRAM.Linear.HalvingTools6

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 7: `stabF` for equality tests

Two more instances of the encoded orbit search of `WordRAM/Linear/HalvingTools4.lean` used by
`Algorithm/BalancedSplitF.lean` (Lemma 16 of the paper, *A balanced subspace with a small orbit*):

* `stabF M gens vecAct (fun a b => decide (a = b)) vs₀` (the kernel of the action on a basis of `T`,
  `terminalF`);
* `stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀` (the setwise stabilizer `P_s` of the
  symbols `Ω₁`, `halvingStepF`).

No numbered statement of the paper is proved here.

## Representations

* Lists of vectors are the points `vecRep d gens O` of `WordRAM/Linear/HalvingTools6.lean`.
* `finsetRep M gens sym O`: a set `s ⊆ Fin M` at `p` is the record `[set, perms]`: the address of
  `s` (`FinsetAt`) and of the images `gens.map sym` of the generators (`PermListAt`), with `s` in the
  invariant set `O`.

## Programs

* `VecListEqW` (98 registers; `ShellW.VecEqW`): the flag of `A = B` for two lists of vectors (the
  lengths, then the vectors pairwise); `time n d ℓ = n (VecEqW.time d ℓ + 18) + 20`, no cells kept.
* `VecEqEncW` (107 registers; `VecListEqW`): the test on `vecRep` points; `vecEqCode` is the
  `EqvCode`.
* `StabVecEqW` (`sb C + 21` registers): the initial record, then `StabFW` with the reference codes;
  `(stabF M gens vecAct (fun a b => decide (a = b)) vs₀).1` and `.2`, with `program_eq_ref` (`rfl`).
* `FinsetEncW` (25 registers; `FinsetActW`): the encoded action `encAct gens (finsetAct sym) σ s`
  through the permutation `sym gens[σ 0]` read from the record; `finsetCode` is the `ActCode`.
* `FinsetEqEncW` (23 registers; `FinsetEqW`): the test on `finsetRep` points; `finsetEqCode` is the
  `EqvCode`.
* `StabFinsetW` (`sb C + 21` registers): `(stabF M gens (finsetAct sym) (fun a b => decide (a = b))
  s₀).1` and `.2`, with `program_eq_ref` (`rfl`), under the hypothesis of `stabF_spec`
  (`actSpec_finset`): `sym` multiplicative on `⟨gens⟩`.
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF Algorithm.PairStabilizer
open PairStabW TupleTransporterW
open scoped Matrix

/-! ### Level F: equality of lists through their entries -/

section ListEq

variable {α : Type*}

/-- One more index of agreement. -/
theorem forall_getElem?_succ_iff {A B : List α} {j : ℕ} (hA : j < A.length) (hB : j < B.length) :
    (∀ k < j + 1, A[k]? = B[k]?) ↔ (∀ k < j, A[k]? = B[k]?) ∧ A.get ⟨j, hA⟩ = B.get ⟨j, hB⟩ := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  constructor
  · intro h
    refine ⟨fun k hk => h k (by omega), ?_⟩
    have := h j (by omega)
    rw [List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hB] at this
    exact Option.some_injective _ this
  · rintro ⟨h, h'⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact h k hk'
    · rw [List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hB, h']

/-- Lists of the same length are equal iff they agree at every index below the length. -/
theorem eq_iff_forall_getElem? {A B : List α} (h : A.length = B.length) :
    (∀ k < A.length, A[k]? = B[k]?) ↔ A = B := by
  constructor
  · intro hk
    apply List.ext_getElem?
    intro k
    by_cases hk' : k < A.length
    · exact hk k hk'
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro rfl _ _
    rfl

end ListEq

/-! ### Equality of two lists of vectors -/

namespace VecListEqW

/-- `VecEqW.pa` in the bank. -/
abbrev vPa : Fin 98 := 77
/-- `VecEqW.pb` in the bank. -/
abbrev vPb : Fin 98 := 78
/-- `VecEqW.beta` in the bank. -/
abbrev vBeta : Fin 98 := 79
/-- `VecEqW.frontier` in the bank. -/
abbrev vFr : Fin 98 := 80
/-- `VecEqW.flag` in the bank. -/
abbrev vFlag : Fin 98 := 81
/-- Input: the first list (`VecListAt`; preserved). -/
abbrev pa : Fin 98 := 87
/-- Input: the second list (`VecListAt`; preserved). -/
abbrev pb : Fin 98 := 88
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 98 := 89
/-- The first free address (unchanged). -/
abbrev frontier : Fin 98 := 90
/-- Output: `1` if the lists are equal and `0` otherwise. -/
abbrev flag : Fin 98 := 91
/-- The constant `1`. -/
abbrev one : Fin 98 := 92
/-- The constant `0`. -/
abbrev zero : Fin 98 := 93
/-- The constant `2`. -/
abbrev two : Fin 98 := 94
/-- The length of the first list. -/
abbrev n : Fin 98 := 95
/-- The index of the pair. -/
abbrev i : Fin 98 := 96
/-- Scratch. -/
abbrev t : Fin 98 := 97

/-- Pair `i`: compare `A[i]` and `B[i]` (`VecEqW`), clearing the flag if they differ. -/
def body : Code .standard 98 := ram[
  t ← pa + two; t ← t + i; t ← *t; vPa ← t;
  t ← pb + two; t ← t + i; t ← *t; vPb ← t;
  vBeta ← beta; vFr ← frontier;
  ⟪ShellW.VecEqW.program.rename (natBank (by norm_num))⟫;
  t ← vFlag;
  if t = one then [ t ← t ] else [ flag ← zero ];
  i ← i + one ]

/-- The loop over the pairs. -/
def loop : Code .standard 98 := .loop (.lt i n) body

/-- **Equality of two lists of vectors**: the lengths, then the vectors pairwise. -/
def program : Code .standard 98 := ram[
  one ← #1; zero ← #0; two ← #2; flag ← #1; n ← *pa; t ← *pb;
  if n = t then [ i ← #0; ⟪loop⟫ ] else [ flag ← zero ] ]

/-- The instruction bound of one pair, for vectors of length `d` with entries of at most `ℓ`
digits. -/
def bodyTime (d ℓ : ℕ) : ℕ := ShellW.VecEqW.time d ℓ + 16

/-- The instruction bound, for a first list of `n` vectors. -/
def time (n d ℓ : ℕ) : ℕ := n * (bodyTime d ℓ + 2) + 20

/-- The scratch cells used at the frontier (released). -/
def alloc (ℓ : ℕ) : ℕ := ShellW.VecEqW.alloc ℓ

/-- The invariant of the loop after `j` pairs. -/
def Inv (w : ℕ) (x : Data 98) {d : ℕ} (A B : List (Vec d)) (f j : ℕ) (y : Data 98) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs beta = radix w ∧
    y.regs frontier = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧
    y.regs n = A.length ∧ y.regs flag = (if ∀ k < j, A[k]? = B[k]? then 1 else 0) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- **One pair** of the comparison. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data 98) {d : ℕ} {A B : List (Vec d)} {f ℓ : ℕ}
    (hA : VecListAt w x.mem (x.regs pa) A.get f) (hB : VecListAt w x.mem (x.regs pb) B.get f)
    (hlen : A.length = B.length)
    (hAd : ∀ v ∈ A, ∀ j, ratDigits w (v j) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) (y : Data 98)
    (hy : Inv w x A B f (y.regs i) y) (hlt : y.regs i < A.length) :
    ∃ z, ExecWithin w body y z (bodyTime d ℓ) ∧ Inv w x A B f (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  rw [show bodyTime d ℓ = ShellW.VecEqW.time d ℓ + 16 from rfl]
  obtain ⟨g_pa, g_pb, g_beta, g_fr, g_one, g_zero, g_two, g_n, g_flag, hmem⟩ := hy
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hA g_pa
  rw [hpB] at hB g_pb
  have hjB : j < B.length := hlen ▸ hlt
  obtain ⟨hA₁, -, -, hA₄⟩ := hA
  obtain ⟨hB₁, -, -, hB₄⟩ := hB
  have hu : VecAt w y.mem (x.mem (pA + 2 + j)) (A.get ⟨j, hlt⟩) f :=
    (hA₄ ⟨j, hlt⟩).mono_mem hmem
  have hv : VecAt w y.mem (x.mem (pB + 2 + j)) (B.get ⟨j, hjB⟩) f :=
    (hB₄ ⟨j, hjB⟩).mono_mem hmem
  have hra : y.mem (pA + 2 + j) = x.mem (pA + 2 + j) := hmem _ (by omega)
  have hrb : y.mem (pB + 2 + j) = x.mem (pB + 2 + j) := hmem _ (by omega)
  have hal : alloc ℓ = ShellW.VecEqW.alloc ℓ := rfl
  have f1 : Fits w 1 := fits_one (by omega)
  have fa : Fits w (pA + 2) := hfit.of_le (by omega)
  have fa' : Fits w (pA + 2 + j) := hfit.of_le (by omega)
  have fb : Fits w (pB + 2) := hfit.of_le (by omega)
  have fb' : Fits w (pB + 2 + j) := hfit.of_le (by omega)
  have fj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_two, hj, hra, g_pb, hrb, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs vPa = x.mem (pA + 2 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs vPb = x.mem (pB + 2 + j) := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 98, 87 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ vPa := RatVec.fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ vPb := RatVec.fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ vBeta := RatVec.fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ vFr := RatVec.fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (ShellW.VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 98) (by norm_num)))
    (u := A.get ⟨j, hlt⟩) (v := B.get ⟨j, hjB⟩) (f := f) (ℓ := ℓ)
    (by show x₁.regs vBeta = radix w; subst hx₁; wram_simp [g_beta])
    (by show x₁.regs vFr = f; subst hx₁; wram_simp [g_fr])
    (by show VecAt w x₁.mem (x₁.regs vPa) _ f; rw [e₁, em₁]; exact hu)
    (by show VecAt w x₁.mem (x₁.regs vPb) _ f; rw [e₂, em₁]; exact hv)
    (hAd _ (List.get_mem A _)) (hBd _ (List.get_mem B _)) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have k₁ : ∀ r : Fin 98, 87 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), g_zero]
  have y₁i : y₁.regs i = j := by rw [k₁ i (by decide) (by decide), hj]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁, hmem a ha]
  have hflag : y₁.regs vFlag = if A.get ⟨j, hlt⟩ = B.get ⟨j, hjB⟩ then 1 else 0 := hflag₁
  have hiff := forall_getElem?_succ_iff (A := A) (B := B) hlt hjB
  by_cases heq : A.get ⟨j, hlt⟩ = B.get ⟨j, hjB⟩
  · have hfl : y₁.regs vFlag = 1 := by rw [hflag, ite_eq_left heq]
    wram_exec [hfl, y₁one, y₁i]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ pb (by decide) (by decide), g_pb, hpB]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ two (by decide) (by decide), g_two]
    · wram_simp; rw [k₁ n (by decide) (by decide), g_n]
    · wram_simp
      rw [k₁ flag (by decide) (by decide), g_flag]
      by_cases hP : ∀ k < j, A[k]? = B[k]?
      · rw [ite_eq_left hP, ite_eq_left (hiff.2 ⟨hP, heq⟩)]
      · rw [ite_eq_right hP, ite_eq_right (fun h => hP (hiff.1 h).1)]
    · wram_simp; exact hm₁ a ha
  · have hfl : y₁.regs vFlag ≠ 1 := by rw [hflag, ite_eq_right heq]; omega
    wram_exec [hfl, y₁one, y₁zero, y₁i]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; rw [k₁ pa (by decide) (by decide), g_pa, hpA]
    · wram_simp; rw [k₁ pb (by decide) (by decide), g_pb, hpB]
    · wram_simp; rw [k₁ beta (by decide) (by decide), g_beta]
    · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
    · wram_simp; exact y₁one
    · wram_simp; exact y₁zero
    · wram_simp; rw [k₁ two (by decide) (by decide), g_two]
    · wram_simp; rw [k₁ n (by decide) (by decide), g_n]
    · wram_simp
      rw [ite_eq_right (fun h => heq (hiff.1 h).2)]
    · wram_simp; exact hm₁ a ha

set_option maxHeartbeats 1000000 in
/-- **Equality of two lists of vectors on the word RAM.** For `w ≥ 2` and lists `A`, `B` of
vectors of length `d` at `pa`, `pb` (`VecListAt`) below the frontier `f`, with entries of at most
`ℓ` digits, the program leaves `1` in `flag` if `A = B` and `0` otherwise, within
`time |A| d ℓ` instructions; it uses scratch at the frontier, which it leaves at `f`, and leaves
memory below `f` unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 98) {d : ℕ} {A B : List (Vec d)} {f ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hA : VecListAt w x.mem (x.regs pa) A.get f) (hB : VecListAt w x.mem (x.regs pb) B.get f)
    (hAd : ∀ v ∈ A, ∀ j, ratDigits w (v j) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) :
    ∃ y, ExecWithin w program x y (time A.length d ℓ) ∧
      y.regs flag = (if A = B then 1 else 0) ∧ y.regs frontier = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  have hAn : x.mem (x.regs pa) = A.length := hA.2.1
  have hBn : x.mem (x.regs pb) = B.length := hB.2.1
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  by_cases hlen : A.length = B.length
  · rw [← hlen] at hBn
    wram_exec [hAn, hBn]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
    have hI₁ : Inv w x A B f (y₁.regs i) y₁ := by
      rw [hy₁i]
      refine ⟨by subst hy₁; wram_simp, by subst hy₁; wram_simp, by subst hy₁; wram_simp [hbeta],
        by subst hy₁; wram_simp [hf], by subst hy₁; wram_simp, by subst hy₁; wram_simp,
        by subst hy₁; wram_simp, by subst hy₁; wram_simp [hAn], ?_, fun a _ => by
          subst hy₁; wram_simp⟩
      rw [ite_eq_left (fun k hk => absurd hk (Nat.not_lt_zero _))]
      subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hPy, -⟩ := ExecWithin.loop_count (index := i) (limit := n) (N := A.length)
      (body := body) (Inv w x A B f) (fun y hy => hy.2.2.2.2.2.2.2.1)
      (body_step hw x hA hB hlen hAd hBd hfit) (by omega) hI₁
    rw [hy₁i, Nat.sub_zero] at hy₂
    obtain ⟨g_pa, g_pb, g_beta, g_fr, -, -, -, -, g_flag, hmem⟩ := hPy
    refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, g_fr, hmem, g_beta, g_pa, g_pb⟩
    rw [g_flag]
    by_cases hAB : A = B
    · rw [ite_eq_left hAB, ite_eq_left ((eq_iff_forall_getElem? hlen).2 hAB)]
    · rw [ite_eq_right hAB, ite_eq_right (fun h => hAB ((eq_iff_forall_getElem? hlen).1 h))]
  · have hAB : A ≠ B := fun h => hlen (h ▸ rfl)
    wram_exec [hAn, hBn, hlen]
    refine ⟨by unfold time; omega, ?_, by wram_simp [hf], fun a _ => by wram_simp,
      by wram_simp [hbeta], by wram_simp, by wram_simp⟩
    wram_simp
    rw [ite_eq_right hAB]

/-- **Equality of two lists of vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 98 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {A B : List (Vec d)} {f ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hA : VecListAt w x.mem (x.regs (g pa)) A.get f)
    (hB : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hAd : ∀ v ∈ A, ∀ j, ratDigits w (v j) ≤ ℓ) (hBd : ∀ v ∈ B, ∀ j, ratDigits w (v j) ≤ ℓ)
    (hfit : Fits w (f + alloc ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A.length d ℓ) ∧
      y.regs (g flag) = (if A = B then 1 else 0) ∧ y.regs (g frontier) = f ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hA hB hAd hBd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VecListEqW

/-! ### The equality test on points -/

namespace VecEqEncW

/-- `VecListEqW.pa` in the bank. -/
abbrev lPa : Fin 107 := 87
/-- `VecListEqW.pb` in the bank. -/
abbrev lPb : Fin 107 := 88
/-- `VecListEqW.beta` in the bank. -/
abbrev lBeta : Fin 107 := 89
/-- `VecListEqW.frontier` in the bank. -/
abbrev lFr : Fin 107 := 90
/-- `VecListEqW.flag` in the bank. -/
abbrev lFlag : Fin 107 := 91
/-- Input: the (empty) context (unused; preserved). -/
abbrev pc : Fin 107 := 98
/-- Input: the first point (preserved). -/
abbrev pa : Fin 107 := 99
/-- Input: the second point (preserved). -/
abbrev pb : Fin 107 := 100
/-- Input: the degree (unused; preserved). -/
abbrev nn : Fin 107 := 101
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 107 := 102
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 107 := 103
/-- The first free address. -/
abbrev frontier : Fin 107 := 104
/-- Output: the flag. -/
abbrev flag : Fin 107 := 105
/-- Scratch. -/
abbrev t : Fin 107 := 106

/-- **The equality test on points** (refines `fun a b => decide (a = b)`): `VecListEqW` on the
vectors of the two records. -/
def program : Code .standard 107 := ram[
  t ← *pa; lPa ← t; t ← *pb; lPb ← t; lBeta ← beta; lFr ← frontier;
  ⟪VecListEqW.program.rename (natBank (by norm_num))⟫;
  flag ← lFlag ]

/-- The instruction bound (and bound of the cells used) for points of total size `s` (vectors of
dimension `d` with entries of at most `β` bits). -/
def time (d β s : ℕ) : ℕ := VecListEqW.time s d β + VecListEqW.alloc β + 20

set_option maxHeartbeats 2000000 in
/-- **The equality test on points on the word RAM**, in the `CitedRun` shape of an `EqvCode`, for
points of an invariant set of lists of vectors with entries of at most `β` bits. -/
theorem exec {d β : ℕ} {gens : List (GL (Fin d) ℤ)} {O : Set (List (Vec d))}
    (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    {w : ℕ} (x : Data 107) {N f : ℕ} {A B : List (Vec d)} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (ha : (vecRep d gens O).At (N := N) w x.mem (x.regs pa) A f)
    (hb : (vecRep d gens O).At (N := N) w x.mem (x.regs pb) B f)
    (hfit : Fits w (f + time d β (A.length + B.length))) :
    CitedRun w program x frontier [pc, pa, pb, nn, beta, half] f (time d β (A.length + B.length))
      fun y => y.regs flag = (decide (A = B)).toNat := by
  obtain ⟨-, ha₂, ha₃, -⟩ := ha
  obtain ⟨-, hb₂, hb₃, -⟩ := hb
  have hT : time d β (A.length + B.length) =
      VecListEqW.time (A.length + B.length) d β + VecListEqW.alloc β + 20 := rfl
  have hTm : VecListEqW.time A.length d β ≤ VecListEqW.time (A.length + B.length) d β := by
    unfold VecListEqW.time
    have := Nat.mul_le_mul_right (VecListEqW.bodyTime d β + 2)
      (Nat.le_add_right A.length B.length)
    omega
  have hAd : ∀ v ∈ A, ∀ j, ratDigits w (v j) ≤ β := fun v hv j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hOb A ha₂ v hv j)
  have hBd : ∀ v ∈ B, ∀ j, ratDigits w (v j) ≤ β := fun v hv j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans (hOb B hb₂ v hv j)
  unfold CitedRun program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (VecListEqW.exec hw (y₁.comap (natBank (k := 98) (n := 107) (by norm_num)))
      (d := d) (A := A) (B := B) (f := f) (ℓ := β)
      (by show y₁.regs lBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs lFr = f; subst hy₁; wram_simp [hf])
      (by
        show VecListAt w y₁.mem (y₁.regs lPa) A.get f
        rw [em₁, show y₁.regs lPa = x.mem (x.regs pa) by subst hy₁; wram_simp]; exact ha₃)
      (by
        show VecListAt w y₁.mem (y₁.regs lPb) B.get f
        rw [em₁, show y₁.regs lPb = x.mem (x.regs pb) by subst hy₁; wram_simp]; exact hb₃)
      hAd hBd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 107, 98 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have hflag₂' : y₂.regs lFlag = if A = B then 1 else 0 := hflag₂
  have y₂fr : y₂.regs frontier = f := by rw [k₂ frontier (by decide)]; subst hy₁; wram_simp [hf]
  wram_exec [hflag₂']
  refine ⟨?_, by wram_simp [y₂fr]; exact le_rfl, by wram_simp [y₂fr]; omega,
    fun a ha => by wram_simp; rw [hmem₂ a ha, em₁], fun r hr => ?_⟩
  · wram_simp
    by_cases hAB : A = B
    · rw [ite_eq_left hAB, decide_eq_true hAB]; rfl
    · rw [ite_eq_right hAB, decide_eq_false hAB]; rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (wram_simp; rw [k₂ _ (by decide)]; subst hy₁; wram_simp)

end VecEqEncW

/-- **The equality test as an `EqvCode`** (the program is `VecEqEncW.program` for every
instance). -/
def vecEqCode (d β : ℕ) (gens : List (GL (Fin d) ℤ)) (O : Set (List (Vec d)))
    (hOb : ∀ vs ∈ O, ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β) :
    EqvCode (vecRep d gens O) unitRep (fun _ a b => decide (a = b)) where
  r := 107
  code := VecEqEncW.program
  pc := VecEqEncW.pc
  pa := VecEqEncW.pa
  pb := VecEqEncW.pb
  nn := VecEqEncW.nn
  beta := VecEqEncW.beta
  half := VecEqEncW.half
  frontier := VecEqEncW.frontier
  flag := VecEqEncW.flag
  roles_nodup := by decide
  time _ _ s := VecEqEncW.time d β s
  exec {_} x {_ _ _ _ _} hw hb _ _ hf _ ha hb' hfit :=
    VecEqEncW.exec hOb x hw hb hf ha hb' hfit

/-- The reference equality code. -/
def refVecEq (d β : ℕ) : EqvCode (vecRep d [] ∅) unitRep (fun _ a b => decide (a = b)) :=
  vecEqCode d β [] ∅ (fun _ h => absurd h (Set.notMem_empty _))

/-! ### `stabF` for images of vectors compared by equality -/

namespace StabVecEqW

variable {O : MembershipOracle}

/-- The bank of `StabFW` for the image and equality codes. -/
abbrev sb (C : MembershipCode O) : ℕ := StabFW.bank (refVec 0 0) (refVecEq 0 0) C

section Regs

variable {C : MembershipCode O}

/-- `StabFW.pgl` in the bank. -/
abbrev fPgl : Fin (sb C + 21) := ⟨sb C, by omega⟩
/-- `StabFW.px0` in the bank. -/
abbrev fPx0 : Fin (sb C + 21) := ⟨sb C + 1, by omega⟩
/-- `StabFW.pc` in the bank. -/
abbrev fPc : Fin (sb C + 21) := ⟨sb C + 2, by omega⟩
/-- `StabFW.dd` in the bank. -/
abbrev fDd : Fin (sb C + 21) := ⟨sb C + 3, by omega⟩
/-- `StabFW.beta` in the bank. -/
abbrev fBeta : Fin (sb C + 21) := ⟨sb C + 4, by omega⟩
/-- `StabFW.half` in the bank. -/
abbrev fHalf : Fin (sb C + 21) := ⟨sb C + 5, by omega⟩
/-- `StabFW.frontier` in the bank. -/
abbrev fFr : Fin (sb C + 21) := ⟨sb C + 6, by omega⟩
/-- `StabFW.res1` in the bank. -/
abbrev fRes1 : Fin (sb C + 21) := ⟨sb C + 7, by omega⟩
/-- `StabFW.res2` in the bank. -/
abbrev fRes2 : Fin (sb C + 21) := ⟨sb C + 8, by omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (sb C + 21) := ⟨sb C + 11, by omega⟩
/-- Input: the initial list of vectors (`VecListAt`; preserved). -/
abbrev pvs : Fin (sb C + 21) := ⟨sb C + 12, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (sb C + 21) := ⟨sb C + 13, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (sb C + 21) := ⟨sb C + 14, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (sb C + 21) := ⟨sb C + 15, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (sb C + 21) := ⟨sb C + 16, by omega⟩
/-- Output: the generators of the stabilizer, `(stabF …).1` (`GLListAt`). -/
abbrev res1 : Fin (sb C + 21) := ⟨sb C + 17, by omega⟩
/-- Output: the transversal, `(stabF …).2` (`GLListAt`). -/
abbrev res2 : Fin (sb C + 21) := ⟨sb C + 18, by omega⟩
/-- Scratch. -/
abbrev t : Fin (sb C + 21) := ⟨sb C + 19, by omega⟩
/-- The constant `1`. -/
abbrev one : Fin (sb C + 21) := ⟨sb C + 20, by omega⟩

end Regs

/-- `StabFW` fits in the bank. -/
theorem le_sb (C : MembershipCode O) :
    StabFW.bank (refVec 0 0) (refVecEq 0 0) C + 11 ≤ sb C + 21 := by
  unfold sb; omega

/-- **`stabF … vecAct (fun a b => decide (a = b)) vs₀` on the word RAM**: the initial record
`[vs₀, gens]`, then `StabFW` with the reference image and equality codes. The program depends only
on `C`. -/
def program (C : MembershipCode O) : Code .standard (sb C + 21) := ram[
  one ← #1;
  t ← frontier; *t ← pvs; t ← frontier + one; *t ← pgl;
  fPx0 ← frontier; t ← t + one; frontier ← t;
  fPgl ← pgl; fPc ← frontier; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(StabFW.program (refVec 0 0) (refVecEq 0 0) C).rename (natBank (le_sb C))⟫;
  res1 ← fRes1; res2 ← fRes2; frontier ← fFr ]

/-- The instruction bound (dimension `d`, entries of at most `β` bits, digit bound `L`, `n`
generators, points of `s` vectors, an orbit of `ℓ` points). -/
def time (C : MembershipCode O) (d β L n s ℓ : ℕ) : ℕ :=
  StabFW.time (refVec d β) (refVecEq d β) C d L n 0 s ℓ + 30

/-- The cells used. -/
def alloc (C : MembershipCode O) (d β L n s ℓ : ℕ) : ℕ :=
  2 + StabFW.alloc (refVec d β) (refVecEq d β) C d L n 0 s ℓ

set_option maxHeartbeats 20000000 in
/-- **The program does not depend on the instance**: it is the reference program for every image
and equality code. -/
theorem program_eq_ref (C : MembershipCode O) {d β : ℕ} (gens : List (GL (Fin d) ℤ))
    (O' : Set (List (Vec d))) (hO : ∀ vs ∈ O', ∀ g ∈ gens, vecAct g vs ∈ O')
    (hOb : ∀ vs ∈ O', ∀ v ∈ vs, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β) :
    (StabFW.program (vecCode d β gens O' hO hOb hgb) (vecEqCode d β gens O' hOb) C).rename
        (natBank (le_sb C)) =
      (StabFW.program (refVec 0 0) (refVecEq 0 0) C).rename (natBank (le_sb C)) :=
  rfl

set_option maxHeartbeats 40000000 in
/-- **`stabF M gens vecAct (fun a b => decide (a = b)) vs₀` on the word RAM** (the kernel of the
action on a basis of `T` in `terminalF`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, the
dimension `d` in `dd`, generators `gens` with their inverses at `pgl` (`GLPairListAt`) and the list
`vs₀` at `pvs` (`VecListAt`) below the frontier `f`, with the hypotheses of `stabF_spec` (a positive
definite `Q`, isometric generators), every point of the orbit of `vs₀` with entries of at most `β`
bits (`hOb`; Eq. (20): `ratBits_vecAct_isometry`), generators with entries of at most `β` bits, and
every element of `⟨gens⟩` of entries of at most `L` digits, the program writes
`(stabF M gens vecAct (fun a b => decide (a = b)) vs₀).1` at `res1` and `.2` at `res2`
(`GLListAt`), within `time … ℓ` instructions for `ℓ` the length of the orbit list (never
`orbitFuel`). The program is that of `program C` for every instance (`program_eq_ref`). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (sb C + 21)) {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {vs₀ : List (Vec d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hOb : ∀ g ∈ closureList gens, ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLPairListAt w x.mem (x.regs pgl) gens f)
    (hV : VecListAt w x.mem (x.regs pvs) vs₀.get f)
    (hfit : Fits w (f + alloc C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (program C) x y (time C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs res1) (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).1
        (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2) (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).2
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs pvs = x.regs pvs ∧
      y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set O' := vecOrbit gens vs₀ with hO'
  have hOk := vecOrbit_keep gens vs₀
  have hOb' := vecOrbit_bits hOb
  have hact := actSpec_vecEq gens
  have hfuel := fuel_enc hQ hgens hact vs₀
  have hcl := closed_enc hQ hgens hact vs₀
  have hTm : time C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      StabFW.time (refVec d β) (refVecEq d β) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length + 30 := rfl
  have hal : alloc C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      2 + StabFW.alloc (refVec d β) (refVecEq d β) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length := rfl
  have hB : StabFW.bank (refVec 0 0) (refVecEq 0 0) C = sb C := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hSf := hS.1
  have hVf := hV.1
  unfold program
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    have h₁ : a ≠ f := by omega
    have h₂ : a ≠ f + 1 := by omega
    subst hy₁; wram_simp [h₁, h₂]
  have y₁f : y₁.mem f = x.regs pvs := by subst hy₁; wram_simp
  have y₁f1 : y₁.mem (f + 1) = x.regs pgl := by subst hy₁; wram_simp
  have hx₀ : (vecRep d gens O').At (N := gens.length) w y₁.mem f vs₀ (f + 1 + 1) := by
    refine ⟨by omega, mem_vecOrbit_self gens vs₀, ?_, ?_⟩
    · rw [y₁f]; exact VecListAt.mono_cosets (VecListAt.mono_mem hV fun a ha => m₁ a ha) (by omega)
    · rw [y₁f1]; exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega)
  have hfS : Fits w (f + 1 + 1 + StabFW.alloc (refVec d β) (refVecEq d β) C d L
      gens.length 0 vs₀.length (actOrbit (encAct gens vecAct (N := gens.length))
        (fun a b => decide (a = b)) (encGens gens.length) vs₀ (orbitFuel d)).length) :=
    hfit.of_le (by unfold alloc; omega)
  have hT₁ : StabFW.time (vecCode d β gens O' hOk hOb' hgb) (vecEqCode d β gens O' hOb') C d L
      gens.length (unitRep.size (N := gens.length) ()) ((vecRep d gens O').size (N := gens.length) vs₀)
      (actOrbit (fun σ vs => encAct gens vecAct σ vs) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      StabFW.time (refVec d β) (refVecEq d β) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length := rfl
  have hA₁ : StabFW.alloc (vecCode d β gens O' hOk hOb' hgb) (vecEqCode d β gens O' hOb') C d L
      gens.length (unitRep.size (N := gens.length) ()) ((vecRep d gens O').size (N := gens.length) vs₀)
      (actOrbit (fun σ vs => encAct gens vecAct σ vs) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length =
      StabFW.alloc (refVec d β) (refVecEq d β) C d L gens.length 0 vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length := rfl
  rw [← program_eq_ref C gens O' hOk hOb' hgb]
  wram_call (StabFW.exec (vecCode d β gens O' hOk hOb' hgb) (vecEqCode d β gens O' hOb') C hw
      (y₁.comap (natBank (le_sb C))) (d := d) (L := L) (f := f + 1 + 1) (gens := gens) (c := ())
      (x₀ := vs₀) (fuel := orbitFuel d)
      (by show y₁.regs fFr = f + 1 + 1; subst hy₁; wram_simp [hf])
      (by show y₁.regs fDd = d; subst hy₁; wram_simp [hd])
      (by show y₁.regs fBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs fHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by
        show GLPairListAt w y₁.mem (y₁.regs fPgl) gens (f + 1 + 1)
        rw [show y₁.regs fPgl = x.regs pgl by subst hy₁; wram_simp]
        exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega))
      (by
        show (vecRep d gens O').At (N := gens.length) w y₁.mem (y₁.regs fPx0) vs₀ (f + 1 + 1)
        rw [show y₁.regs fPx0 = f by subst hy₁; wram_simp [hf]]; exact hx₀)
      trivial hfuel hcl hL (by rw [hA₁]; exact hfS))
    renamed (natBank_injective _) with y₂
      ⟨⟨hR1, hR2, hlo₂, hhi₂, hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs fFr = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₂.mem (y₂.regs fRes1)
      (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).1 F₂ := by
    rw [stabF_fst_enc, ← hF₂]; exact hR1
  have hR2' : GLListAt w y₂.mem (y₂.regs fRes2)
      (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).2 F₂ := by
    rw [stabF_snd_enc, ← hF₂]; exact hR2
  have hlo₂' : f + 1 + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + 1 + 1 + StabFW.alloc (refVec d β) (refVecEq d β) C d L
      gens.length 0 vs₀.length (actOrbit (encAct gens vecAct (N := gens.length))
        (fun a b => decide (a = b)) (encGens gens.length) vs₀ (orbitFuel d)).length := by
    rw [← hF₂, ← hA₁]; exact hhi₂
  have m₂ : ∀ a < f + 1 + 1, y₂.mem a = y₁.mem a := hm₂
  have k₂ : ∀ r : Fin (sb C + 21), sb C + 11 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec [hF₂]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hR1'
  · wram_simp; exact hR2'
  · wram_simp; rw [m₂ a (by omega), m₁ a ha]
  · wram_simp; rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ pvs (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  · wram_simp; rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]

set_option maxHeartbeats 4000000 in
/-- **`stabF … vecAct (fun a b => decide (a = b)) vs₀` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (sb C + 21) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d β L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {vs₀ : List (Vec d)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hOb : ∀ g ∈ closureList gens, ∀ v ∈ vecAct g vs₀, ∀ j, ratBits (v j) ≤ β)
    (hgb : ∀ g ∈ gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = d)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : GLPairListAt w x.mem (x.regs (gr pgl)) gens f)
    (hV : VecListAt w x.mem (x.regs (gr pvs)) vs₀.get f)
    (hfit : Fits w (f + alloc C d β L gens.length vs₀.length
      (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) vs₀ (orbitFuel d)).length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs (gr res1)) (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).1
        (y.regs (gr frontier)) ∧
      GLListAt w y.mem (y.regs (gr res2)) (stabF O gens vecAct (fun a b => decide (a = b)) vs₀).2
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d β L gens.length vs₀.length
        (actOrbit (encAct gens vecAct (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) vs₀ (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pgl) = x.regs (gr pgl) ∧
      y.regs (gr pvs) = x.regs (gr pvs) ∧ y.regs (gr dd) = d ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hQ hgens hOb hgb hL hf hd hbeta hhalf
      hS hV hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end StabVecEqW

/-! ### Points: sets of symbols with the permutations of the generators -/

/-- **Sets of symbols as points** of the encoded image action: at `p` the record `[set, perms]`,
the set `s ⊆ Fin M` (`FinsetAt`) and the permutations `gens.map sym` of the generators
(`PermListAt`). The size of a point is the number `M` of symbols. -/
def finsetRep (M : ℕ) {d : ℕ} (gens : List (GL (Fin d) ℤ))
    (sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)) : PtRep (fun _ => Finset (Fin M)) where
  At w m p s f := p + 2 ≤ f ∧ FinsetAt m (m p) s f ∧ PermListAt w m (m (p + 1)) (gens.map sym) f
  mono_mem {_ _ _ _ _ _ _} h hm := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨h₁, ?_, ?_⟩
    · rw [hm _ (by omega)]; exact h₂.mono_mem hm
    · rw [hm _ (by omega)]; exact h₃.mono_mem hm
  mono {_ _ _ _ _ _ _} h hf := by
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨by omega, h₂.mono hf, h₃.mono hf⟩
  size _ := M

namespace FinsetEncW

/-- `FinsetActW.pg` in the bank. -/
abbrev aPg : Fin 25 := 0
/-- `FinsetActW.ps` in the bank. -/
abbrev aPs : Fin 25 := 1
/-- `FinsetActW.frontier` in the bank. -/
abbrev aFr : Fin 25 := 2
/-- `FinsetActW.res` in the bank. -/
abbrev aRes : Fin 25 := 3
/-- Input: the permutation (`PermAt`; preserved). -/
abbrev pg : Fin 25 := 12
/-- Input: the point (preserved). -/
abbrev px : Fin 25 := 13
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 25 := 14
/-- Holds `radix w` (unused; preserved). -/
abbrev beta : Fin 25 := 15
/-- Holds `w / 2` (unused; preserved). -/
abbrev half : Fin 25 := 16
/-- The first free address. -/
abbrev frontier : Fin 25 := 17
/-- Output: the image point. -/
abbrev res : Fin 25 := 18
/-- The constant `0`. -/
abbrev zero : Fin 25 := 19
/-- The constant `1`. -/
abbrev one : Fin 25 := 20
/-- The index `σ 0`. -/
abbrev i : Fin 25 := 21
/-- The number of generators. -/
abbrev n : Fin 25 := 22
/-- The permutations of the generators. -/
abbrev pp : Fin 25 := 23
/-- Scratch. -/
abbrev t : Fin 25 := 24

/-- The image under the permutation of the generator `i` (`FinsetActW`), and the new record. -/
def actBranch : Code .standard 25 := ram[
  t ← pp + one; t ← t + i; t ← *t; aPg ← t;
  t ← *px; aPs ← t; aFr ← frontier;
  ⟪FinsetActW.program.rename (natBank (by norm_num))⟫;
  res ← aFr; t ← aRes; *res ← t; t ← res + one; *t ← pp; t ← t + one; frontier ← t ]

/-- The index `σ 0`, the permutations, and the test `σ 0 < |gens|`. -/
def genBranch : Code .standard 25 := ram[
  t ← pg + one; i ← *t; t ← px + one; pp ← *t; n ← *pp;
  if i < n then [ ⟪actBranch⟫ ] else [ res ← px ] ]

/-- **The encoded image action on sets of symbols** (refines `encAct gens (finsetAct sym)`). -/
def program : Code .standard 25 := ram[
  zero ← #0; one ← #1;
  if nn = zero then [ res ← px ] else [ ⟪genBranch⟫ ] ]

/-- The instruction bound (and bound of the cells used) for `M` symbols. -/
def time (M : ℕ) : ℕ := FinsetActW.time M + FinsetActW.alloc M + 40

set_option maxHeartbeats 4000000 in
/-- **The encoded image action on sets of symbols on the word RAM**, in the `CitedRun` shape of an
`ActCode`. For a permutation `σ` at `pg` (`PermAt`) and a point `s` at `px` (`finsetRep`) below the
frontier `f`, the program leaves at `res` the point `encAct gens (finsetAct sym) σ s`: the same
record when `N = 0` or `σ 0 ≥ |gens|`, and otherwise a new record for `s.image (sym gens[σ 0])`
(`FinsetActW`, with the permutation read from the record), within `time M` instructions. -/
theorem exec {M d : ℕ} {gens : List (GL (Fin d) ℤ)} {sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)}
    {w : ℕ} (x : Data 25) {N f : ℕ} {σ : Equiv.Perm (Fin N)} {s : Finset (Fin M)}
    (hnn : x.regs nn = N) (hf : x.regs frontier = f) (hσ : PermAt w x.mem (x.regs pg) σ f)
    (hp : (finsetRep M gens sym).At (N := N) w x.mem (x.regs px) s f)
    (hfit : Fits w (f + time M)) :
    CitedRun w program x frontier [pg, px, nn, beta, half] f (time M)
      fun y => (finsetRep M gens sym).At (N := N) w y.mem (y.regs res)
        (encAct gens (finsetAct sym) σ s) (y.regs frontier) := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  obtain ⟨P, hP⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  rw [hP] at hp₁ hp₂ hp₃
  have hT : time M = FinsetActW.time M + FinsetActW.alloc M + 40 := rfl
  have hA : FinsetActW.alloc M = M + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have hkeep : ∀ y : Data 25, y.regs pg = x.regs pg → y.regs px = x.regs px →
      y.regs nn = x.regs nn → y.regs beta = x.regs beta → y.regs half = x.regs half →
      ∀ r ∈ [pg, px, nn, beta, half], y.regs r = x.regs r := by
    intro y h₁ h₂ h₃ h₄ h₅ r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [h₁, h₂, h₃, h₄, h₅]
  unfold CitedRun program genBranch actBranch
  by_cases hN : N = 0
  · have hact : encAct gens (finsetAct sym) σ s = s := by
      unfold encAct; rw [dite_eq_right (by omega)]
    wram_exec [hnn, hN]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega, fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₂, hp₃⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := hσ
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pg = v := ⟨_, rfl⟩
  rw [hQ] at hσ₁ hσ₂ hσ₃
  have hσ0 : x.mem (Q + 1) = (σ ⟨0, hN0⟩ : ℕ) := by simpa using hσ₃ ⟨0, hN0⟩
  obtain ⟨G, hG⟩ : ∃ v, x.mem (P + 1) = v := ⟨_, rfl⟩
  rw [hG] at hp₃
  have hGlen : x.mem G = gens.length := by rw [hp₃.2.1, List.length_map]
  have hGf := hp₃.1
  rw [List.length_map] at hGf
  have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hidx : encIdx σ = (σ ⟨0, hN0⟩ : ℕ) := by unfold encIdx; rw [dite_eq_left hN0]
  by_cases hlt : (σ ⟨0, hN0⟩ : ℕ) < gens.length
  swap
  · have hact : encAct gens (finsetAct sym) σ s = s := by
      unfold encAct; rw [dite_eq_right (by rw [hidx]; omega)]
    wram_exec [hnn, hN, hQ, hσ0, hP, hG, hGlen, hlt]
    refine ⟨?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => by wram_simp,
      hkeep _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)⟩
    wram_simp [hP, hf]
    rw [hact]
    exact ⟨hp₁, hp₂, by rw [hG]; exact hp₃⟩
  obtain ⟨k, hkv⟩ : ∃ k, (σ ⟨0, hN0⟩ : ℕ) = k := ⟨_, rfl⟩
  rw [hkv] at hσ0 hlt hidx
  have hact : encAct gens (finsetAct sym) σ s = s.image (sym gens[k]) := by
    unfold encAct
    rw [dite_eq_left ⟨hN0, by rw [hidx]; exact hlt⟩]
    have e : ∀ (j : ℕ) (hj : j < gens.length), j = k → gens[j] = gens[k] :=
      fun j hj e => by subst e; rfl
    rw [e _ _ hidx]
    rfl
  have hkm : k < (gens.map sym).length := by rw [List.length_map]; exact hlt
  have hgk := hp₃.2.2 k hkm
  rw [List.getElem_map] at hgk
  obtain ⟨Gi, hGi⟩ : ∃ v, x.mem (G + 1 + k) = v := ⟨_, rfl⟩
  rw [hGi] at hgk
  obtain ⟨S, hS⟩ : ∃ v, x.mem P = v := ⟨_, rfl⟩
  rw [hS] at hp₂
  have fG1 : Fits w (G + 1) := hfit.of_le (by omega)
  have fG1k : Fits w (G + 1 + k) := hfit.of_le (by omega)
  wram_exec [hnn, hN, hQ, hσ0, hP, hG, hGlen, hlt, hGi, hS, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (FinsetActW.exec (y₁.comap (natBank (k := 12) (n := 25) (by norm_num)))
      (σ := sym gens[k]) (s := s) (f := f)
      (by show y₁.regs aFr = f; subst hy₁; wram_simp [hf])
      (by
        show PermAt w y₁.mem (y₁.regs aPg) (sym gens[k]) f
        rw [em₁, show y₁.regs aPg = Gi by subst hy₁; wram_simp]; exact hgk)
      (by
        show FinsetAt y₁.mem (y₁.regs aPs) s f
        rw [em₁, show y₁.regs aPs = S by subst hy₁; wram_simp]; exact hp₂)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs aRes = f := hres₂
  have hfr₂' : y₂.regs aFr = f + FinsetActW.alloc M := hfr₂
  have hV₂' : FinsetAt y₂.mem f (s.image (sym gens[k])) (f + FinsetActW.alloc M) := by
    rw [← hfr₂']; exact hV₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have k₂ : ∀ r : Fin 25, 12 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂pp : y₂.regs pp = G := by rw [k₂ pp (by decide)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have fF : Fits w (f + FinsetActW.alloc M + 1 + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (f + FinsetActW.alloc M + 1) := hfit.of_le (by omega)
  wram_exec [hfr₂', hres₂', y₂pp, y₂one]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, hkeep _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hact]
    show f + FinsetActW.alloc M + 2 ≤ _ ∧ _
    wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · exact (hV₂'.mono_mem fun a ha => by
        simp [show a ≠ f + FinsetActW.alloc M by omega,
          show a ≠ f + FinsetActW.alloc M + 1 by omega]).mono (by omega)
    · exact ((hp₃.mono_mem fun a ha => by
        simp [show a ≠ f + FinsetActW.alloc M by omega,
          show a ≠ f + FinsetActW.alloc M + 1 by omega, m₂ a ha]).mono (by omega))
  · wram_simp; rw [m₂ a ha]
  · wram_simp; rw [k₂ pg (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ px (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ nn (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ beta (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ half (by decide)]; subst hy₁; wram_simp

end FinsetEncW

/-- **The encoded image action on sets of symbols as an `ActCode`** (the program is
`FinsetEncW.program` for every instance). -/
def finsetCode (M : ℕ) {d : ℕ} (gens : List (GL (Fin d) ℤ))
    (sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)) :
    ActCode (finsetRep M gens sym) (fun σ s => encAct gens (finsetAct sym) σ s) where
  r := 25
  code := FinsetEncW.program
  pg := FinsetEncW.pg
  px := FinsetEncW.px
  nn := FinsetEncW.nn
  beta := FinsetEncW.beta
  half := FinsetEncW.half
  frontier := FinsetEncW.frontier
  res := FinsetEncW.res
  roles_nodup := by decide
  time _ _ := FinsetEncW.time M
  size_act _ _ := rfl
  exec {_} x {_ _ _ _} _ _ _ hn hf hg hp hfit := FinsetEncW.exec x hn hf hg hp hfit

namespace FinsetEqEncW

/-- `FinsetEqW.pa` in the bank. -/
abbrev qPa : Fin 20 := 0
/-- `FinsetEqW.pb` in the bank. -/
abbrev qPb : Fin 20 := 1
/-- `FinsetEqW.flag` in the bank. -/
abbrev qFlag : Fin 20 := 2
/-- Input: the (empty) context (unused; preserved). -/
abbrev pc : Fin 20 := 11
/-- Input: the first point (preserved). -/
abbrev pa : Fin 20 := 12
/-- Input: the second point (preserved). -/
abbrev pb : Fin 20 := 13
/-- Input: the degree (unused; preserved). -/
abbrev nn : Fin 20 := 14
/-- Holds `radix w` (unused; preserved). -/
abbrev beta : Fin 20 := 15
/-- Holds `w / 2` (unused; preserved). -/
abbrev half : Fin 20 := 16
/-- The first free address (unchanged). -/
abbrev frontier : Fin 20 := 17
/-- Output: the flag. -/
abbrev flag : Fin 20 := 18
/-- Scratch. -/
abbrev t : Fin 20 := 19

/-- **The equality test on sets of symbols** (refines `fun a b => decide (a = b)`): `FinsetEqW` on
the sets of the two records. -/
def program : Code .standard 20 := ram[
  t ← *pa; qPa ← t; t ← *pb; qPb ← t;
  ⟪FinsetEqW.program.rename (natBank (by norm_num))⟫;
  flag ← qFlag ]

/-- The instruction bound for `M` symbols. -/
def time (M : ℕ) : ℕ := FinsetEqW.time M + 20

/-- **The equality test on sets of symbols on the word RAM**, in the `CitedRun` shape of an
`EqvCode`; no memory is written. -/
theorem exec {M d : ℕ} {gens : List (GL (Fin d) ℤ)} {sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)}
    {w : ℕ} (x : Data 20) {N f : ℕ} {a b : Finset (Fin M)}
    (hf : x.regs frontier = f)
    (ha : (finsetRep M gens sym).At (N := N) w x.mem (x.regs pa) a f)
    (hb : (finsetRep M gens sym).At (N := N) w x.mem (x.regs pb) b f)
    (hfit : Fits w (f + time M)) :
    CitedRun w program x frontier [pc, pa, pb, nn, beta, half] f (time M)
      fun y => y.regs flag = (decide (a = b)).toNat := by
  obtain ⟨-, ha₂, -⟩ := ha
  obtain ⟨-, hb₂, -⟩ := hb
  have hT : time M = FinsetEqW.time M + 20 := rfl
  unfold CitedRun program
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (FinsetEqW.exec (y₁.comap (natBank (k := 11) (n := 20) (by norm_num)))
      (a := a) (b := b) (f := f)
      (by
        show FinsetAt y₁.mem (y₁.regs qPa) a f
        rw [em₁, show y₁.regs qPa = x.mem (x.regs pa) by subst hy₁; wram_simp]; exact ha₂)
      (by
        show FinsetAt y₁.mem (y₁.regs qPb) b f
        rw [em₁, show y₁.regs qPb = x.mem (x.regs pb) by subst hy₁; wram_simp]; exact hb₂)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hflag₂, hmem₂, -, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 20, 11 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have hflag₂' : y₂.regs qFlag = if a = b then 1 else 0 := hflag₂
  have y₂fr : y₂.regs frontier = f := by rw [k₂ frontier (by decide)]; subst hy₁; wram_simp [hf]
  wram_exec [hflag₂']
  refine ⟨?_, by wram_simp [y₂fr]; exact le_rfl, by wram_simp [y₂fr]; omega,
    fun c _ => by wram_simp; rw [hmem₂, em₁], fun r hr => ?_⟩
  · wram_simp
    by_cases hab : a = b
    · rw [ite_eq_left hab, decide_eq_true hab]; rfl
    · rw [ite_eq_right hab, decide_eq_false hab]; rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (wram_simp; rw [k₂ _ (by decide)]; subst hy₁; wram_simp)

end FinsetEqEncW

/-- **The equality test on sets of symbols as an `EqvCode`** (the program is `FinsetEqEncW.program`
for every instance). -/
def finsetEqCode (M : ℕ) {d : ℕ} (gens : List (GL (Fin d) ℤ))
    (sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)) :
    EqvCode (finsetRep M gens sym) unitRep (fun _ a b => decide (a = b)) where
  r := 20
  code := FinsetEqEncW.program
  pc := FinsetEqEncW.pc
  pa := FinsetEqEncW.pa
  pb := FinsetEqEncW.pb
  nn := FinsetEqEncW.nn
  beta := FinsetEqEncW.beta
  half := FinsetEqEncW.half
  frontier := FinsetEqEncW.frontier
  flag := FinsetEqEncW.flag
  roles_nodup := by decide
  time _ _ _ := FinsetEqEncW.time M
  exec {_} x {_ _ _ _ _} _ _ _ _ hf _ ha hb hfit := FinsetEqEncW.exec x hf ha hb hfit

/-- The reference image code on sets of symbols (no generators). -/
def refFinset (M : ℕ) :
    ActCode (finsetRep M ([] : List (GL (Fin 0) ℤ)) (fun _ => 1))
      (fun σ s => encAct ([] : List (GL (Fin 0) ℤ)) (finsetAct (fun _ => 1)) σ s) :=
  finsetCode M [] (fun _ => 1)

/-- The reference equality code on sets of symbols. -/
def refFinsetEq (M : ℕ) :
    EqvCode (finsetRep M ([] : List (GL (Fin 0) ℤ)) (fun _ => 1)) unitRep
      (fun _ a b => decide (a = b)) :=
  finsetEqCode M [] (fun _ => 1)

/-! ### `stabF` for images of sets of symbols compared by equality -/

namespace StabFinsetW

variable {O : MembershipOracle}

/-- The bank of `StabFW` for the codes on sets of symbols. -/
abbrev sb (C : MembershipCode O) : ℕ := StabFW.bank (refFinset 0) (refFinsetEq 0) C

section Regs

variable {C : MembershipCode O}

/-- `StabFW.pgl` in the bank. -/
abbrev fPgl : Fin (sb C + 22) := ⟨sb C, by omega⟩
/-- `StabFW.px0` in the bank. -/
abbrev fPx0 : Fin (sb C + 22) := ⟨sb C + 1, by omega⟩
/-- `StabFW.pc` in the bank. -/
abbrev fPc : Fin (sb C + 22) := ⟨sb C + 2, by omega⟩
/-- `StabFW.dd` in the bank. -/
abbrev fDd : Fin (sb C + 22) := ⟨sb C + 3, by omega⟩
/-- `StabFW.beta` in the bank. -/
abbrev fBeta : Fin (sb C + 22) := ⟨sb C + 4, by omega⟩
/-- `StabFW.half` in the bank. -/
abbrev fHalf : Fin (sb C + 22) := ⟨sb C + 5, by omega⟩
/-- `StabFW.frontier` in the bank. -/
abbrev fFr : Fin (sb C + 22) := ⟨sb C + 6, by omega⟩
/-- `StabFW.res1` in the bank. -/
abbrev fRes1 : Fin (sb C + 22) := ⟨sb C + 7, by omega⟩
/-- `StabFW.res2` in the bank. -/
abbrev fRes2 : Fin (sb C + 22) := ⟨sb C + 8, by omega⟩
/-- Input: the generators with their inverses (`GLPairListAt`; preserved). -/
abbrev pgl : Fin (sb C + 22) := ⟨sb C + 11, by omega⟩
/-- Input: the initial set of symbols (`FinsetAt`; preserved). -/
abbrev ps0 : Fin (sb C + 22) := ⟨sb C + 12, by omega⟩
/-- Input: the permutations `gens.map sym` (`PermListAt`; preserved). -/
abbrev pperm : Fin (sb C + 22) := ⟨sb C + 13, by omega⟩
/-- Input: the dimension (preserved). -/
abbrev dd : Fin (sb C + 22) := ⟨sb C + 14, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (sb C + 22) := ⟨sb C + 15, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (sb C + 22) := ⟨sb C + 16, by omega⟩
/-- The first free address. -/
abbrev frontier : Fin (sb C + 22) := ⟨sb C + 17, by omega⟩
/-- Output: the generators of the stabilizer, `(stabF …).1` (`GLListAt`). -/
abbrev res1 : Fin (sb C + 22) := ⟨sb C + 18, by omega⟩
/-- Output: the transversal, `(stabF …).2` (`GLListAt`). -/
abbrev res2 : Fin (sb C + 22) := ⟨sb C + 19, by omega⟩
/-- Scratch. -/
abbrev t : Fin (sb C + 22) := ⟨sb C + 20, by omega⟩
/-- The constant `1`. -/
abbrev one : Fin (sb C + 22) := ⟨sb C + 21, by omega⟩

end Regs

/-- `StabFW` fits in the bank. -/
theorem le_sb (C : MembershipCode O) :
    StabFW.bank (refFinset 0) (refFinsetEq 0) C + 11 ≤ sb C + 22 := by
  unfold sb; omega

/-- **`stabF … (finsetAct sym) (fun a b => decide (a = b)) s₀` on the word RAM**: the initial
record `[s₀, gens.map sym]`, then `StabFW` with the reference codes on sets of symbols. The program
depends only on `C`. -/
def program (C : MembershipCode O) : Code .standard (sb C + 22) := ram[
  one ← #1;
  t ← frontier; *t ← ps0; t ← frontier + one; *t ← pperm;
  fPx0 ← frontier; t ← t + one; frontier ← t;
  fPgl ← pgl; fPc ← frontier; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(StabFW.program (refFinset 0) (refFinsetEq 0) C).rename (natBank (le_sb C))⟫;
  res1 ← fRes1; res2 ← fRes2; frontier ← fFr ]

/-- The instruction bound (dimension `d`, digit bound `L`, `n` generators, `M` symbols, an orbit
of `ℓ` points). -/
def time (C : MembershipCode O) (d L n M ℓ : ℕ) : ℕ :=
  StabFW.time (refFinset M) (refFinsetEq M) C d L n 0 M ℓ + 30

/-- The cells used. -/
def alloc (C : MembershipCode O) (d L n M ℓ : ℕ) : ℕ :=
  2 + StabFW.alloc (refFinset M) (refFinsetEq M) C d L n 0 M ℓ

set_option maxHeartbeats 20000000 in
/-- **The program does not depend on the instance**: it is the reference program for every code on
sets of symbols. -/
theorem program_eq_ref (C : MembershipCode O) {M d : ℕ} (gens : List (GL (Fin d) ℤ))
    (sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)) :
    (StabFW.program (finsetCode M gens sym) (finsetEqCode M gens sym) C).rename
        (natBank (le_sb C)) =
      (StabFW.program (refFinset 0) (refFinsetEq 0) C).rename (natBank (le_sb C)) :=
  rfl

set_option maxHeartbeats 40000000 in
/-- **`stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀` on the word RAM** (the setwise
stabilizer `P_s` of `Ω₁` in `halvingStepF`). For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
the dimension `d` in `dd`, generators `gens` with their inverses at `pgl` (`GLPairListAt`), the set
`s₀ ⊆ Fin M` at `ps0` (`FinsetAt`) and the permutations `gens.map sym` at `pperm` (`PermListAt`)
below the frontier `f`, with the hypotheses of `stabF_spec` (a positive definite `Q`, isometric
generators, and, for `actSpec_finset`, `sym` multiplicative on `⟨gens⟩`), and every element of
`⟨gens⟩` of entries of at most `L` digits, the program writes
`(stabF M gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1` at `res1` and `.2` at `res2`
(`GLListAt`), within `time … ℓ` instructions for `ℓ` the length of the orbit list (never
`orbitFuel`). The program is that of `program C` for every instance (`program_eq_ref`). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (sb C + 22)) {M d L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)} {s₀ : Finset (Fin M)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hmul : ∀ g ∈ closureList gens, ∀ h ∈ closureList gens, sym (g * h) = sym g * sym h)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs frontier = f) (hd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : GLPairListAt w x.mem (x.regs pgl) gens f)
    (hs : FinsetAt x.mem (x.regs ps0) s₀ f)
    (hP : PermListAt w x.mem (x.regs pperm) (gens.map sym) f)
    (hfit : Fits w (f + alloc C d L gens.length M
      (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length)) :
    ∃ y, ExecWithin w (program C) x y (time C d L gens.length M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs res1)
        (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1 (y.regs frontier) ∧
      GLListAt w y.mem (y.regs res2)
        (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d L gens.length M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pgl = x.regs pgl ∧ y.regs ps0 = x.regs ps0 ∧
      y.regs pperm = x.regs pperm ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hact := actSpec_finset gens sym hmul
  have hfuel := fuel_enc hQ hgens hact s₀
  have hcl := closed_enc hQ hgens hact s₀
  have hTm : time C d L gens.length M
      (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length =
      StabFW.time (refFinset M) (refFinsetEq M) C d L gens.length 0 M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length + 30 := rfl
  have hal : alloc C d L gens.length M
      (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length =
      2 + StabFW.alloc (refFinset M) (refFinsetEq M) C d L gens.length 0 M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length := rfl
  have hB : StabFW.bank (refFinset 0) (refFinsetEq 0) C = sb C := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hSf := hS.1
  have hsf := hs.1
  have hPf := hP.1
  unfold program
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    have h₁ : a ≠ f := by omega
    have h₂ : a ≠ f + 1 := by omega
    subst hy₁; wram_simp [h₁, h₂]
  have y₁f : y₁.mem f = x.regs ps0 := by subst hy₁; wram_simp
  have y₁f1 : y₁.mem (f + 1) = x.regs pperm := by subst hy₁; wram_simp
  have hx₀ : (finsetRep M gens sym).At (N := gens.length) w y₁.mem f s₀ (f + 1 + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [y₁f]; exact (hs.mono_mem fun a ha => m₁ a ha).mono (by omega)
    · rw [y₁f1]; exact (hP.mono_mem fun a ha => m₁ a ha).mono (by omega)
  have hfS : Fits w (f + 1 + 1 + StabFW.alloc (refFinset M) (refFinsetEq M) C d L
      gens.length 0 M (actOrbit (encAct gens (finsetAct sym) (N := gens.length))
        (fun a b => decide (a = b)) (encGens gens.length) s₀ (orbitFuel d)).length) :=
    hfit.of_le (by omega)
  have hT₁ : StabFW.time (finsetCode M gens sym) (finsetEqCode M gens sym) C d L
      gens.length (unitRep.size (N := gens.length) ())
      ((finsetRep M gens sym).size (N := gens.length) s₀)
      (actOrbit (fun σ s => encAct gens (finsetAct sym) σ s) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length =
      StabFW.time (refFinset M) (refFinsetEq M) C d L gens.length 0 M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length := rfl
  have hA₁ : StabFW.alloc (finsetCode M gens sym) (finsetEqCode M gens sym) C d L
      gens.length (unitRep.size (N := gens.length) ())
      ((finsetRep M gens sym).size (N := gens.length) s₀)
      (actOrbit (fun σ s => encAct gens (finsetAct sym) σ s) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length =
      StabFW.alloc (refFinset M) (refFinsetEq M) C d L gens.length 0 M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length := rfl
  rw [← program_eq_ref C gens sym]
  wram_call (StabFW.exec (finsetCode M gens sym) (finsetEqCode M gens sym) C hw
      (y₁.comap (natBank (le_sb C))) (d := d) (L := L) (f := f + 1 + 1) (gens := gens) (c := ())
      (x₀ := s₀) (fuel := orbitFuel d)
      (by show y₁.regs fFr = f + 1 + 1; subst hy₁; wram_simp [hf])
      (by show y₁.regs fDd = d; subst hy₁; wram_simp [hd])
      (by show y₁.regs fBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs fHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by
        show GLPairListAt w y₁.mem (y₁.regs fPgl) gens (f + 1 + 1)
        rw [show y₁.regs fPgl = x.regs pgl by subst hy₁; wram_simp]
        exact (hS.mono_mem fun a ha => m₁ a ha).mono (by omega))
      (by
        show (finsetRep M gens sym).At (N := gens.length) w y₁.mem (y₁.regs fPx0) s₀ (f + 1 + 1)
        rw [show y₁.regs fPx0 = f by subst hy₁; wram_simp [hf]]; exact hx₀)
      trivial hfuel hcl hL (by rw [hA₁]; exact hfS))
    renamed (natBank_injective _) with y₂
      ⟨⟨hR1, hR2, hlo₂, hhi₂, hm₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs fFr = v := ⟨_, rfl⟩
  have hR1' : GLListAt w y₂.mem (y₂.regs fRes1)
      (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1 F₂ := by
    rw [stabF_fst_enc, ← hF₂]; exact hR1
  have hR2' : GLListAt w y₂.mem (y₂.regs fRes2)
      (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).2 F₂ := by
    rw [stabF_snd_enc, ← hF₂]; exact hR2
  have hlo₂' : f + 1 + 1 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + 1 + 1 + StabFW.alloc (refFinset M) (refFinsetEq M) C d L
      gens.length 0 M (actOrbit (encAct gens (finsetAct sym) (N := gens.length))
        (fun a b => decide (a = b)) (encGens gens.length) s₀ (orbitFuel d)).length := by
    rw [← hF₂, ← hA₁]; exact hhi₂
  have m₂ : ∀ a < f + 1 + 1, y₂.mem a = y₁.mem a := hm₂
  have k₂ : ∀ r : Fin (sb C + 22), sb C + 11 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec [hF₂]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · wram_simp; exact hR1'
  · wram_simp; exact hR2'
  · wram_simp; rw [m₂ a (by omega), m₁ a ha]
  · wram_simp; rw [k₂ pgl (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ ps0 (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ pperm (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ dd (by simp)]; subst hy₁; wram_simp [hd]
  · wram_simp; rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  · wram_simp; rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]

set_option maxHeartbeats 4000000 in
/-- **`stabF … (finsetAct sym) (fun a b => decide (a = b)) s₀` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (sb C + 22) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {M d L f : ℕ}
    {gens : List (GL (Fin d) ℤ)} {sym : GL (Fin d) ℤ → Equiv.Perm (Fin M)} {s₀ : Finset (Fin M)}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hmul : ∀ g ∈ closureList gens, ∀ h ∈ closureList gens, sym (g * h) = sym g * sym h)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hf : x.regs (gr frontier) = f) (hd : x.regs (gr dd) = d)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : GLPairListAt w x.mem (x.regs (gr pgl)) gens f)
    (hs : FinsetAt x.mem (x.regs (gr ps0)) s₀ f)
    (hP : PermListAt w x.mem (x.regs (gr pperm)) (gens.map sym) f)
    (hfit : Fits w (f + alloc C d L gens.length M
      (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
        (encGens gens.length) s₀ (orbitFuel d)).length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d L gens.length M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length) ∧
      GLListAt w y.mem (y.regs (gr res1))
        (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).1 (y.regs (gr frontier)) ∧
      GLListAt w y.mem (y.regs (gr res2))
        (stabF O gens (finsetAct sym) (fun a b => decide (a = b)) s₀).2 (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d L gens.length M
        (actOrbit (encAct gens (finsetAct sym) (N := gens.length)) (fun a b => decide (a = b))
          (encGens gens.length) s₀ (orbitFuel d)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pgl) = x.regs (gr pgl) ∧
      y.regs (gr ps0) = x.regs (gr ps0) ∧ y.regs (gr pperm) = x.regs (gr pperm) ∧
      y.regs (gr dd) = d ∧ y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hQ hgens hmul hL hf hd hbeta hhalf
      hS hs hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end StabFinsetW

end SingleExponentialLIP.WordRAM.HalvingToolsW
