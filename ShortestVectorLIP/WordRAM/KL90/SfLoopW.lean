import ShortestVectorLIP.WordRAM.KL90.ConjSubsW3
import ShortestVectorLIP.WordRAM.KL90.SolNormResume

/-!
# [KL90] stage W5 on the word RAM: the socle factors of a group with trivial solvable radical

Word-RAM (Level W) refinement of `socleFactors O p d S = sfRec O p (d² + 1) (S, S)`
(`Algorithm/KL90/Socle.lean`, Scope-KL90-v2 §4.3): while `C ≠ 1`, the conjugates `F` of a simple
subnormal subgroup of `⟨C⟩` (`sfFactors`) are appended to the output and `C` is replaced by its
centralizer of `⟨⋃ F⟩` (`sfCent`). The recursion has one request per level and its answer is
appended after `F`, so it runs as a loop with a stop flag and an accumulator. No result of the paper
is proved here.

## Level F

* `sfP`, `sfG`, **`sfRec_eq_stopIter`**: `sfRec O p k (S, C) = (stopIter sfP (sfG O p S) (C, []) k).2.2`.
* `length_stopIter_sf_fst_le` (the current `C` has at most `max |S| (2d)²` generators when started
  at `S`), `length_stopIter_sf_snd_le` (at most `j (d² + 1)` factors after `j` iterations),
  `length_of_mem_stopIter_sf_snd` (every factor has at most `max |S| (2d)²` generators).

## The program `SfLoopW.program C P Z` (`32 + KB` registers: `pS 0, nn 1, beta 2, half 3,
frontier 4, res 5, …`; one bank at `32` shared by `TrivBW`, `SsubW`, `ConjSubsW`, `FlattenW`, the
centralizer code `Z` and `PermListAppendW`)

`d² + 1` iterations with a stop flag: `TrivBW` on `C` (trivial: stop); otherwise `step`:
`T = simpleSub O p C` (`SsubW`), `F = conjSubs O S T` (`ConjSubsW`), `F.flatten` (`FlattenW`),
`C' = centralizerGens O C F.flatten` (`Z`), the output `acc ++ F` (`PermListAppendW`, a fresh pointer
array), and `C ← C'`. **`socleFactors O p d S`** (`exec`, in the shape of `SocleFactorsCodeW`), within
`time C P Z d |S|` instructions, monotone; `sfCodeW C P Z hp : SocleFactorsCodeW O (socleFactors O p)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) (p : PNSFn) {n : ℕ}

/-- The stop test of the socle-factor loop: `C = 1`. -/
def sfP (r : List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n)))) : Bool := trivB r.1

/-- One iteration: `C ← C_C(⟨⋃ F⟩)`, and `F` appended to the output. -/
def sfG (S : List (Equiv.Perm (Fin n)))
    (r : List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n)))) :
    List (Equiv.Perm (Fin n)) × List (List (Equiv.Perm (Fin n))) :=
  (sfCent O p S r.1, r.2 ++ sfFactors O p S r.1)

/-- **The socle-factor recursion** is the output after `k` iterations with a stop flag. -/
theorem sfRec_eq_stopIter (S C : List (Equiv.Perm (Fin n))) (k : ℕ) :
    sfRec O p k (S, C) = (stopIter (sfP (n := n)) (sfG O p S) (C, []) k).2.2 := by
  have h := stopLoop_eq (sfP (n := n)) (sfG O p S) (fun r => r.2)
    (fun k r => r.2 ++ sfRec O p k (S, r.1)) (fun k r => by
      show r.2 ++ sfRec O p (k + 1) (S, r.1) = _
      rw [sfRec_succ]
      unfold sfP sfG
      by_cases ht : trivB r.1 = true
      · rw [ite_eq_left ht, ite_eq_left ht, List.append_nil]
      · rw [ite_eq_right ht, ite_eq_right ht, List.append_assoc]) (C, []) k
  simp only [List.nil_append] at h
  rw [h]
  by_cases hs : (stopIter (sfP (n := n)) (sfG O p S) (C, []) k).1 = true
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs]
    show _ ++ [] = _
    rw [List.append_nil]

/-- The current `C` has at most `max |C₀| (2n)²` generators. -/
theorem length_stopIter_sf_fst_le (S C₀ : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.1.length ≤
      max C₀.length ((n + n) * (n + n)) :=
  stopIter_induction (sfP (n := n)) (sfG O p S) (C₀, [])
    (fun r => r.1.length ≤ max C₀.length ((n + n) * (n + n))) (le_max_left _ _)
    (fun r _ => (length_sfCent_le O p S r.1).trans (le_max_right _ _)) j

/-- The factors have at most `max |C₀| (2n)²` generators. -/
theorem length_of_mem_stopIter_sf_snd (S C₀ : List (Equiv.Perm (Fin n))) (j : ℕ) :
    ∀ e ∈ (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.2,
      e.length ≤ max C₀.length ((n + n) * (n + n)) :=
  stopIter_induction (sfP (n := n)) (sfG O p S) (C₀, [])
    (fun r => r.1.length ≤ max C₀.length ((n + n) * (n + n)) ∧
      ∀ e ∈ r.2, e.length ≤ max C₀.length ((n + n) * (n + n)))
    ⟨le_max_left _ _, by simp⟩
    (fun r h => ⟨(length_sfCent_le O p S r.1).trans (le_max_right _ _), fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact h.2 e he
      · refine (length_le_of_mem_sfFactors O p he).trans (max_le ?_ ?_)
        · exact h.1
        · exact le_trans (by nlinarith) (le_max_right _ _)⟩) j |>.2

/-- At most `j (n² + 1)` factors after `j` iterations. -/
theorem length_stopIter_sf_snd_le (S C₀ : List (Equiv.Perm (Fin n))) :
    ∀ j : ℕ, (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.2.length ≤ j * (n * n + 1)
  | 0 => by simp [stopIter]
  | j + 1 => by
    have ih := length_stopIter_sf_snd_le S C₀ j
    have hm : j * (n * n + 1) ≤ (j + 1) * (n * n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ j)
    by_cases h1 : (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).1 = true
    · rw [stopIter_succ_of_stopped h1]; omega
    · have h1' : (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).1 = false := by simpa using h1
      by_cases h2 : sfP (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2 = true
      · rw [stopIter_succ_of_test h1' h2]
        show (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.2.length ≤ _
        omega
      · have h2' : sfP (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2 = false := by
          simpa using h2
        rw [stopIter_succ_of_not_test h1' h2']
        show ((stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.2 ++
          sfFactors O p S (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.1).length ≤ _
        rw [List.length_append, Nat.succ_mul]
        have := length_sfFactors_le O p S (stopIter (sfP (n := n)) (sfG O p S) (C₀, []) j).2.1
        omega

end LevelF

/-! ### The program -/

namespace SfLoopW

variable {O : MembershipOracle} {p : PNSFn}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O) : ℕ :=
  max (max (16 + SsubW.KB P C) (32 + ConjSubsW.KB C)) (max Z.r 28)

section Banks

variable {C : MembershipCode O} {P : PnsFnCodeW p} {Z : CentralizerCodeW O}

theorem le_KB_q : 16 + SsubW.KB P C ≤ KB C P Z := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KB_c : 32 + ConjSubsW.KB C ≤ KB C P Z := le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KB_z : Z.r ≤ KB C P Z := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KB_28 : 28 ≤ KB C P Z := le_trans (le_max_right _ _) (le_max_right _ _)

end Banks

variable (C : MembershipCode O) (P : PnsFnCodeW p) (Z : CentralizerCodeW O)

/-- The bank of `TrivBW`. -/
def vb (j : Fin 16) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_28 (C := C) (P := P) (Z := Z); omega⟩
/-- The bank of `SsubW`. -/
def qb (j : Fin (16 + SsubW.KB P C)) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_q (C := C) (P := P) (Z := Z); omega⟩
/-- The bank of `ConjSubsW`. -/
def cb (j : Fin (32 + ConjSubsW.KB C)) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_c (C := C) (P := P) (Z := Z); omega⟩
/-- The bank of `FlattenW`. -/
def fb (j : Fin (16 + 12)) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_28 (C := C) (P := P) (Z := Z); omega⟩
/-- The bank of the centralizer code. -/
def zb (j : Fin Z.r) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_z (C := C) (P := P) (Z := Z); omega⟩
/-- The bank of `PermListAppendW`. -/
def ab (j : Fin 12) : Fin (32 + KB C P Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_28 (C := C) (P := P) (Z := Z); omega⟩

theorem vb_injective : (vb C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [vb] at this; exact Fin.ext (by omega)
theorem qb_injective : (qb C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [qb] at this; exact Fin.ext (by omega)
theorem cb_injective : (cb C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem fb_injective : (fb C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [fb] at this; exact Fin.ext (by omega)
theorem zb_injective : (zb C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [zb] at this; exact Fin.ext (by omega)
theorem ab_injective : (ab C P Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)

theorem vb_ne (j : Fin 16) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) : vb C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [vb] at this; omega
theorem qb_ne (j : Fin (16 + SsubW.KB P C)) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) :
    qb C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [qb] at this; omega
theorem cb_ne (j : Fin (32 + ConjSubsW.KB C)) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) :
    cb C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega
theorem fb_ne (j : Fin (16 + 12)) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) : fb C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [fb] at this; omega
theorem zb_ne (j : Fin Z.r) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) : zb C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [zb] at this; omega
theorem ab_ne (j : Fin 12) (i : Fin (32 + KB C P Z)) (hi : i.val < 32) : ab C P Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `d` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the address of the factors. -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- The current `C`. -/
abbrev cur : Fin (32 + M) := ⟨6, by omega⟩
/-- The factors so far. -/
abbrev acc : Fin (32 + M) := ⟨7, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (32 + M) := ⟨8, by omega⟩
/-- The iteration index. -/
abbrev ii : Fin (32 + M) := ⟨9, by omega⟩
/-- The number `d² + 1` of iterations. -/
abbrev kmax : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨12, by omega⟩
/-- Scratch (the new `C`). -/
abbrev t : Fin (32 + M) := ⟨13, by omega⟩
/-- The simple subnormal subgroup `T`. -/
abbrev pT : Fin (32 + M) := ⟨14, by omega⟩
/-- The conjugates `F`. -/
abbrev pF : Fin (32 + M) := ⟨15, by omega⟩
/-- The flattened conjugates. -/
abbrev pFf : Fin (32 + M) := ⟨16, by omega⟩
/-- The triviality flag. -/
abbrev fl : Fin (32 + M) := ⟨17, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {P : PnsFnCodeW p} {Z : CentralizerCodeW O}

/-- Bank register `TrivBW.pL`. -/
abbrev vL : Fin (32 + KB C P Z) := vb C P Z TrivBW.pL
/-- Bank register `TrivBW.nn`. -/
abbrev vN : Fin (32 + KB C P Z) := vb C P Z TrivBW.nn
/-- Bank register `TrivBW.flag`. -/
abbrev vFlag : Fin (32 + KB C P Z) := vb C P Z TrivBW.flag
/-- Bank register `SsubW.pY`. -/
abbrev qY : Fin (32 + KB C P Z) := qb C P Z SsubW.pY
/-- Bank register `SsubW.nn`. -/
abbrev qN : Fin (32 + KB C P Z) := qb C P Z SsubW.nn
/-- Bank register `SsubW.beta`. -/
abbrev qBeta : Fin (32 + KB C P Z) := qb C P Z SsubW.beta
/-- Bank register `SsubW.half`. -/
abbrev qHalf : Fin (32 + KB C P Z) := qb C P Z SsubW.half
/-- Bank register `SsubW.frontier`. -/
abbrev qFr : Fin (32 + KB C P Z) := qb C P Z SsubW.frontier
/-- Bank register `SsubW.res`. -/
abbrev qRes : Fin (32 + KB C P Z) := qb C P Z SsubW.res
/-- Bank register `ConjSubsW.pS`. -/
abbrev cS : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.pS
/-- Bank register `ConjSubsW.pT`. -/
abbrev cT : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.pT
/-- Bank register `ConjSubsW.nn`. -/
abbrev cN : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.nn
/-- Bank register `ConjSubsW.beta`. -/
abbrev cBeta : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.beta
/-- Bank register `ConjSubsW.half`. -/
abbrev cHalf : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.half
/-- Bank register `ConjSubsW.frontier`. -/
abbrev cFr : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.frontier
/-- Bank register `ConjSubsW.res`. -/
abbrev cRes : Fin (32 + KB C P Z) := cb C P Z ConjSubsW.res
/-- Bank register `FlattenW.pL`. -/
abbrev fL : Fin (32 + KB C P Z) := fb C P Z FlattenW.pL
/-- Bank register `FlattenW.frontier`. -/
abbrev fFr : Fin (32 + KB C P Z) := fb C P Z FlattenW.frontier
/-- Bank register `FlattenW.res`. -/
abbrev fRes : Fin (32 + KB C P Z) := fb C P Z FlattenW.res
/-- Bank register `Z.pS`. -/
abbrev zS : Fin (32 + KB C P Z) := zb C P Z Z.pS
/-- Bank register `Z.pH`. -/
abbrev zH : Fin (32 + KB C P Z) := zb C P Z Z.pH
/-- Bank register `Z.nn`. -/
abbrev zN : Fin (32 + KB C P Z) := zb C P Z Z.nn
/-- Bank register `Z.beta`. -/
abbrev zBeta : Fin (32 + KB C P Z) := zb C P Z Z.beta
/-- Bank register `Z.half`. -/
abbrev zHalf : Fin (32 + KB C P Z) := zb C P Z Z.half
/-- Bank register `Z.frontier`. -/
abbrev zFr : Fin (32 + KB C P Z) := zb C P Z Z.frontier
/-- Bank register `Z.res`. -/
abbrev zRes : Fin (32 + KB C P Z) := zb C P Z Z.res
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa : Fin (32 + KB C P Z) := ab C P Z PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb : Fin (32 + KB C P Z) := ab C P Z PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr : Fin (32 + KB C P Z) := ab C P Z PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes : Fin (32 + KB C P Z) := ab C P Z PermListAppendW.res

end BRegs

/-- **One level** of the recursion for `C ≠ 1`: `T`, `F`, `F.flatten`, `C'`, the output `acc ++ F`,
and `C ← C'`. -/
def step : Code .standard (32 + KB C P Z) := ram[
  qY ← cur; qN ← nn; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(SsubW.program P C).rename (qb C P Z)⟫; pT ← qRes; frontier ← qFr;
  cS ← pS; cT ← pT; cN ← nn; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪(ConjSubsW.program C).rename (cb C P Z)⟫; pF ← cRes; frontier ← cFr;
  fL ← pF; fFr ← frontier; ⟪FlattenW.program.rename (fb C P Z)⟫; pFf ← fRes; frontier ← fFr;
  zS ← cur; zH ← pFf; zN ← nn; zBeta ← beta; zHalf ← half; zFr ← frontier;
  ⟪Z.code.rename (zb C P Z)⟫; t ← zRes; frontier ← zFr;
  aPa ← acc; aPb ← pF; aFr ← frontier; ⟪PermListAppendW.program.rename (ab C P Z)⟫;
  acc ← aRes; frontier ← aFr; cur ← t ]

/-- **One iteration** (skipped once stopped): the triviality test, then `step`. -/
def body : Code .standard (32 + KB C P Z) := ram[
  if stop = zero then [
    vL ← cur; vN ← nn; ⟪TrivBW.program.rename (vb C P Z)⟫; fl ← vFlag;
    if fl = zero then [ ⟪step C P Z⟫ ] else [ stop ← one ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The iterations. -/
def loop : Code .standard (32 + KB C P Z) := .loop (.lt ii kmax) (body C P Z)

/-- **The socle factors** `socleFactors O p d S`. -/
def program : Code .standard (32 + KB C P Z) := ram[
  one ← #1; zero ← #0; stop ← #0; cur ← pS; acc ← frontier; *acc ← zero; t ← frontier + one;
  frontier ← t; kmax ← nn * nn; kmax ← kmax + one; ii ← #0; ⟪loop C P Z⟫; res ← acc ]

/-- The instruction and cell bound of `step`, for degree `n`, `s = |S|`, lists `C` of at most `A`
generators and outputs of at most `Ac` factors. -/
def stepT (n s A Ac : ℕ) : ℕ :=
  SsubW.time P C n A + ConjSubsW.time C n s A + FlattenW.time (n * n + 1) A +
    FlattenW.alloc (n * n + 1) A + Z.time n A ((n * n + 1) * A) +
    PermListAppendW.time Ac (n * n + 1) + Ac + (n * n + 1) + 80

/-- The bound of one iteration. -/
def iterB (n s A Ac : ℕ) : ℕ := TrivBW.time n A + stepT C P Z n s A Ac + 20

/-- The bound `max |S| (2n)²` on the generators of `C`. -/
abbrev genB (n s : ℕ) : ℕ := max s ((n + n) * (n + n))

/-- The bound `(n² + 1)²` on the number of factors. -/
abbrev facB (n : ℕ) : ℕ := (n * n + 1) * (n * n + 1)

/-- **The instruction bound** for degree `n` and `s = |S|`. -/
def time (n s : ℕ) : ℕ := (n * n + 1) * (iterB C P Z n s (genB n s) (facB n) + 2) + 20

theorem stepT_mono {n n' s s' A A' Ac Ac' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (hA : A ≤ A')
    (hAc : Ac ≤ Ac') : stepT C P Z n s A Ac ≤ stepT C P Z n' s' A' Ac' := by
  unfold stepT PermListAppendW.time
  have h0 : n * n + 1 ≤ n' * n' + 1 := by have := Nat.mul_le_mul hn hn; omega
  have h1 := SsubW.time_mono P C hn hA
  have h2 := ConjSubsW.time_mono C hn hs hA
  have h3 := FlattenW.time_mono h0 hA
  have h4 := FlattenW.alloc_mono h0 hA
  have h5 := Z.time_mono hn hA (Nat.mul_le_mul h0 hA)
  omega

/-- **The bound is monotone.** -/
theorem time_mono {n n' s s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') : time C P Z n s ≤ time C P Z n' s' := by
  unfold time iterB genB facB TrivBW.time
  have h0 : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have hnn : (n + n) * (n + n) ≤ (n' + n') * (n' + n') := Nat.mul_le_mul (by omega) (by omega)
  have hA : max s ((n + n) * (n + n)) ≤ max s' ((n' + n') * (n' + n')) := max_le_max hs hnn
  have hAc : (n * n + 1) * (n * n + 1) ≤ (n' * n' + 1) * (n' * n' + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 := stepT_mono C P Z hn hs hA hAc
  have h2 : max s ((n + n) * (n + n)) * n * 14 ≤ max s' ((n' + n') * (n' + n')) * n' * 14 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hn)
  have h3 := Nat.mul_le_mul (show n * n + 1 ≤ n' * n' + 1 by omega)
    (show TrivBW.time n (max s ((n + n) * (n + n))) + stepT C P Z n s (max s ((n + n) * (n + n)))
        ((n * n + 1) * (n * n + 1)) + 20 + 2 ≤
      TrivBW.time n' (max s' ((n' + n') * (n' + n'))) + stepT C P Z n' s'
        (max s' ((n' + n') * (n' + n'))) ((n' * n' + 1) * (n' * n' + 1)) + 20 + 2 by
      unfold TrivBW.time; omega)
  unfold TrivBW.time at h3
  omega

set_option maxHeartbeats 32000000 in
/-- **One level** of the recursion (`C ≠ 1`). -/
theorem step_exec (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + KB C P Z)) {n F A Ac : ℕ}
    {S Cl : List (Equiv.Perm (Fin n))} {accL : List (List (Equiv.Perm (Fin n)))}
    (hnn : y.regs nn = n) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hF : y.regs frontier = F) (hS : PermListAt w y.mem (y.regs pS) S F)
    (hC : PermListAt w y.mem (y.regs cur) Cl F)
    (hacc : PermListListAt w y.mem (y.regs acc) accL F) (hCA : Cl.length ≤ A) (hnA : n * n ≤ A)
    (hAc : accL.length ≤ Ac) (hfit : Fits w (F + stepT C P Z n S.length A Ac)) :
    ∃ z, ExecWithin w (step C P Z) y z (stepT C P Z n S.length A Ac) ∧
      PermListAt w z.mem (z.regs cur) (sfCent O p S Cl) (z.regs frontier) ∧
      PermListListAt w z.mem (z.regs acc) (accL ++ sfFactors O p S Cl) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + stepT C P Z n S.length A Ac ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin (32 + KB C P Z), r.val < 32 → r ≠ cur → r ≠ acc → r ≠ frontier → r ≠ t →
        r ≠ pT → r ≠ pF → r ≠ pFf → z.regs r = y.regs r := by
  have hST : stepT C P Z n S.length A Ac = SsubW.time P C n A + ConjSubsW.time C n S.length A +
      FlattenW.time (n * n + 1) A + FlattenW.alloc (n * n + 1) A + Z.time n A ((n * n + 1) * A) +
      PermListAppendW.time Ac (n * n + 1) + Ac + (n * n + 1) + 80 := rfl
  -- the Level-F objects
  set T := simpleSub O p Cl with hTdef
  have hTl : T.length ≤ A := (length_ssubRec_le O p _ Cl).trans (max_le hCA hnA)
  have hFdef : sfFactors O p S Cl = conjSubs O S T := rfl
  set Fs := conjSubs O S T with hFs
  have hFl : Fs.length ≤ n * n + 1 := length_conjSubs_le S T
  have hFe : ∀ e ∈ Fs, e.length ≤ A := fun e he => (length_of_mem_conjSubs he).le.trans hTl
  have hFfl : Fs.flatten.length ≤ (n * n + 1) * A := by
    have := length_flatten_sfFactors_le O p S Cl
    rw [hFdef] at this
    exact this.trans (Nat.mul_le_mul_left _ (max_le hCA hnA))
  have hcent : sfCent O p S Cl = centralizerGens O Cl Fs.flatten := rfl
  have t1 := SsubW.time_mono P C (le_refl n) hCA
  have t2 := ConjSubsW.time_mono C (le_refl n) (le_refl S.length) hTl
  have t3 := FlattenW.time_mono hFl (le_refl A)
  have t4 := FlattenW.alloc_mono hFl (le_refl A)
  have t5 := Z.time_mono (le_refl n) hCA hFfl
  obtain ⟨zd1, zd2, zd3, zd4, zd5, -, zd7, zd8, zd9, zd10, -, zd12, zd13, zd14, -, zd16, zd17, -,
    zd19, -, -⟩ := SolW.centralizerCodeW_roles_ne Z
  have hZi := zb_injective C P Z
  have qY_qN : qY (C := C) (P := P) (Z := Z) ≠ qN := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qY_qBeta : qY (C := C) (P := P) (Z := Z) ≠ qBeta := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qY_qHalf : qY (C := C) (P := P) (Z := Z) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qY_qFr : qY (C := C) (P := P) (Z := Z) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qN_qBeta : qN (C := C) (P := P) (Z := Z) ≠ qBeta := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qN_qHalf : qN (C := C) (P := P) (Z := Z) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qN_qFr : qN (C := C) (P := P) (Z := Z) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qHalf : qBeta (C := C) (P := P) (Z := Z) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qFr : qBeta (C := C) (P := P) (Z := Z) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qHalf_qFr : qHalf (C := C) (P := P) (Z := Z) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have cS_cT : cS (C := C) (P := P) (Z := Z) ≠ cT := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cS_cN : cS (C := C) (P := P) (Z := Z) ≠ cN := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cS_cBeta : cS (C := C) (P := P) (Z := Z) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cS_cHalf : cS (C := C) (P := P) (Z := Z) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cS_cFr : cS (C := C) (P := P) (Z := Z) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cT_cN : cT (C := C) (P := P) (Z := Z) ≠ cN := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cT_cBeta : cT (C := C) (P := P) (Z := Z) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cT_cHalf : cT (C := C) (P := P) (Z := Z) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cT_cFr : cT (C := C) (P := P) (Z := Z) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cBeta : cN (C := C) (P := P) (Z := Z) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cHalf : cN (C := C) (P := P) (Z := Z) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cFr : cN (C := C) (P := P) (Z := Z) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cBeta_cHalf : cBeta (C := C) (P := P) (Z := Z) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cBeta_cFr : cBeta (C := C) (P := P) (Z := Z) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cHalf_cFr : cHalf (C := C) (P := P) (Z := Z) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have fL_fFr : fL (C := C) (P := P) (Z := Z) ≠ fFr := fun e => by
    have := congrArg Fin.val e; simp [fb] at this
  have aPa_aPb : aPa (C := C) (P := P) (Z := Z) ≠ aPb := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aPa_aFr : aPa (C := C) (P := P) (Z := Z) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aPb_aFr : aPb (C := C) (P := P) (Z := Z) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have z1 : zS (C := C) (P := P) (Z := Z) ≠ zH := fun e => zd1 (hZi e)
  have z2 : zS (C := C) (P := P) (Z := Z) ≠ zN := fun e => zd2 (hZi e)
  have z3 : zS (C := C) (P := P) (Z := Z) ≠ zBeta := fun e => zd3 (hZi e)
  have z4 : zS (C := C) (P := P) (Z := Z) ≠ zHalf := fun e => zd4 (hZi e)
  have z5 : zS (C := C) (P := P) (Z := Z) ≠ zFr := fun e => zd5 (hZi e)
  have z7 : zH (C := C) (P := P) (Z := Z) ≠ zN := fun e => zd7 (hZi e)
  have z8 : zH (C := C) (P := P) (Z := Z) ≠ zBeta := fun e => zd8 (hZi e)
  have z9 : zH (C := C) (P := P) (Z := Z) ≠ zHalf := fun e => zd9 (hZi e)
  have z10 : zH (C := C) (P := P) (Z := Z) ≠ zFr := fun e => zd10 (hZi e)
  have z12 : zN (C := C) (P := P) (Z := Z) ≠ zBeta := fun e => zd12 (hZi e)
  have z13 : zN (C := C) (P := P) (Z := Z) ≠ zHalf := fun e => zd13 (hZi e)
  have z14 : zN (C := C) (P := P) (Z := Z) ≠ zFr := fun e => zd14 (hZi e)
  have z16 : zBeta (C := C) (P := P) (Z := Z) ≠ zHalf := fun e => zd16 (hZi e)
  have z17 : zBeta (C := C) (P := P) (Z := Z) ≠ zFr := fun e => zd17 (hZi e)
  have z19 : zHalf (C := C) (P := P) (Z := Z) ≠ zFr := fun e => zd19 (hZi e)
  have yS := hS
  have yC := hC
  unfold step
  -- `T = simpleSub O p C`
  wram_exec [hnn, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    (SsubW.exec P C hp (y₁.comap (qb C P Z)) (n := n) (f := F) (Y := Cl) hw
      (by show y₁.regs qBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs qHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs qFr = F; subst hy₁; wram_simp)
      (by show y₁.regs qN = n; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs qY) Cl F; rw [em₁]; subst hy₁; wram_simp; exact hC)
      (hfit.of_le (by omega))).rename (qb_injective C P Z)
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → y₂.regs r = y.regs r := by
    intro r hr
    rw [hframe₂ r fun k => qb_ne C P Z k r hr]
    have e1 : ∀ k, qb C P Z k ≠ r := fun k => qb_ne C P Z k r hr
    subst hy₁; wram_simp
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs qFr = v := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ v, y₂.regs qRes = v := ⟨_, rfl⟩
  have hT₂ : PermListAt w y₂.mem PT T F₁ := by rw [← hPT, ← hF₁]; exact hout₂
  have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F + SsubW.time P C n Cl.length := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  -- `F = conjSubs O S T`
  wram_exec [hPT, hF₁, k₂ pS (by simp), k₂ nn (by simp), hnn, k₂ beta (by simp), hbeta,
    k₂ half (by simp), hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hout₄, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
    (ConjSubsW.exec C (y₃.comap (cb C P Z)) (n := n) (f := F₁) (S := S) (T := T) hw
      (by show y₃.regs cBeta = radix w; subst hy₃; wram_simp)
      (by show y₃.regs cHalf = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs cFr = F₁; subst hy₃; wram_simp)
      (by show y₃.regs cN = n; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs cS) S F₁; rw [em₃]; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono hlo₂')
      (by show PermListAt w y₃.mem (y₃.regs cT) T F₁; rw [em₃]; subst hy₃; wram_simp
          exact hT₂)
      (hfit.of_le (by omega))).rename (cb_injective C P Z)
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → r ≠ pT → r ≠ frontier →
      y₄.regs r = y.regs r := by
    intro r hr d1 d2
    rw [hframe₄ r fun k => cb_ne C P Z k r hr, ← k₂ r hr]
    have e1 : ∀ k, cb C P Z k ≠ r := fun k => cb_ne C P Z k r hr
    subst hy₃; wram_simp
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs cFr = v := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ v, y₄.regs cRes = v := ⟨_, rfl⟩
  have hF₄ : PermListListAt w y₄.mem PF Fs F₂ := by rw [← hPF, ← hF₂]; exact hout₄
  have hlo₄' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hhi₄' : F₂ ≤ F₁ + ConjSubsW.time C n S.length T.length := by rw [← hF₂]; exact hhi₄
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  -- `F.flatten`
  wram_exec [hPF, hF₂]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hout₆, hlo₆, hhi₆, hmem₆, -, hframe₆⟩ :=
    FlattenW.exec_rename (fb C P Z) (fb_injective C P Z) y₅ (L := Fs) (a := A) (f := F₂)
      (by show y₅.regs fFr = F₂; subst hy₅; wram_simp)
      (by show PermListListAt w y₅.mem (y₅.regs fL) Fs F₂; rw [em₅]; subst hy₅; wram_simp
          exact hF₄)
      hFe (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → r ≠ pT → r ≠ frontier → r ≠ pF →
      y₆.regs r = y.regs r := by
    intro r hr d1 d2 d3
    rw [hframe₆ r fun k => fb_ne C P Z k r hr, ← k₄ r hr d1 d2]
    have e1 : ∀ k, fb C P Z k ≠ r := fun k => fb_ne C P Z k r hr
    subst hy₅; wram_simp
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs fFr = v := ⟨_, rfl⟩
  obtain ⟨PFf, hPFf⟩ : ∃ v, y₆.regs fRes = v := ⟨_, rfl⟩
  have hFf₆ : PermListAt w y₆.mem PFf Fs.flatten F₃ := by rw [← hPFf, ← hF₃]; exact hout₆
  have hlo₆' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₆
  have hhi₆' : F₃ ≤ F₂ + FlattenW.alloc Fs.length A := by rw [← hF₃]; exact hhi₆
  have m₆ : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have hC₆ : PermListAt w y₆.mem (y.regs cur) Cl F₃ := by
    refine ((hC.mono_mem fun a ha => ?_).mono (by omega))
    rw [m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  -- `C' = centralizerGens O C F.flatten`
  have ycur6 := k₆ cur (by simp) (by simp) (by simp) (by simp)
  have ynn6 := (k₆ nn (by simp) (by simp) (by simp) (by simp)).trans hnn
  have yb6 := (k₆ beta (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have yh6 := (k₆ half (by simp) (by simp) (by simp) (by simp)).trans hhalf
  wram_exec [hPFf, hF₃, ycur6, ynn6, yb6, yh6]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  obtain ⟨y₈, hy₈, hout₈, hlo₈, hhi₈, hmem₈, -, hframe₈⟩ :=
    Z.exec_rename hZi y₇ hw (n := n) (f := F₃) (S := Cl) (H := Fs.flatten)
      (by show y₇.regs zBeta = radix w; subst hy₇; wram_simp)
      (by show y₇.regs zHalf = w / 2; subst hy₇; wram_simp)
      (by show y₇.regs zFr = F₃; subst hy₇; wram_simp)
      (by show y₇.regs zN = n; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs zS) Cl F₃; rw [em₇]; subst hy₇; wram_simp
          exact hC₆)
      (by show PermListAt w y₇.mem (y₇.regs zH) Fs.flatten F₃; rw [em₇]; subst hy₇; wram_simp
          exact hFf₆)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₈ ?_
  have k₈ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → r ≠ pT → r ≠ frontier → r ≠ pF → r ≠ pFf →
      y₈.regs r = y.regs r := by
    intro r hr d1 d2 d3 d4
    rw [hframe₈ r fun k => zb_ne C P Z k r hr, ← k₆ r hr d1 d2 d3]
    have e1 : ∀ k, zb C P Z k ≠ r := fun k => zb_ne C P Z k r hr
    subst hy₇; wram_simp
  obtain ⟨F₄, hF₄'⟩ : ∃ v, y₈.regs zFr = v := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ v, y₈.regs zRes = v := ⟨_, rfl⟩
  have hC₈ : PermListAt w y₈.mem PC (sfCent O p S Cl) F₄ := by
    rw [← hPC, ← hF₄', hcent]; exact hout₈
  have hlo₈' : F₃ ≤ F₄ := by rw [← hF₄']; exact hlo₈
  have hhi₈' : F₄ ≤ F₃ + Z.time n Cl.length Fs.flatten.length := by rw [← hF₄']; exact hhi₈
  have m₈ : ∀ a < F₃, y₈.mem a = y₆.mem a := fun a ha => by rw [hmem₈ a ha, em₇]
  -- the output `acc ++ F`
  have yacc8 := k₈ acc (by simp) (by simp) (by simp) (by simp) (by simp)
  have yPF8 : y₈.regs pF = PF := by
    rw [hframe₈ pF fun k => zb_ne C P Z k pF (by simp)]; subst hy₇; wram_simp
    rw [hframe₆ pF fun k => fb_ne C P Z k pF (by simp)]; subst hy₅; wram_simp
  wram_exec [hPC, hF₄', yacc8, yPF8]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hAcc8 : PermListListAt w y₈.mem (y.regs acc) accL F₄ := by
    refine permListListAt_le (hacc.mono_mem fun a ha => ?_) (by omega)
    rw [m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  have hF₈ : PermListListAt w y₈.mem PF Fs F₄ := by
    refine permListListAt_le (hF₄.mono_mem fun a ha => ?_) (by omega)
    rw [m₈ a (by omega), m₆ a ha]
  obtain ⟨y₁₀, hy₁₀, hres₁₀, hl₁₀, hfr₁₀, hmem₁₀, -, -, hout₁₀⟩ :=
    llAppend_exec_rename (ab C P Z) (ab_injective C P Z) y₉ (l₁ := accL) (l₂ := Fs) (f := F₄)
      (by show y₉.regs aFr = F₄; subst hy₉; wram_simp)
      (by show PermListListAt w y₉.mem (y₉.regs aPa) accL F₄; rw [em₉]; subst hy₉; wram_simp
          exact hAcc8)
      (by show PermListListAt w y₉.mem (y₉.regs aPb) Fs F₄; rw [em₉]; subst hy₉; wram_simp
          exact hF₈)
      (hfit.of_le (by unfold PermListAppendW.time at hST; omega))
  refine WP.of_execWithin hy₁₀ ?_
  have k₁₀ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → y₁₀.regs r = y₉.regs r :=
    fun r hr => hout₁₀ r fun k => ab_ne C P Z k r hr
  have ht10 : y₁₀.regs t = PC := by rw [k₁₀ t (by simp)]; subst hy₉; wram_simp
  wram_exec [hres₁₀, hfr₁₀, ht10]
  refine ⟨by unfold PermListAppendW.time at hST ⊢; omega, ?_, ?_, by wram_simp; omega,
    by wram_simp; unfold PermListAppendW.time at hST; omega,
    fun a ha => ?_, fun r hr d1 d2 d3 d4 d5 d6 d7 => ?_⟩
  · wram_simp
    exact ((hC₈.mono_mem fun a ha => by rw [hmem₁₀ a (by omega), em₉]).mono (by omega))
  · wram_simp
    rw [← hFdef, hfr₁₀] at hl₁₀
    exact hl₁₀
  · wram_simp
    rw [hmem₁₀ a (by omega), em₉, m₈ a (by omega), m₆ a (by omega), m₄ a (by omega), m₂ a ha]
  · wram_simp
    rw [k₁₀ r hr]
    subst hy₉; wram_simp
    exact k₈ r hr d5 d3 d6 d7

/-- The loop invariant after `j` iterations. -/
structure Inv (w : ℕ) (x : Data (32 + KB C P Z)) {n : ℕ} (S : List (Equiv.Perm (Fin n)))
    (f B : ℕ) (j : ℕ) (y : Data (32 + KB C P Z)) : Prop where
  keep : ∀ r : Fin (32 + KB C P Z), r.val < 4 → y.regs r = x.regs r
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n + 1
  stop_eq : y.regs stop = if (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).1 then 1 else 0
  cur_at : PermListAt w y.mem (y.regs cur) (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).2.1
    (y.regs frontier)
  acc_at : PermListListAt w y.mem (y.regs acc) (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).2.2
    (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + 1 + j * B
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 16000000 in
/-- **One iteration.** -/
theorem body_step (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C P Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + time C P Z n S.length)) (y : Data (32 + KB C P Z))
    (hy : Inv C P Z w x S f (iterB C P Z n S.length (genB n S.length) (facB n)) (y.regs ii) y)
    (hlt : y.regs ii < n * n + 1) :
    ∃ z, ExecWithin w (body C P Z) y z (iterB C P Z n S.length (genB n S.length) (facB n)) ∧
      Inv C P Z w x S f (iterB C P Z n S.length (genB n S.length) (facB n)) (y.regs ii + 1) z ∧
        z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, h1, h0, hkm, hst, hcur, hacc, hflo, hfhi, hmlo⟩ := hy
  have yS : y.regs pS = x.regs pS := hkeep pS (by simp)
  have ynn : y.regs nn = n := (hkeep nn (by simp)).trans hnn
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  set A := genB n S.length with hA
  set Ac := facB n with hAc
  set B := iterB C P Z n S.length A Ac with hB
  set Cj := (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).2.1 with hCj
  set accj := (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).2.2 with haccj
  have hCA : Cj.length ≤ A := length_stopIter_sf_fst_le O p S S j
  have hnA : n * n ≤ A := le_trans (by nlinarith) (le_max_right _ _)
  have haccl : accj.length ≤ Ac := (length_stopIter_sf_snd_le O p S S j).trans
    (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hcur hacc hflo hfhi
  have htime : time C P Z n S.length = (n * n + 1) * (B + 2) + 20 := rfl
  have hBd : B = TrivBW.time n A + stepT C P Z n S.length A Ac + 20 := rfl
  have hjB : (j + 1) * B ≤ (n * n + 1) * B := Nat.mul_le_mul_right _ hlt
  have hjB2 : (n * n + 1) * B ≤ (n * n + 1) * (B + 2) := Nat.mul_le_mul_left _ (by omega)
  have hexp : (j + 1) * B = j * B + B := by ring
  have hTrT : TrivBW.time n Cj.length ≤ TrivBW.time n A := by
    unfold TrivBW.time; have := Nat.mul_le_mul_right n hCA; omega
  have hCn : Cj.length * n ≤ TrivBW.time n A := by
    unfold TrivBW.time; have := Nat.mul_le_mul_right n hCA; omega
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n + 1 ≤ (n * n + 1) * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hs : (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := sfP (n := n)) (g := sfG O p S) (a₀ := (S, [])) hs
    unfold body
    wram_exec [hst, h0, hj, h1]
    refine ⟨⟨fun r hr => ?_, by wram_simp [h1], by wram_simp [h0], by wram_simp [hkm], ?_, ?_, ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmlo a ha⟩,
      by wram_simp⟩
    · have n1 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 13; omega)
      have n2 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      wram_simp
      exact hkeep r hr
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact hcur
    · rw [hnext]; wram_simp [hF]; exact hacc
  · -- running: the triviality test
    have hsf : (stopIter (sfP (n := n)) (sfG O p S) (S, []) j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    have vLN : vL (C := C) (P := P) (Z := Z) ≠ vN := fun e => by
      have := congrArg Fin.val e; simp [vb] at this
    unfold body
    wram_exec [hst, h0, ynn]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨y₂, hy₂, hfl₂, hmem₂, -, -, hframe₂⟩ :=
      TrivBW.exec_rename (vb C P Z) (vb_injective C P Z) y₁ (N := n) (f := F) (L := Cj)
        (by show PermListAt w y₁.mem (y₁.regs vL) Cj F; rw [em₁]; subst hy₁; wram_simp; exact hcur)
        (by show y₁.regs vN = n; subst hy₁; wram_simp)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → y₂.regs r = y.regs r := by
      intro r hr
      rw [hframe₂ r fun k => vb_ne C P Z k r hr]
      have e1 : ∀ k, vb C P Z k ≠ r := fun k => vb_ne C P Z k r hr
      subst hy₁; wram_simp
    have em₂ : y₂.mem = y.mem := by rw [hmem₂, em₁]
    have hfl₂' : y₂.regs vFlag = if trivB Cj = true then 1 else 0 := hfl₂
    by_cases htr : trivB Cj = true
    · -- `C = 1`: stop
      rw [ite_eq_left htr] at hfl₂'
      have hpp : sfP (n := n) (Cj, accj) = true := htr
      have hnext := stopIter_succ_of_test (p := sfP (n := n)) (g := sfG O p S) (a₀ := (S, [])) hsf hpp
      wram_exec [hfl₂', k₂ zero (by simp), h0, k₂ one (by simp), h1, k₂ ii (by simp), hj]
      refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp [k₂ frontier (by simp), hF]; omega,
        by wram_simp [k₂ frontier (by simp), hF]; omega, fun a ha => ?_⟩, by wram_simp⟩
      · have n1 : r ≠ fl := Fin.ne_of_val_ne (by show r.val ≠ 17; omega)
        have n2 : r ≠ stop := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
        have n3 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
        wram_simp; rw [k₂ r (by omega)]; exact hkeep r hr
      · wram_simp; rw [k₂ one (by simp), h1]
      · wram_simp; rw [k₂ zero (by simp), h0]
      · wram_simp; rw [k₂ kmax (by simp), hkm]
      · rw [hnext]; wram_simp
      · rw [hnext]; wram_simp; rw [k₂ cur (by simp), k₂ frontier (by simp), hF, em₂]; exact hcur
      · rw [hnext]; wram_simp; rw [k₂ acc (by simp), k₂ frontier (by simp), hF, em₂]; exact hacc
      · wram_simp; rw [em₂]; exact hmlo a ha
    · -- `C ≠ 1`: one level
      have htr' : trivB Cj = false := by simpa using htr
      rw [ite_eq_right htr] at hfl₂'
      have hpp : sfP (n := n) (Cj, accj) = false := htr'
      have hnext := stopIter_succ_of_not_test (p := sfP (n := n)) (g := sfG O p S) (a₀ := (S, []))
        hsf hpp
      wram_exec [hfl₂', k₂ zero (by simp), h0]
      refine WP.name fun y₃ hy₃ => ?_
      have r₃ : ∀ r : Fin (32 + KB C P Z), r.val < 32 → r ≠ fl → y₃.regs r = y.regs r := by
        intro r hr d; rw [← k₂ r hr]; subst hy₃; wram_simp
      have em₃ : y₃.mem = y.mem := by rw [← em₂]; subst hy₃; rfl
      obtain ⟨y₄, hy₄, hC₄, hacc₄, hlo₄, hhi₄, hmem₄, hreg₄⟩ :=
        step_exec C P Z hp hw y₃ (n := n) (F := F) (A := A) (Ac := Ac) (S := S) (Cl := Cj)
          (accL := accj)
          ((r₃ nn (by simp) (by simp)).trans ynn) ((r₃ beta (by simp) (by simp)).trans ybeta)
          ((r₃ half (by simp) (by simp)).trans yhalf) ((r₃ frontier (by simp) (by simp)).trans hF)
          (by rw [em₃, r₃ pS (by simp) (by simp), yS]; exact (hS.mono_mem hmlo).mono hflo)
          (by rw [em₃, r₃ cur (by simp) (by simp)]; exact hcur)
          (by rw [em₃, r₃ acc (by simp) (by simp)]; exact hacc)
          hCA hnA haccl (hfit.of_le (by omega))
      refine WP.of_execWithin hy₄ ?_
      have hii4 := (hreg₄ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans ((r₃ ii (by simp) (by simp)).trans hj)
      have ho4 := (hreg₄ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans ((r₃ one (by simp) (by simp)).trans h1)
      wram_exec [hii4, ho4]
      refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => ?_⟩, by wram_simp⟩
      · have n1 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
        wram_simp
        rw [hreg₄ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 6; omega))
          (Fin.ne_of_val_ne (by show r.val ≠ 7; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 4; omega))
          (Fin.ne_of_val_ne (by show r.val ≠ 13; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 14; omega))
          (Fin.ne_of_val_ne (by show r.val ≠ 15; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 16; omega)),
          r₃ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 17; omega))]
        exact hkeep r hr
      · wram_simp; exact ho4
      · wram_simp
        rw [hreg₄ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), r₃ zero (by simp) (by simp), h0]
      · wram_simp
        rw [hreg₄ kmax (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), r₃ kmax (by simp) (by simp), hkm]
      · rw [hnext]
        wram_simp
        rw [hreg₄ stop (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), r₃ stop (by simp) (by simp), hst]
        rfl
      · rw [hnext]; wram_simp; exact hC₄
      · rw [hnext]; wram_simp; exact hacc₄
      · wram_simp; rw [hmem₄ a (by omega), em₃, hmlo a ha]

set_option maxHeartbeats 4000000 in
/-- **The socle factors on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `S` (degree `d` in `nn`) at `pS` below the frontier `f`, and `f + time C P Z d |S|`
fitting a word, the program puts in `res` a pointer to `socleFactors O p d S` (`PermListListAt`)
within `time C P Z d |S|` instructions. -/
theorem exec (hp : PnsSizeOK p) {w : ℕ} (x : Data (32 + KB C P Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + time C P Z n S.length)) :
    CitedRun w (program C P Z) x frontier [pS, nn, beta, half] f (time C P Z n S.length)
      fun y => PermListListAt w y.mem (y.regs res) (socleFactors O p n S) (y.regs frontier) := by
  have htime : time C P Z n S.length = (n * n + 1) * (iterB C P Z n S.length (genB n S.length) (facB n) + 2) + 20 := rfl
  have hm2 : (n * n + 1) * iterB C P Z n S.length (genB n S.length) (facB n) ≤ (n * n + 1) * (iterB C P Z n S.length (genB n S.length) (facB n) + 2) := Nat.mul_le_mul_left _ (by omega)
  have hm1 : n * n + 1 ≤ (n * n + 1) * (iterB C P Z n S.length (genB n S.length) (facB n) + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have fn : Fits w (n * n + 1) := hfit.of_le (by omega)
  have fn' : Fits w (n * n) := hfit.of_le (by omega)
  have ff : Fits w (f + 1) := hfit.of_le (by omega)
  have hpS : x.regs pS < f := by have := hS.1; omega
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  wram_exec [hnn, hf]
  refine WP.name fun y hy => ?_
  have hyc : y.regs ii = 0 := by subst hy; wram_simp
  have hyf : y.regs frontier = f + 1 := by subst hy; wram_simp
  have hya : y.regs acc = f := by subst hy; wram_simp
  have hyc' : y.regs cur = x.regs pS := by subst hy; wram_simp
  have hym : ∀ a < f, y.mem a = x.mem a := fun a ha => by subst hy; wram_simp
  have hy0 : y.mem f = 0 := by subst hy; wram_simp
  have hI₀ : Inv C P Z w x S f (iterB C P Z n S.length (genB n S.length) (facB n)) (y.regs ii) y := by
    rw [hyc]
    refine ⟨fun r hr => ?_, by subst hy; wram_simp, by subst hy; wram_simp,
      by subst hy; wram_simp, by subst hy; wram_simp; rfl, ?_, ?_, by omega, by omega, hym⟩
    · have n1 : r ≠ one := Fin.ne_of_val_ne (by show r.val ≠ 11; omega)
      have n2 : r ≠ zero := Fin.ne_of_val_ne (by show r.val ≠ 12; omega)
      have n3 : r ≠ stop := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
      have n4 : r ≠ acc := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      have n5 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 13; omega)
      have n6 : r ≠ frontier := Fin.ne_of_val_ne (by show r.val ≠ 4; omega)
      have n7 : r ≠ kmax := Fin.ne_of_val_ne (by show r.val ≠ 10; omega)
      have n8 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      have n9 : r ≠ cur := Fin.ne_of_val_ne (by show r.val ≠ 6; omega)
      subst hy; wram_simp
    · rw [hyc', hyf]
      exact (hS.mono_mem hym).mono (by omega)
    · rw [hya, hyf]
      exact ⟨by simp [stopIter], by rw [hy0]; rfl, fun k hk => absurd hk (by simp [stopIter])⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := ii) (limit := kmax)
    (body := body C P Z) (Inv C P Z w x S f (iterB C P Z n S.length (genB n S.length) (facB n))) (fun y hy => hy.kmax_eq)
    (body_step C P Z hp hw x hnn hbeta hhalf hS hfit) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hout : socleFactors O p n S = (stopIter (sfP (n := n)) (sfG O p S) (S, []) (n * n + 1)).2.2 :=
    sfRec_eq_stopIter O p S S (n * n + 1)
  have hzhi := hIz.fr_hi
  have hzlo := hIz.fr_lo
  have hzacc := hIz.acc_at
  rw [← hout] at hzacc
  obtain ⟨Fz, hFz⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hFz] at hzhi hzlo
  wram_exec [hFz]
  refine ⟨by wram_simp; exact hzacc, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> wram_simp <;> exact hIz.keep _ (by simp)

/-- `SfLoopW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (hp : PnsSizeOK p) {r' : ℕ} {g : Fin (32 + KB C P Z) → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ} {S : List (Equiv.Perm (Fin n))}
    (hw : 2 ≤ w) (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = n)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hfit : Fits w (f + time C P Z n S.length)) :
    CitedRunIn g w (program C P Z) x frontier [pS, nn, beta, half] f (time C P Z n S.length)
      fun y => PermListListAt w y.mem (y.regs res) (socleFactors O p n S) (y.regs frontier) :=
  (exec C P Z hp (x.comap g) hw hbeta hhalf hf hnn hS hfit).rename hg

/-- **The socle-factor code** (the interface `SocleFactorsCodeW` of stage W9). -/
def sfCodeW (hp : PnsSizeOK p) : SocleFactorsCodeW O (socleFactors O p) where
  r := 32 + KB C P Z
  code := program C P Z
  pS := pS
  nn := nn
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  time := time C P Z
  time_mono := fun hd hs => time_mono C P Z hd hs
  exec := fun {_} x {_ _} {_} hw hbeta hhalf hf hnn hS hfit =>
    exec C P Z hp x hw hbeta hhalf hf hnn hS hfit

/-- **One fixed program**: the code of `sfCodeW` is `SfLoopW.program C P Z`. -/
theorem sfCodeW_code (hp : PnsSizeOK p) : (sfCodeW C P Z hp).code = program C P Z := rfl

end SfLoopW

end ShortestVectorLIP.WordRAM.KL90W
