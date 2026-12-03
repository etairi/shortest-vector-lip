import ShortestVectorLIP.WordRAM.KL90.SolNormCost
import ShortestVectorLIP.WordRAM.KL90.ConjActW

/-!
# [KL90] stage W3 on the word RAM: the radical chain `ψ`

Word-RAM (Level W) refinement of `radImages O S = chainLoop O (n² + 1) S`
(`Algorithm/KL90/RadicalChain.lean`): while SOL-NORM returns a nontrivial solvable normal subgroup
`R` of the current image group `⟨T⟩`, replace `T` by its images under the action of Luk93, Lemma 9.5,
on the orbits of the last derived term `A` of `R` (abelian and normal). The images `radImages O S`
are the images of the generators under a homomorphism `ψ` with kernel the solvable radical. No result
of the paper is proved here.

## Level F

* `chainP O T = (solNorm O T).isNone` (stop), `chainG O T` (one round);
  `chainLoop_eq_stopIter`: `chainLoop O k T = (stopIter (chainP O) (chainG O) T k).2`;
  `length_stopIter_chain`: every round keeps the number of generators.

## The program `RadImagesW C L Z` (`32 + KB` registers: `pS 0, nn 1, beta 2, half 3,
frontier 4, res 5, …`; one bank at `32` shared by `SolNormW`, `LastDerivedW`, `ConjActW`)

`n² + 1` iterations with a stop flag: SOL-NORM on the current list; `none` stops; `some R` gives
`A = lastDerivedGens O R` (`LastDerivedW`) and the new list `T.map (abAct A)` (`ConjActW`, mode `1`).
Each iteration costs at most `iterTime C L Z n |S|` instructions (`solTimeB` for SOL-NORM, the
lists `R` and `A` having at most `max |S| n²` generators).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) {n : ℕ}

/-- The stop test of the chain: SOL-NORM finds nothing. -/
def chainP (T : List (Equiv.Perm (Fin n))) : Bool := (solNorm O T).isNone

/-- One round of the chain. -/
def chainG (T : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  match solNorm O T with
  | none => T
  | some R => T.map (abAct (lastDerivedGens O R))

/-- **The chain loop** is the value after `k` iterations with a stop flag. -/
theorem chainLoop_eq_stopIter (k : ℕ) (T : List (Equiv.Perm (Fin n))) :
    chainLoop O k T = (stopIter (chainP O) (chainG O) T k).2 :=
  loop_eq_stopIter (chainP O) (chainG O) (chainLoop O) (fun _ => rfl)
    (fun k a => by
      rw [chainLoop]
      unfold chainP chainG
      cases solNorm O a <;> rfl) T k

/-- Every round keeps the number of generators. -/
theorem length_stopIter_chain (T : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (stopIter (chainP O) (chainG O) T j).2.length = T.length :=
  stopIter_induction (chainP O) (chainG O) T (fun L => L.length = T.length) rfl
    (fun L h => by
      unfold chainG
      cases solNorm O L with
      | none => exact h
      | some R => rw [List.length_map]; exact h) j

end LevelF

/-! ### Monotonicity of the costs of the parts -/

section Mono

variable {O : MembershipOracle} (C : MembershipCode O)

theorem orbitLabels_time_mono (M : ℕ) {l l' : ℕ} (h : l ≤ l') :
    OrbitLabelsW.time M l ≤ OrbitLabelsW.time M l' := by
  unfold OrbitLabelsW.time BlockLabelsW.time PairLabelsW.time BlockLoopW.time BlockLoopW.iterTime
    FindViolationW.time
  have h1 : l * M ≤ l' * M := Nat.mul_le_mul_right M h
  gcongr

theorem orbitLabels_alloc_mono (M : ℕ) {l l' : ℕ} (h : l ≤ l') :
    OrbitLabelsW.alloc M l ≤ OrbitLabelsW.alloc M l' := by
  unfold OrbitLabelsW.alloc
  have h1 : l * M ≤ l' * M := Nat.mul_le_mul_right M h
  omega

theorem conjAct_time_mono (n : ℕ) {a a' t : ℕ} (h : a ≤ a') :
    ConjActW.time n a t ≤ ConjActW.time n a' t := by
  unfold ConjActW.time
  have h1 := orbitLabels_time_mono n h
  have h2 := HtrW.time_mono (n := n) h
  omega

theorem conjAct_alloc_mono (n : ℕ) {a a' t : ℕ} (h : a ≤ a') :
    ConjActW.alloc n a t ≤ ConjActW.alloc n a' t := by
  unfold ConjActW.alloc
  have h1 := orbitLabels_alloc_mono n h
  omega

theorem lastDerived_time_mono (n : ℕ) {a a' : ℕ} (h : a ≤ a') :
    LastDerivedW.time C n a ≤ LastDerivedW.time C n a' := by
  unfold LastDerivedW.time LastDerivedW.iterTime
  have hm : max a (n * n) ≤ max a' (n * n) := max_le_max h le_rfl
  have h1 := DerivedW.time_mono C n hm
  have h2 := SubBW.time_mono C (le_refl n) hm (le_refl (n * n))
  gcongr

theorem lastDerived_alloc_mono (n : ℕ) {a a' : ℕ} (h : a ≤ a') :
    LastDerivedW.alloc C n a ≤ LastDerivedW.alloc C n a' := by
  unfold LastDerivedW.alloc LastDerivedW.iterAlloc
  have hm : max a (n * n) ≤ max a' (n * n) := max_le_max h le_rfl
  have h1 := DerivedW.alloc_mono C n hm
  gcongr

end Mono

/-! ### The program -/

namespace RadImagesW

open SolW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) : ℕ :=
  max (max (14 + (solCodeData C L Z).r + 16) (16 + LastDerivedW.bk C)) 96

section Banks

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

theorem le_KB_s : 14 + (solCodeData C L Z).r + 16 ≤ KB C L Z :=
  le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KB_l : 16 + LastDerivedW.bk C ≤ KB C L Z :=
  le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KB_c : 96 ≤ KB C L Z := le_max_right _ _

end Banks

variable (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O)

/-- The bank of `SolNormW`. -/
def sb (j : Fin (14 + (solCodeData C L Z).r + 16)) : Fin (32 + KB C L Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_s (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of `LastDerivedW`. -/
def lb (j : Fin (16 + LastDerivedW.bk C)) : Fin (32 + KB C L Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_l (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of `ConjActW`. -/
def cb (j : Fin 96) : Fin (32 + KB C L Z) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩

theorem sb_injective : (sb C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem lb_injective : (lb C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [lb] at this; exact Fin.ext (by omega)
theorem cb_injective : (cb C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem sb_ne (j : Fin (14 + (solCodeData C L Z).r + 16)) (i : Fin (32 + KB C L Z))
    (hi : i.val < 32) : sb C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega
theorem lb_ne (j : Fin (16 + LastDerivedW.bk C)) (i : Fin (32 + KB C L Z)) (hi : i.val < 32) :
    lb C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [lb] at this; omega
theorem cb_ne (j : Fin 96) (i : Fin (32 + KB C L Z)) (hi : i.val < 32) : cb C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the address of `radImages O S`. -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- The current list. -/
abbrev cur : Fin (32 + M) := ⟨6, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (32 + M) := ⟨7, by omega⟩
/-- The iteration index. -/
abbrev ii : Fin (32 + M) := ⟨8, by omega⟩
/-- The number `n² + 1` of iterations. -/
abbrev kmax : Fin (32 + M) := ⟨9, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨11, by omega⟩
/-- The answer of SOL-NORM. -/
abbrev pa : Fin (32 + M) := ⟨12, by omega⟩
/-- Its tag. -/
abbrev tg : Fin (32 + M) := ⟨13, by omega⟩
/-- The list `R`. -/
abbrev pR : Fin (32 + M) := ⟨14, by omega⟩
/-- The list `A`. -/
abbrev pAb : Fin (32 + M) := ⟨15, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨16, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

/-- Bank register `SolNormW.pS`. -/
abbrev spS : Fin (32 + KB C L Z) := sb C L Z SolNormW.pS
/-- Bank register `SolNormW.nn`. -/
abbrev snn : Fin (32 + KB C L Z) := sb C L Z SolNormW.nn
/-- Bank register `SolNormW.beta`. -/
abbrev sbeta : Fin (32 + KB C L Z) := sb C L Z SolNormW.beta
/-- Bank register `SolNormW.half`. -/
abbrev shalf : Fin (32 + KB C L Z) := sb C L Z SolNormW.half
/-- Bank register `SolNormW.frontier`. -/
abbrev sfr : Fin (32 + KB C L Z) := sb C L Z SolNormW.frontier
/-- Bank register `SolNormW.res`. -/
abbrev sres : Fin (32 + KB C L Z) := sb C L Z SolNormW.res
/-- Bank register 0 (`LastDerivedW.pX`, `ConjActW.pT`). -/
abbrev e0 : Fin (32 + KB C L Z) := ⟨32, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 1 (`LastDerivedW.nn`, `ConjActW.pA`). -/
abbrev e1 : Fin (32 + KB C L Z) := ⟨33, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 2 (`LastDerivedW.beta`, `ConjActW.nn`). -/
abbrev e2 : Fin (32 + KB C L Z) := ⟨34, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 3 (`LastDerivedW.half`, `ConjActW.md`). -/
abbrev e3 : Fin (32 + KB C L Z) := ⟨35, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 4 (the frontier of both). -/
abbrev e4 : Fin (32 + KB C L Z) := ⟨36, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 5 (the result of both). -/
abbrev e5 : Fin (32 + KB C L Z) := ⟨37, by have := le_KB_c (C := C) (L := L) (Z := Z); omega⟩

end BRegs

/-- **One round** of the chain (skipped once stopped). -/
def body : Code .standard (32 + KB C L Z) := ram[
  if stop = zero then [
    spS ← cur; snn ← nn; sbeta ← beta; shalf ← half; sfr ← frontier;
    ⟪(SolNormW.program C L Z).rename (sb C L Z)⟫; pa ← sres; frontier ← sfr;
    tg ← *pa;
    if tg = zero then [ stop ← one ] else [
      pR ← pa + one; pR ← *pR;
      e0 ← pR; e1 ← nn; e2 ← beta; e3 ← half; e4 ← frontier;
      ⟪(LastDerivedW.program C).rename (lb C L Z)⟫; pAb ← e5; frontier ← e4;
      e0 ← cur; e1 ← pAb; e2 ← nn; e3 ← one; e4 ← frontier;
      ⟪ConjActW.program.rename (cb C L Z)⟫; cur ← e5; frontier ← e4 ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The rounds. -/
def loop : Code .standard (32 + KB C L Z) := .loop (.lt ii kmax) (body C L Z)

/-- **The radical chain** `radImages O S`. -/
def program : Code .standard (32 + KB C L Z) := ram[
  one ← #1; zero ← #0; stop ← #0; cur ← pS; kmax ← nn * nn; kmax ← kmax + one; ii ← #0;
  ⟪loop C L Z⟫; res ← cur ]

/-- The instruction bound of one round, for degree `n` and `s` generators. -/
def iterTime (n s : ℕ) : ℕ :=
  solTimeB C L Z n s + LastDerivedW.time C n (max s (n * n)) +
    ConjActW.time n (max s (n * n)) s + 60

/-- The cells of one round. -/
def iterAlloc (n s : ℕ) : ℕ :=
  solTimeB C L Z n s + LastDerivedW.alloc C n (max s (n * n)) + ConjActW.alloc n (max s (n * n)) s

/-- The instruction bound. -/
def time (n s : ℕ) : ℕ := (n * n + 1) * (iterTime C L Z n s + 2) + 12

/-- The cells allocated. -/
def alloc (n s : ℕ) : ℕ := (n * n + 1) * iterAlloc C L Z n s

/-- The loop invariant after `j` rounds. -/
structure Inv (w : ℕ) (x : Data (32 + KB C L Z)) {n : ℕ} (S : List (Equiv.Perm (Fin n)))
    (f : ℕ) (j : ℕ) (y : Data (32 + KB C L Z)) : Prop where
  pS_eq : y.regs pS = x.regs pS
  nn_eq : y.regs nn = n
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n + 1
  stop_eq : y.regs stop = if (stopIter (chainP O) (chainG O) S j).1 then 1 else 0
  cur : PermListAt w y.mem (y.regs cur) (stopIter (chainP O) (chainG O) S j).2 (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + j * iterAlloc C L Z n S.length
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 16000000 in
/-- **One round** of the chain. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C L Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hfit : Fits w (f + alloc C L Z n S.length))
    (y : Data (32 + KB C L Z)) (hy : Inv C L Z w x S f (y.regs ii) y)
    (hlt : y.regs ii < n * n + 1) :
    ∃ z, ExecWithin w (body C L Z) y z (iterTime C L Z n S.length) ∧
      Inv C L Z w x S f (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hst, hcur, hflo, hfhi, hmlo⟩ := hy
  set T := (stopIter (chainP O) (chainG O) S j).2 with hT
  have hTlen : T.length = S.length := length_stopIter_chain O S j
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hcur hflo hfhi
  have hjA : (j + 1) * iterAlloc C L Z n S.length ≤ (n * n + 1) * iterAlloc C L Z n S.length :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (j + 1) * iterAlloc C L Z n S.length =
      j * iterAlloc C L Z n S.length + iterAlloc C L Z n S.length := by ring
  have hal : alloc C L Z n S.length = (n * n + 1) * iterAlloc C L Z n S.length := rfl
  have hIA : iterAlloc C L Z n S.length = solTimeB C L Z n S.length +
      LastDerivedW.alloc C n (max S.length (n * n)) +
      ConjActW.alloc n (max S.length (n * n)) S.length := rfl
  have hIT : iterTime C L Z n S.length = solTimeB C L Z n S.length +
      LastDerivedW.time C n (max S.length (n * n)) +
      ConjActW.time n (max S.length (n * n)) S.length + 60 := rfl
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n + 1 ≤ (n * n + 1) * iterAlloc C L Z n S.length := by
      refine Nat.le_mul_of_pos_right _ ?_
      unfold iterAlloc solTimeB; omega
    omega
  by_cases hs : (stopIter (chainP O) (chainG O) S j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := chainP O) (g := chainG O) (a₀ := S) hs
    unfold body
    wram_exec [hst, h5, hj, h4]
    refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], ?_, ?_, by wram_simp [hF]; omega,
      by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmlo a ha⟩, by wram_simp⟩
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact hcur
  · -- running: SOL-NORM on the current list
    have hsf : (stopIter (chainP O) (chainG O) S j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    have hSi := sb_injective C L Z
    have s1 : spS (C := C) (L := L) (Z := Z) ≠ snn := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s2 : spS (C := C) (L := L) (Z := Z) ≠ sbeta := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s3 : spS (C := C) (L := L) (Z := Z) ≠ shalf := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s4 : spS (C := C) (L := L) (Z := Z) ≠ sfr := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s5 : snn (C := C) (L := L) (Z := Z) ≠ sbeta := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s6 : snn (C := C) (L := L) (Z := Z) ≠ shalf := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s7 : snn (C := C) (L := L) (Z := Z) ≠ sfr := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s8 : sbeta (C := C) (L := L) (Z := Z) ≠ shalf := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s9 : sbeta (C := C) (L := L) (Z := Z) ≠ sfr := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have s10 : shalf (C := C) (L := L) (Z := Z) ≠ sfr := fun e => by
      have := congrArg Fin.val (hSi e); simp at this
    have o1 : ∀ k, sb C L Z k ≠ nn := fun k => sb_ne C L Z k nn (by simp)
    have o2 : ∀ k, sb C L Z k ≠ beta := fun k => sb_ne C L Z k beta (by simp)
    have o3 : ∀ k, sb C L Z k ≠ half := fun k => sb_ne C L Z k half (by simp)
    have o4 : ∀ k, sb C L Z k ≠ frontier := fun k => sb_ne C L Z k frontier (by simp)
    have o5 : ∀ k, sb C L Z k ≠ cur := fun k => sb_ne C L Z k cur (by simp)
    have hsolT := solTime_le C L Z w T
    rw [hTlen] at hsolT
    unfold body
    wram_exec [hst, h5]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → y₁.regs q = y.regs q := by
      intro q hq
      have e1 : ∀ k, sb C L Z k ≠ q := fun k => sb_ne C L Z k q hq
      subst hy₁; wram_simp
    wram_call ((SolNormW.exec C L Z (y₁.comap (sb C L Z)) (n := n) (f := F) (S := T) hw
        (by show y₁.regs sbeta = radix w; subst hy₁; wram_simp [h2])
        (by show y₁.regs shalf = w / 2; subst hy₁; wram_simp [h3])
        (by show y₁.regs sfr = F; subst hy₁; wram_simp [hF])
        (by show y₁.regs snn = n; subst hy₁; wram_simp [h1])
        (by show PermListAt w y₁.mem (y₁.regs spS) T F; rw [em₁]; subst hy₁; wram_simp; exact hcur)
        (hfit.of_le (by omega))).rename hSi)
      with y₂ ⟨hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩
    have k₂ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → y₂.regs q = y₁.regs q :=
      fun q hq => hframe₂ q fun k => sb_ne C L Z k q hq
    obtain ⟨Pa, hPa⟩ : ∃ v, y₂.regs sres = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs sfr = v := ⟨_, rfl⟩
    have hans : OptListAt w y₂.mem Pa (solNorm O T) F₁ := by rw [← hPa, ← hF₁]; exact hout₂
    have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hhi₂' : F₁ ≤ F + SolNormW.solTime C L Z w T := by rw [← hF₁]; exact hhi₂
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have y₂c : ∀ q : Fin (32 + KB C L Z), q.val < 32 → y₂.regs q = y.regs q :=
      fun q hq => (k₂ q hq).trans (r₁ q hq)
    cases hsn : solNorm O T with
    | none =>
      rw [hsn] at hans
      obtain ⟨hPa1, hPa0⟩ := hans
      have hp : chainP O T = true := by unfold chainP; rw [hsn]; rfl
      have hnext := stopIter_succ_of_test (p := chainP O) (g := chainG O) (a₀ := S) hsf hp
      wram_exec [hPa, hF₁, hPa0, y₂c zero (by simp), h5, y₂c one (by simp), h4,
        y₂c ii (by simp), hj]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp; rw [y₂c pS (by simp), h0]
      · wram_simp; rw [y₂c nn (by simp), h1]
      · wram_simp; rw [y₂c beta (by simp), h2]
      · wram_simp; rw [y₂c half (by simp), h3]
      · wram_simp; rw [y₂c one (by simp), h4]
      · wram_simp; rw [y₂c zero (by simp), h5]
      · wram_simp; rw [y₂c kmax (by simp), h6]
      · rw [hnext]; wram_simp
      · rw [hnext]
        wram_simp
        rw [y₂c cur (by simp)]
        exact (hcur.mono_mem m₂).mono hlo₂'
      · wram_simp; rw [m₂ a (by omega), hmlo a ha]
    | some R =>
      rw [hsn] at hans
      obtain ⟨hPa1, hPa0, hR⟩ := hans
      have hp : chainP O T = false := by unfold chainP; rw [hsn]; rfl
      have hnext := stopIter_succ_of_not_test (p := chainP O) (g := chainG O) (a₀ := S) hsf hp
      obtain ⟨hRl, hAl⟩ := length_lastDerived_solNorm_le hsn
      rw [hTlen] at hRl hAl
      have hLDt := lastDerived_time_mono C n hRl
      have hLDa := lastDerived_alloc_mono C n hRl
      have hCAt := conjAct_time_mono n (t := S.length) hAl
      have hCAa := conjAct_alloc_mono n (t := S.length) hAl
      have fPa : Fits w (Pa + 1) := hfit.of_le (by omega)
      wram_exec [hPa, hF₁, hPa0, y₂c zero (by simp), h5, y₂c one (by simp), h4,
        y₂c nn (by simp), h1, y₂c beta (by simp), h2, y₂c half (by simp), h3]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      wram_call (LastDerivedW.exec C hw (y₃.comap (lb C L Z)) (n := n) (f := F₁) (X := R)
          (by show y₃.regs e4 = F₁; subst hy₃; wram_simp [hF₁])
          (by show y₃.regs e1 = n; subst hy₃; wram_simp [y₂c nn (by simp), h1])
          (by show y₃.regs e2 = radix w; subst hy₃; wram_simp [y₂c beta (by simp), h2])
          (by show y₃.regs e3 = w / 2; subst hy₃; wram_simp [y₂c half (by simp), h3])
          (by show PermListAt w y₃.mem (y₃.regs e0) R F₁; rw [em₃]; subst hy₃; wram_simp [hPa]
              exact hR)
          (hfit.of_le (by omega)))
        renamed (lb_injective C L Z) with y₄ ⟨⟨hA₄, hlo₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
      have k₄ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → y₄.regs q = y₃.regs q :=
        fun q hq => hout₄ q fun k => lb_ne C L Z k q hq
      obtain ⟨PA, hPA⟩ : ∃ v, y₄.regs e5 = v := ⟨_, rfl⟩
      obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs e4 = v := ⟨_, rfl⟩
      have hA₄' : PermListAt w y₄.mem PA (lastDerivedGens O R) F₂ := by
        rw [← hPA, ← hF₂]; exact hA₄
      have hlo₄' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
      have hhi₄' : F₂ ≤ F₁ + LastDerivedW.alloc C n R.length := by rw [← hF₂]; exact hhi₄
      have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
      have r₃ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → q ≠ pa → q ≠ frontier → q ≠ tg →
          q ≠ pR → y₃.regs q = y.regs q := by
        intro q hq d1 d2 d3 d4
        have d5 : q ≠ e0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
        have d6 : q ≠ e1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
        have d7 : q ≠ e2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
        have d8 : q ≠ e3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
        have d9 : q ≠ e4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
        rw [← y₂c q hq]; subst hy₃; wram_simp
      have y₄c : ∀ q : Fin (32 + KB C L Z), q.val < 32 → q ≠ pa → q ≠ frontier → q ≠ tg →
          q ≠ pR → y₄.regs q = y.regs q :=
        fun q hq d1 d2 d3 d4 => (k₄ q hq).trans (r₃ q hq d1 d2 d3 d4)
      have hcurv := y₄c cur (by simp) (by simp) (by simp) (by simp) (by simp)
      have hnnv := (y₄c nn (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1
      have honev := (y₄c one (by simp) (by simp) (by simp) (by simp) (by simp)).trans h4
      wram_exec [hPA, hF₂, hcurv, hnnv, honev]
      refine WP.name fun y₅ hy₅ => ?_
      have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
      have m₅ : ∀ a < F, y₅.mem a = y.mem a := fun a ha => by
        rw [em₅, m₄ a (by omega), m₂ a ha]
      wram_call (ConjActW.exec hw (y₅.comap (cb C L Z)) (n := n) (f := F₂) (M₀ := 1) (T := T)
          (A := lastDerivedGens O R)
          (by show y₅.regs e4 = F₂; subst hy₅; wram_simp [hF₂])
          (by show y₅.regs e2 = n; subst hy₅; wram_simp [hnnv])
          (by show y₅.regs e3 = 1; subst hy₅; wram_simp [honev])
          (by show PermListAt w y₅.mem (y₅.regs e0) T F₂
              have e : y₅.regs e0 = y.regs cur := by subst hy₅; wram_simp [hcurv]
              rw [e]; exact (hcur.mono_mem m₅).mono (by omega))
          (by show PermListAt w y₅.mem (y₅.regs e1) _ F₂
              have e : y₅.regs e1 = PA := by subst hy₅; wram_simp [hPA]
              rw [e, em₅]; exact hA₄')
          (hfit.of_le (by rw [hTlen]; omega)))
        renamed (cb_injective C L Z) with y₆ ⟨⟨hC₆, hlo₆, hhi₆, hmem₆, -, -, -, -⟩, hout₆⟩
      have k₆ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → y₆.regs q = y₅.regs q :=
        fun q hq => hout₆ q fun k => cb_ne C L Z k q hq
      obtain ⟨PC, hPC⟩ : ∃ v, y₆.regs e5 = v := ⟨_, rfl⟩
      obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs e4 = v := ⟨_, rfl⟩
      have hC₆' : PermListAt w y₆.mem PC (chainG O T) F₃ := by
        rw [← hPC, ← hF₃]
        have e : chainG O T = conjMap 1 (orbitLabels (lastDerivedGens O R))
            (htr (lastDerivedGens O R)) T := by
          unfold chainG; rw [hsn]; exact map_abAct_eq _ T
        rw [e]; exact hC₆
      have hlo₆' : F₂ ≤ F₃ := by
        have h1 : F₂ ≤ PC := by rw [← hPC]; exact hlo₆
        have h2 := hC₆'.1
        omega
      have hhi₆' : F₃ ≤ F₂ + ConjActW.alloc n (lastDerivedGens O R).length T.length := by
        rw [← hF₃]; exact hhi₆
      rw [hTlen] at hhi₆'
      have r₅ : ∀ q : Fin (32 + KB C L Z), q.val < 32 → q ≠ pa → q ≠ frontier → q ≠ tg →
          q ≠ pR → q ≠ pAb → y₆.regs q = y.regs q := by
        intro q hq d1 d2 d3 d4 d5
        rw [k₆ q hq, ← y₄c q hq d1 d2 d3 d4]
        have d6 : q ≠ e0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
        have d7 : q ≠ e1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
        have d8 : q ≠ e2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
        have d9 : q ≠ e3 := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
        have d10 : q ≠ e4 := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
        subst hy₅; wram_simp
      have hCAt' : ConjActW.time n (lastDerivedGens O R).length T.length ≤
          ConjActW.time n (max S.length (n * n)) S.length := by rw [hTlen]; exact hCAt
      have hiiv := r₅ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hone6 := (r₅ one (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans h4
      wram_exec [hPC, hF₃, hiiv, hj, hone6]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp
        rw [r₅ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h0]
      · wram_simp
        rw [r₅ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h1]
      · wram_simp
        rw [r₅ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h2]
      · wram_simp
        rw [r₅ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h3]
      · wram_simp; exact hone6
      · wram_simp
        rw [r₅ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h5]
      · wram_simp
        rw [r₅ kmax (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h6]
      · rw [hnext]
        wram_simp
        rw [r₅ stop (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hst]
        rfl
      · rw [hnext]
        wram_simp
        exact hC₆'
      · wram_simp
        rw [hmem₆ a (by omega), m₅ a (by omega), hmlo a ha]

/-- Raising the instruction bound. -/
private theorem ew_mono' {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

set_option maxHeartbeats 4000000 in
/-- **The radical chain.** With `S` (`PermListAt`, degree `n` in `nn`) at `pS` below the frontier
`f`, `radix w` and `w / 2` in `beta`, `half`, and `f + alloc C L Z n |S|` fitting a word, the
program writes `radImages O S` (`PermListAt`) at the address in `res`, within
`time C L Z n |S|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C L Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C L Z n S.length)) :
    ∃ y, ExecWithin w (program C L Z) x y (time C L Z n S.length) ∧
      PermListAt w y.mem (y.regs res) (radImages O S) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C L Z n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs nn = n ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C L Z n S.length = (n * n + 1) * iterAlloc C L Z n S.length := rfl
  have hpos : n * n + 1 ≤ (n * n + 1) * iterAlloc C L Z n S.length := by
    refine Nat.le_mul_of_pos_right _ ?_
    unfold iterAlloc solTimeB; omega
  have fk : Fits w (n * n + 1) := hfit.of_le (by omega)
  have fnn : Fits w (n * n) := hfit.of_le (by omega)
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hnn]
  refine WP.name fun x₁ hx₁ => ?_
  have hii₀ : x₁.regs ii = 0 := by subst hx₁; wram_simp
  have hI₀ : Inv C L Z w x S f (x₁.regs ii) x₁ := by
    rw [hii₀]
    subst hx₁
    refine ⟨by wram_simp, by wram_simp [hnn], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp, by wram_simp, by wram_simp [hnn], ?_, ?_, by wram_simp [hf]; omega,
      by wram_simp [hf]; simp, fun a _ => by wram_simp⟩
    · wram_simp; rfl
    · wram_simp
      show PermListAt w x.mem (x.regs pS) S (x.regs frontier)
      rw [hf]; exact hS
  obtain ⟨y, hy, hIy, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := kmax) (body := body C L Z) (w := w)
      (Inv C L Z w x S f) (fun y hy => hy.kmax_eq) (body_step C L Z hw x hfit) (by omega) hI₀
  rw [hii₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  wram_exec
  have hrad : radImages O S = (stopIter (chainP O) (chainG O) S (n * n + 1)).2 :=
    chainLoop_eq_stopIter O (n * n + 1) S
  refine ⟨?_, by wram_simp; exact hIy.fr_lo, by wram_simp; have := hIy.fr_hi; omega,
    fun a ha => by wram_simp; exact hIy.mem_lt a ha, by wram_simp; exact hIy.pS_eq,
    by wram_simp; exact hIy.nn_eq, by wram_simp; exact hIy.beta_eq,
    by wram_simp; exact hIy.half_eq⟩
  wram_simp
  rw [hrad]
  exact hIy.cur

set_option maxHeartbeats 2000000 in
/-- **The radical chain on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (gr : Fin (32 + KB C L Z) → Fin r)
    (hgr : gr.Injective) (x : Data r) {n f : ℕ} {S : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hfit : Fits w (f + alloc C L Z n S.length)) :
    ∃ y, ExecWithin w ((program C L Z).rename gr) x y (time C L Z n S.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (radImages O S) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C L Z n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧ y.regs (gr nn) = n ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C L Z hw (x.comap gr) hf hnn hbeta hhalf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- **The radical chain as a `CitedRun` contract** with the bound `time + alloc`. -/
theorem exec_citedRun {w : ℕ} (x : Data (32 + KB C L Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + (time C L Z n S.length + alloc C L Z n S.length))) :
    CitedRun w (program C L Z) x frontier [pS, nn, beta, half] f
      (time C L Z n S.length + alloc C L Z n S.length)
      fun y => PermListAt w y.mem (y.regs res) (radImages O S) (y.regs frontier) := by
  obtain ⟨y, hy, hout, hlo, hhi, hmem, hpS, hnn', hbeta', hhalf'⟩ :=
    exec C L Z hw x hf hnn hbeta hhalf hS (hfit.of_le (by omega))
  refine ⟨y, ew_mono' hy (by omega), hout, hlo, by omega, hmem, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hpS
  · rw [hnn', hnn]
  · rw [hbeta', hbeta]
  · rw [hhalf', hhalf]

end RadImagesW

end ShortestVectorLIP.WordRAM.KL90W
