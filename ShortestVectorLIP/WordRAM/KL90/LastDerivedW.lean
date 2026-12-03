import ShortestVectorLIP.WordRAM.KL90.DerivedW

/-!
# [KL90] toolkit on the word RAM (stage W1): inclusion tests and the derived series

Word-RAM (Level W) refinements of `subB`, `derivedIter` and `lastDerivedGens` of
`Algorithm/KL90/Basic.lean` and `Algorithm/KL90/NormalClosure.lean` (Luk93, (3.12)). The membership
oracle is a `MembershipCode O`. Every program computes its Level-F value exactly (same lists, same
order, same oracle calls). No result of the paper is proved here.

## Programs

* `SubBW C` (`C.r + 16` registers, the oracle in the first `C.r`): one oracle call per entry of `S`
  with the generators `T`, the conjunction of the answers: **`subB O S T`** as a flag. Nothing is
  allocated; the oracle's scratch lies above the frontier.
* `DerivedIterW C` (`16 + (16 + DerivedW.bk C)` registers): `k` (in a register) rounds of
  `DerivedW C`: **`derivedIter O X k`**.
* `LastDerivedW C` (`16 + (16 + DerivedW.bk C)` registers): `n² + 1` iterations with a stop flag;
  each running iteration computes `D = derivedGens O L` (`DerivedW`), the flags `trivB D` (`TrivBW`)
  and `subB O L D` (`SubBW`), and continues with `D` unless one of them is set:
  **`lastDerivedGens O X`**.

Level F: `stopIter p g a₀` (iterations with a stop flag) and `loop_eq_stopIter` (every loop of the
shape `loop (k + 1) a = if p a then a else loop k (g a)` is read off it).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: loops with a stop flag -/

section StopIter

variable {α : Type*}

/-- Iterations with a stop flag: after `j` iterations, whether the loop has stopped, and the
current value. -/
def stopIter (p : α → Bool) (g : α → α) (a₀ : α) : ℕ → Bool × α
  | 0 => (false, a₀)
  | j + 1 =>
    if (stopIter p g a₀ j).1 then stopIter p g a₀ j
    else if p (stopIter p g a₀ j).2 then (true, (stopIter p g a₀ j).2)
    else (false, g (stopIter p g a₀ j).2)

/-- A loop with fuel `K` is read off the iterations: the value if stopped, otherwise the loop with
the remaining fuel. -/
theorem loop_eq_stopIter_aux (p : α → Bool) (g : α → α) (loop : ℕ → α → α)
    (h0 : ∀ a, loop 0 a = a) (hs : ∀ k a, loop (k + 1) a = if p a then a else loop k (g a))
    (a₀ : α) (K : ℕ) :
    ∀ j ≤ K, loop K a₀ =
      if (stopIter p g a₀ j).1 then (stopIter p g a₀ j).2
      else loop (K - j) (stopIter p g a₀ j).2
  | 0, _ => by simp [stopIter]
  | j + 1, hj => by
    have ih := loop_eq_stopIter_aux p g loop h0 hs a₀ K j (by omega)
    by_cases h1 : (stopIter p g a₀ j).1 = true
    · have e : stopIter p g a₀ (j + 1) = stopIter p g a₀ j := by
        rw [stopIter.eq_2]; exact ite_eq_left h1
      rw [e, ite_eq_left h1]; rw [ite_eq_left h1] at ih; exact ih
    · rw [ite_eq_right h1] at ih
      have hK : K - j = (K - (j + 1)) + 1 := by omega
      rw [hK, hs] at ih
      by_cases h2 : p (stopIter p g a₀ j).2 = true
      · have e : stopIter p g a₀ (j + 1) = (true, (stopIter p g a₀ j).2) := by
          rw [stopIter.eq_2, ite_eq_right h1]; exact ite_eq_left h2
        rw [ite_eq_left h2] at ih
        rw [e]
        simpa using ih
      · have e : stopIter p g a₀ (j + 1) = (false, g (stopIter p g a₀ j).2) := by
          rw [stopIter.eq_2, ite_eq_right h1]; exact ite_eq_right h2
        rw [ite_eq_right h2] at ih
        rw [e]
        simpa using ih

/-- **A loop with a stop test** is the value after `K` iterations with a stop flag. -/
theorem loop_eq_stopIter (p : α → Bool) (g : α → α) (loop : ℕ → α → α)
    (h0 : ∀ a, loop 0 a = a) (hs : ∀ k a, loop (k + 1) a = if p a then a else loop k (g a))
    (a₀ : α) (K : ℕ) : loop K a₀ = (stopIter p g a₀ K).2 := by
  rw [loop_eq_stopIter_aux p g loop h0 hs a₀ K K le_rfl, Nat.sub_self]
  by_cases h : (stopIter p g a₀ K).1 = true
  · exact ite_eq_left h
  · rw [ite_eq_right h, h0]

/-- The iterations keep a property preserved by the step. -/
theorem stopIter_induction (p : α → Bool) (g : α → α) (a₀ : α) (P : α → Prop) (h0 : P a₀)
    (hs : ∀ a, P a → P (g a)) : ∀ j, P (stopIter p g a₀ j).2
  | 0 => h0
  | j + 1 => by
    have ih := stopIter_induction p g a₀ P h0 hs j
    rw [stopIter.eq_2]
    split_ifs
    · exact ih
    · exact ih
    · exact hs _ ih

/-- One iteration once stopped. -/
theorem stopIter_succ_of_stopped {p : α → Bool} {g : α → α} {a₀ : α} {j : ℕ}
    (h : (stopIter p g a₀ j).1 = true) : stopIter p g a₀ (j + 1) = stopIter p g a₀ j := by
  rw [stopIter.eq_2]; exact ite_eq_left h

/-- One iteration that stops. -/
theorem stopIter_succ_of_test {p : α → Bool} {g : α → α} {a₀ : α} {j : ℕ}
    (h : (stopIter p g a₀ j).1 = false) (hp : p (stopIter p g a₀ j).2 = true) :
    stopIter p g a₀ (j + 1) = (true, (stopIter p g a₀ j).2) := by
  rw [stopIter.eq_2, ite_eq_right (by rw [h]; decide)]; exact ite_eq_left hp

/-- One iteration that continues. -/
theorem stopIter_succ_of_not_test {p : α → Bool} {g : α → α} {a₀ : α} {j : ℕ}
    (h : (stopIter p g a₀ j).1 = false) (hp : p (stopIter p g a₀ j).2 = false) :
    stopIter p g a₀ (j + 1) = (false, g (stopIter p g a₀ j).2) := by
  rw [stopIter.eq_2, ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [hp]; decide)]

end StopIter

section LastDerivedF

variable (O : MembershipOracle) {n : ℕ}

/-- The stop test of `lastDerivedLoop`. -/
def ldTest (L : List (Equiv.Perm (Fin n))) : Bool :=
  trivB (derivedGens O L) || subB O L (derivedGens O L)

/-- The iterations of `lastDerivedLoop` with a stop flag. -/
def ldIter (X : List (Equiv.Perm (Fin n))) (j : ℕ) : Bool × List (Equiv.Perm (Fin n)) :=
  stopIter (ldTest O) (derivedGens O) X j

/-- **The last derived term** is the list after `n² + 1` iterations. -/
theorem lastDerivedGens_eq_ldIter (X : List (Equiv.Perm (Fin n))) :
    lastDerivedGens O X = (ldIter O X (n * n + 1)).2 :=
  loop_eq_stopIter (ldTest O) (derivedGens O) (lastDerivedLoop O) (fun _ => rfl)
    (fun _ _ => rfl) X _

/-- The lists of the iterations have at most `max |X| n²` entries. -/
theorem length_ldIter_le (X : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (ldIter O X j).2.length ≤ max X.length (n * n) :=
  stopIter_induction (ldTest O) (derivedGens O) X (fun L => L.length ≤ max X.length (n * n))
    (le_max_left _ _) (fun L _ => (length_derivedGens_le O L).trans (le_max_right _ _)) j

/-- The lists of the derived series have at most `max |X| n²` entries. -/
theorem length_derivedIter_le (X : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (derivedIter O X j).length ≤ max X.length (n * n) := by
  cases j with
  | zero => exact le_max_left _ _
  | succ j => exact (length_derivedGens_le O _).trans (le_max_right _ _)

/-- The sum of two flags vanishes iff neither is set. -/
theorem flags_add_eq_zero_iff (a b : Bool) :
    (if a = true then 1 else 0) + (if b = true then 1 else 0) = 0 ↔ (a || b) = false := by
  cases a <;> cases b <;> simp

end LastDerivedF

/-! ### Monotonicity of the costs of `NormalClosureW` and `DerivedW` -/

section Mono

variable {O : MembershipOracle}

/-- `NormalClosureW.time` is monotone in the lengths. -/
theorem NormalClosureW.time_mono (C : MembershipCode O) (n : ℕ) {a a' b b' : ℕ} (ha : a ≤ a')
    (hb : b ≤ b') : NormalClosureW.time C n a b ≤ NormalClosureW.time C n a' b' := by
  have h1 := OrderW.prune_time_mono C n hb
  have h2 := NclRoundW.time_mono C n ha (le_refl (n * n))
  have h3 : (n * n + 1) * (NclRoundW.time C n a (n * n) + 16 + 2) ≤
      (n * n + 1) * (NclRoundW.time C n a' (n * n) + 16 + 2) := Nat.mul_le_mul_left _ (by omega)
  unfold NormalClosureW.time NormalClosureW.iterTime
  omega

/-- `NormalClosureW.alloc` is monotone in the lengths. -/
theorem NormalClosureW.alloc_mono (C : MembershipCode O) (n : ℕ) {a a' b b' : ℕ} (ha : a ≤ a')
    (hb : b ≤ b') : NormalClosureW.alloc C n a b ≤ NormalClosureW.alloc C n a' b' := by
  have h1 := OrderW.prune_alloc_mono C n hb
  have h2 := NclRoundW.alloc_mono C n ha (le_refl (n * n))
  have h3 : (n * n + 1) * NclRoundW.alloc C n a (n * n) ≤
      (n * n + 1) * NclRoundW.alloc C n a' (n * n) := Nat.mul_le_mul_left _ h2
  unfold NormalClosureW.alloc NormalClosureW.iterAlloc
  omega

/-- `DerivedW.time` is monotone in the length. -/
theorem DerivedW.time_mono (C : MembershipCode O) (n : ℕ) {a a' : ℕ} (ha : a ≤ a') :
    DerivedW.time C n a ≤ DerivedW.time C n a' := by
  have h0 : a * a ≤ a' * a' := Nat.mul_le_mul ha ha
  have h1 := TableW.time_mono (le_refl n) h0
  have h2 := NormalClosureW.time_mono C n ha h0
  unfold DerivedW.time
  omega

/-- `DerivedW.alloc` is monotone in the length. -/
theorem DerivedW.alloc_mono (C : MembershipCode O) (n : ℕ) {a a' : ℕ} (ha : a ≤ a') :
    DerivedW.alloc C n a ≤ DerivedW.alloc C n a' := by
  have h0 : a * a ≤ a' * a' := Nat.mul_le_mul ha ha
  have h1 := TableW.alloc_mono (le_refl n) h0
  have h2 := NormalClosureW.alloc_mono C n ha h0
  unfold DerivedW.alloc
  omega

/-- `DerivedW` allocates at least one cell. -/
theorem DerivedW.one_le_alloc (C : MembershipCode O) (n a : ℕ) : 1 ≤ DerivedW.alloc C n a := by
  unfold DerivedW.alloc TableW.alloc; omega

end Mono

/-! ### `SubBW`: inclusion of generated subgroups -/

namespace SubBW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The oracle's generators register. -/
abbrev opS : Fin (C.r + 16) := Fin.castAdd 16 C.pS
/-- The oracle's element register. -/
abbrev opg : Fin (C.r + 16) := Fin.castAdd 16 C.pg
/-- The oracle's radix register. -/
abbrev obeta : Fin (C.r + 16) := Fin.castAdd 16 C.beta
/-- The oracle's half-width register. -/
abbrev ohalf : Fin (C.r + 16) := Fin.castAdd 16 C.half
/-- The oracle's frontier register. -/
abbrev ofr : Fin (C.r + 16) := Fin.castAdd 16 C.frontier
/-- The oracle's flag register. -/
abbrev oflag : Fin (C.r + 16) := Fin.castAdd 16 C.flag

/-- Input: the list `S` (`PermListAt`; preserved). -/
abbrev pS : Fin (C.r + 16) := ⟨C.r, by omega⟩
/-- Input: the generators `T` (`PermListAt`; preserved). -/
abbrev pT : Fin (C.r + 16) := ⟨C.r + 1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 16) := ⟨C.r + 2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 16) := ⟨C.r + 3, by omega⟩
/-- The frontier (preserved; the oracle's scratch lies above it). -/
abbrev frontier : Fin (C.r + 16) := ⟨C.r + 4, by omega⟩
/-- Output: `1` iff every entry of `S` lies in `⟨T⟩`. -/
abbrev flag : Fin (C.r + 16) := ⟨C.r + 5, by omega⟩
/-- The length of `S`. -/
abbrev len : Fin (C.r + 16) := ⟨C.r + 6, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (C.r + 16) := ⟨C.r + 7, by omega⟩
/-- The address of the current entry. -/
abbrev a : Fin (C.r + 16) := ⟨C.r + 8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 16) := ⟨C.r + 9, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 16) := ⟨C.r + 10, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (C.r + 16) := ⟨C.r + 11, by omega⟩
/-- The address of the first pointer of `S`. -/
abbrev pS1 : Fin (C.r + 16) := ⟨C.r + 12, by omega⟩

/-- One entry: ask the oracle whether it lies in `⟨T⟩`; clear the flag if not. -/
def body (C : MembershipCode O) : Code .standard (C.r + 16) := ram[
  a ← pS1 + kk; a ← *a; opS ← pT; opg ← a; obeta ← beta; ohalf ← half; ofr ← frontier;
  ⟪C.code.rename (Fin.castAdd 16)⟫; t ← oflag;
  if t = zero then [ flag ← zero ] else [ t ← t ]; kk ← kk + one ]

/-- All entries. -/
def loop (C : MembershipCode O) : Code .standard (C.r + 16) := .loop (.lt kk len) (body C)

/-- **Inclusion test** (`subB O S T`). -/
def program (C : MembershipCode O) : Code .standard (C.r + 16) := ram[
  one ← #1; zero ← #0; flag ← #1; len ← *pS; pS1 ← pS + one; kk ← #0; ⟪loop C⟫ ]

/-- The instruction bound of one entry, for degree `N` and `l = |T|`. -/
def bodyTime (C : MembershipCode O) (N l : ℕ) : ℕ := citedPolyBound C.c (N + l) + 14

/-- The instruction bound for degree `N`, `s = |S|` and `l = |T|`. -/
def time (C : MembershipCode O) (N s l : ℕ) : ℕ := s * (bodyTime C N l + 2) + 10

/-- The loop invariant after `k` entries. -/
structure Inv (C : MembershipCode O) (w : ℕ) (x : Data (C.r + 16)) {N : ℕ}
    (S T : List (Equiv.Perm (Fin N))) (f : ℕ) (k : ℕ) (y : Data (C.r + 16)) : Prop where
  pS_eq : y.regs pS = x.regs pS
  pT_eq : y.regs pT = x.regs pT
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  fr_eq : y.regs frontier = f
  len_eq : y.regs len = S.length
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  pS1_eq : y.regs pS1 = x.regs pS + 1
  mem_lt : ∀ c < f, y.mem c = x.mem c
  flag_eq : y.regs flag = if (S.take k).all (memB O T) = true then 1 else 0

/-- **One entry.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (C.r + 16)} {N f : ℕ}
    {S T : List (Equiv.Perm (Fin N))} (hS : PermListAt w x.mem (x.regs pS) S f)
    (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + citedPolyBound C.c (N + T.length))) (y : Data (C.r + 16))
    (hy : Inv C w x S T f (y.regs kk) y) (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C N T.length) ∧
      Inv C w x S T f (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpS, hpT, hbeta, hhalf, hfr, hlen, hone, hzero, hpS1, hmem, hflag⟩ := hy
  have hSf := hS.1
  have hPk : PermAt w y.mem (x.mem (x.regs pS + 1 + k)) S[k] f := (hS.2.2 k hlt).mono_mem hmem
  have hyk : y.mem (x.regs pS + 1 + k) = x.mem (x.regs pS + 1 + k) := hmem _ (by omega)
  have hfpk : Fits w (x.regs pS + 1 + k) := hfit.of_le (by omega)
  unfold body
  wram_exec [hpS1, hk, hyk, hpT, hbeta, hhalf, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have own₁ : ∀ i (hi : C.r + i < C.r + 16), 8 ≠ i →
      y₁.regs ⟨C.r + i, hi⟩ = y.regs ⟨C.r + i, hi⟩ := by
    intro i hi h₃
    subst hy₁
    have n₁ := PruneW.castAdd_ne_own C hi C.pS
    have n₂ := PruneW.castAdd_ne_own C hi C.pg
    have n₃ := PruneW.castAdd_ne_own C hi C.beta
    have n₄ := PruneW.castAdd_ne_own C hi C.half
    have n₅ := PruneW.castAdd_ne_own C hi C.frontier
    have n₆ : (⟨C.r + i, hi⟩ : Fin (C.r + 16)) ≠ a := fun h => h₃ (by
      have := congrArg Fin.val h; simp at this; omega)
    wram_simp
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ := PruneW.roles_ne C
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hT₁ : PermListAt w y₁.mem (y₁.regs (Fin.castAdd 16 C.pS)) T f := by
    have e : y₁.regs (Fin.castAdd 16 C.pS) = x.regs pT := by
      subst hy₁; wram_simp [d12.symm, d13.symm, d14.symm, d15.symm]
    rw [e, em₁]
    exact hT.mono_mem hmem
  have hσ₁ : PermAt w y₁.mem (y₁.regs (Fin.castAdd 16 C.pg)) S[k] f := by
    have e : y₁.regs (Fin.castAdd 16 C.pg) = x.mem (x.regs pS + 1 + k) := by
      subst hy₁; wram_simp [d23.symm, d24.symm, d25.symm]
    rw [e, em₁]
    exact hPk
  obtain ⟨y₂, hy₂, hout₂, -, -, hmem₂, -, hframe₂⟩ :=
    C.exec_rename (Fin.castAdd_injective C.r 16) y₁ hw
      (by subst hy₁; wram_simp [d34.symm, d35.symm])
      (by subst hy₁; wram_simp [d45.symm])
      (by subst hy₁; wram_simp) hT₁ hσ₁
      (by rw [PruneW.permListsSize_singleton]; exact hfit)
  refine WP.of_execWithin hy₂ ?_
  have hown₂ : ∀ i (hi : C.r + i < C.r + 16), 8 ≠ i →
      y₂.regs ⟨C.r + i, hi⟩ = y.regs ⟨C.r + i, hi⟩ :=
    fun i hi h => (hframe₂ _ (PruneW.castAdd_ne_own C hi)).trans (own₁ i hi h)
  have zero₂ : y₂.regs zero = 0 := (hown₂ 11 _ (by decide)).trans hzero
  have one₂ : y₂.regs one = 1 := (hown₂ 10 _ (by decide)).trans hone
  have kk₂ : y₂.regs kk = k := (hown₂ 7 _ (by decide)).trans hk
  have flag₂ : y₂.regs flag = y.regs flag := hown₂ 5 _ (by decide)
  have m₂ : ∀ c < f, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hTo : citedPolyBound C.c (permListsSize [T]) = citedPolyBound C.c (N + T.length) := by
    rw [PruneW.permListsSize_singleton]
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  have htake : (S.take (k + 1)).all (memB O T) = ((S.take k).all (memB O T) && memB O T S[k]) := by
    rw [List.take_succ_eq_append_getElem hlt, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
  cases hrun : O.run T S[k] with
  | none =>
    rw [hrun] at hout₂
    have hfl : y₂.regs oflag = 0 := hout₂
    have hmb : memB O T S[k] = false := by unfold memB; rw [hrun]; rfl
    wram_exec [hfl, zero₂, one₂, kk₂]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp [kk₂]⟩
    · wram_simp; exact (hown₂ 0 _ (by decide)).trans hpS
    · wram_simp; exact (hown₂ 1 _ (by decide)).trans hpT
    · wram_simp; exact (hown₂ 2 _ (by decide)).trans hbeta
    · wram_simp; exact (hown₂ 3 _ (by decide)).trans hhalf
    · wram_simp; exact (hown₂ 4 _ (by decide)).trans hfr
    · wram_simp; exact (hown₂ 6 _ (by decide)).trans hlen
    · wram_simp [one₂]
    · wram_simp [zero₂]
    · wram_simp; exact (hown₂ 12 _ (by decide)).trans hpS1
    · intro c hc
      wram_simp
      rw [m₂ c hc]
      exact hmem c hc
    · wram_simp [zero₂]
      rw [htake, hmb, Bool.and_false]
      rfl
  | some P =>
    rw [hrun] at hout₂
    have hfl : y₂.regs oflag = 1 := hout₂.1
    have hmb : memB O T S[k] = true := by unfold memB; rw [hrun]; rfl
    wram_exec [hfl, zero₂, one₂, kk₂]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp [kk₂]⟩
    · wram_simp; exact (hown₂ 0 _ (by decide)).trans hpS
    · wram_simp; exact (hown₂ 1 _ (by decide)).trans hpT
    · wram_simp; exact (hown₂ 2 _ (by decide)).trans hbeta
    · wram_simp; exact (hown₂ 3 _ (by decide)).trans hhalf
    · wram_simp; exact (hown₂ 4 _ (by decide)).trans hfr
    · wram_simp; exact (hown₂ 6 _ (by decide)).trans hlen
    · wram_simp [one₂]
    · wram_simp [zero₂]
    · wram_simp; exact (hown₂ 12 _ (by decide)).trans hpS1
    · intro c hc
      wram_simp
      rw [m₂ c hc]
      exact hmem c hc
    · wram_simp [flag₂, hflag]
      rw [htake, hmb, Bool.and_true]

/-- **Inclusion test.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, lists `S`, `T`
(degree `N`, `PermListAt`) at `pS`, `pT` below the frontier `f`, and
`f + citedPolyBound C.c (N + |T|)` fitting a word, the program sets `flag` to `1` if
`subB O S T` and to `0` otherwise, within `time C N |S| |T|` instructions. Memory below `f`, the
frontier and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 16)) {N f : ℕ}
    {S T : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + citedPolyBound C.c (N + T.length))) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length T.length) ∧
      y.regs flag = (if subB O S T = true then 1 else 0) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ y.regs frontier = f := by
  have hSf := hS.1
  have hSlen := hS.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fp : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hSlen]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hP : Inv C w x S T f (y.regs kk) y := by
    rw [hyk]
    subst hy
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hf], by wram_simp [hSlen], by wram_simp, by wram_simp, by wram_simp,
      fun c _ => by wram_simp, ?_⟩
    wram_simp
    simp
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := len) (body := body C)
    (Inv C w x S T f) (fun y hy => hy.len_eq) (body_step C hw hS hT hfit) (by omega) hP
  rw [hyk, Nat.sub_zero] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ?_, hIz.mem_lt, hIz.pS_eq, hIz.pT_eq, hIz.beta_eq,
    hIz.half_eq, hIz.fr_eq⟩
  rw [hIz.flag_eq, List.take_length]
  rfl

/-- **Inclusion test on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (C.r + 16) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {S T : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hfit : Fits w (f + citedPolyBound C.c (N + T.length))) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N S.length T.length) ∧
      y.regs (gr flag) = (if subB O S T = true then 1 else 0) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pS) = x.regs (gr pS) ∧ y.regs (gr pT) = x.regs (gr pT) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧ y.regs (gr frontier) = f ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hbeta hhalf hS hT hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `SubBW.time` is monotone. -/
theorem time_mono (C : MembershipCode O) {N N' s s' l l' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hl : l ≤ l') : time C N s l ≤ time C N' s' l' := by
  have h1 := membership_citedPolyBound_le C.c (show N + l ≤ N' + l' by omega)
  unfold time bodyTime
  gcongr

end SubBW

/-! ### `DerivedIterW`: the derived series -/

namespace DerivedIterW

variable {O : MembershipOracle}

/-- The size of the bank (all registers of `DerivedW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 16 + DerivedW.bk C

/-- The bank of `DerivedW`: register `j` is register `16 + j`. -/
def dbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

theorem dbank_injective (C : MembershipCode O) : (dbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [dbank] at this; exact Fin.ext (by omega)

theorem dbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    dbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [dbank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `X` (`PermListAt`, degree `n`; preserved). -/
abbrev pX : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (16 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨4, by omega⟩
/-- Output: the address of `derivedIter O X k`. -/
abbrev res : Fin (16 + M) := ⟨5, by omega⟩
/-- Input: the number `k` of steps (preserved). -/
abbrev kr : Fin (16 + M) := ⟨6, by omega⟩
/-- Loop index. -/
abbrev cc : Fin (16 + M) := ⟨7, by omega⟩
/-- The address of the current list. -/
abbrev pL : Fin (16 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨9, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `DerivedW.pX`. -/
abbrev e0 : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `DerivedW.nn`. -/
abbrev e1 : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `DerivedW.beta`. -/
abbrev e2 : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `DerivedW.half`. -/
abbrev e3 : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `DerivedW.frontier`. -/
abbrev e4 : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register `DerivedW.res`. -/
abbrev e5 : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩

end BRegs

/-- One step: the derived subgroup of the current list. -/
def body (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  e0 ← pL; e1 ← nn; e2 ← beta; e3 ← half; e4 ← frontier;
  ⟪(DerivedW.program C).rename (dbank C)⟫; pL ← e5; frontier ← e4; cc ← cc + one ]

/-- All steps. -/
def loop (C : MembershipCode O) : Code .standard (16 + bk C) := .loop (.lt cc kr) (body C)

/-- **The derived series** (`derivedIter O X k`). -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; pL ← pX; cc ← #0; ⟪loop C⟫; res ← pL ]

/-- The instruction bound of one step, for degree `n` and lists of at most `A` entries. -/
def iterTime (C : MembershipCode O) (n A : ℕ) : ℕ := DerivedW.time C n A + 10

/-- The instruction bound for degree `n`, `a = |X|` and `k` steps. -/
def time (C : MembershipCode O) (n a k : ℕ) : ℕ := k * (iterTime C n (max a (n * n)) + 2) + 6

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n a k : ℕ) : ℕ := k * DerivedW.alloc C n (max a (n * n))

/-- The loop invariant after `j` steps. -/
structure Inv (C : MembershipCode O) (w : ℕ) (x : Data (16 + bk C)) {n : ℕ}
    (X : List (Equiv.Perm (Fin n))) (f k A : ℕ) (j : ℕ) (y : Data (16 + bk C)) : Prop where
  keep : ∀ q : Fin (16 + bk C), q.val < 4 → y.regs q = x.regs q
  one_eq : y.regs one = 1
  kr_eq : y.regs kr = k
  lst : PermListAt w y.mem (y.regs pL) (derivedIter O X j) (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + j * DerivedW.alloc C n A
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 2000000 in
/-- **One step.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C))
    {n f k A : ℕ} {X : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hA : ∀ j, (derivedIter O X j).length ≤ A) (hfit : Fits w (f + k * DerivedW.alloc C n A))
    (y : Data (16 + bk C)) (hy : Inv C w x X f k A (y.regs cc) y) (hlt : y.regs cc < k) :
    ∃ z, ExecWithin w (body C) y z (iterTime C n A) ∧
      Inv C w x X f k A (y.regs cc + 1) z ∧ z.regs cc = y.regs cc + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs cc = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have ynn : y.regs nn = n := (hy.keep nn (by simp)).trans hnn
  have ybeta : y.regs beta = radix w := (hy.keep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hy.keep half (by simp)).trans hhalf
  have yone := hy.one_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ v, y.regs pL = v := ⟨_, rfl⟩
  have hFlo : f ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + j * DerivedW.alloc C n A := hF ▸ hy.fr_hi
  have hL : PermListAt w y.mem P (derivedIter O X j) F := by rw [← hP, ← hF]; exact hy.lst
  have hjA : (j + 1) * DerivedW.alloc C n A ≤ k * DerivedW.alloc C n A :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hAm := DerivedW.alloc_mono C n (hA j)
  have hTm := DerivedW.time_mono C n (hA j)
  have hA1 := DerivedW.one_le_alloc C n A
  have hk1 : k * 1 ≤ k * DerivedW.alloc C n A := Nat.mul_le_mul_left _ hA1
  have f1 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hP, ynn, ybeta, yhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (DerivedW.exec C hw (y₁.comap (dbank C)) (n := n) (f := F) (X := derivedIter O X j)
      (by show y₁.regs e4 = F; subst hy₁; wram_simp)
      (by show y₁.regs e1 = n; subst hy₁; wram_simp)
      (by show y₁.regs e2 = radix w; subst hy₁; wram_simp)
      (by show y₁.regs e3 = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs e0) _ F; subst hy₁; wram_simp; exact hL)
      (hfit.of_le (by omega)))
    renamed (dbank_injective C) with y₂ ⟨⟨hD₂, hlo₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs e5 = v := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ v, y₂.regs e4 = v := ⟨_, rfl⟩
  have hD₂' : PermListAt w y₂.mem R (derivedIter O X (j + 1)) F' := by
    rw [← hR, ← hF']; exact hD₂
  have hF'lo : F ≤ F' := by rw [← hF']; exact hlo₂
  have hF'hi : F' ≤ F + DerivedW.alloc C n (derivedIter O X j).length := by
    rw [← hF']; exact hfr₂
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => dbank_ne C k q hq
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp [yone]
  have y₂cc : y₂.regs cc = j := by rw [k₂ cc (by simp)]; subst hy₁; wram_simp [hj]
  have hfin : F' ≤ f + (j + 1) * DerivedW.alloc C n A := by rw [Nat.add_mul, Nat.one_mul]; omega
  wram_exec [hR, hF', y₂one, y₂cc]
  refine ⟨by unfold iterTime; omega, ⟨fun q hq => ?_, by wram_simp [y₂one], ?_, ?_,
    by wram_simp; omega, by wram_simp; exact hfin, fun a ha => ?_⟩, by wram_simp⟩
  · have n1 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have n2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have n3 : q ≠ pL := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have n4 : q ≠ e0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have n5 : q ≠ e1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have n6 : q ≠ e2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have n7 : q ≠ e3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have n8 : q ≠ e4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    wram_simp
    rw [k₂ q (by omega)]
    subst hy₁; wram_simp
    exact hy.keep q hq
  · wram_simp
    rw [k₂ kr (by simp)]
    subst hy₁; wram_simp
    exact hy.kr_eq
  · wram_simp
    exact hD₂'
  · wram_simp
    rw [hmem₂ a (by omega), em₁]
    exact hy.mem_lt a ha

set_option maxHeartbeats 2000000 in
/-- **The derived series.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `X`
(degree `n`) at `pX` below the frontier `f`, `n` in `nn`, `k` in `kr`, and `f + alloc C n |X| k`
fitting a word, the program leaves in `res` the address of `derivedIter O X k` (`PermListAt`; for
`k = 0` this is `X` itself), within `time C n |X| k` instructions. Memory below `f` and the inputs
are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {n f k : ℕ}
    {X : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hk : x.regs kr = k)
    (hX : PermListAt w x.mem (x.regs pX) X f) (hfit : Fits w (f + alloc C n X.length k)) :
    ∃ y, ExecWithin w (program C) x y (time C n X.length k) ∧
      PermListAt w y.mem (y.regs res) (derivedIter O X k) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n X.length k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pX = x.regs pX ∧ y.regs nn = n ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs kr = k := by
  have hal : alloc C n X.length k = k * DerivedW.alloc C n (max X.length (n * n)) := rfl
  have hXf := hX.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y hy => ?_
  have hyc : y.regs cc = 0 := by subst hy; wram_simp
  have hI₀ : Inv C w x X f k (max X.length (n * n)) (y.regs cc) y := by
    rw [hyc]
    subst hy
    refine ⟨fun q hq => ?_, by wram_simp, by wram_simp [hk], ?_, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, fun a _ => by wram_simp⟩
    · have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have n2 : q ≠ pL := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      have n3 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      wram_simp
    · wram_simp [hf]
      exact hX
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := cc) (limit := kr) (body := body C)
    (Inv C w x X f k (max X.length (n * n))) (fun y hy => hy.kr_eq)
    (body_step C hw x hnn hbeta hhalf (length_derivedIter_le O X) (by rw [← hal]; exact hfit))
    (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  wram_exec
  refine ⟨by wram_simp; exact hIz.lst, by wram_simp; exact hIz.fr_lo,
    by wram_simp; rw [hal]; exact hIz.fr_hi, fun a ha => by wram_simp [hIz.mem_lt a ha],
    by wram_simp [hIz.keep pX (by simp)], by wram_simp [hIz.keep nn (by simp), hnn],
    by wram_simp [hIz.keep beta (by simp), hbeta], by wram_simp [hIz.keep half (by simp), hhalf],
    by wram_simp [hIz.kr_eq]⟩

/-- **The derived series on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n f k : ℕ} {X : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hk : x.regs (gr kr) = k) (hX : PermListAt w x.mem (x.regs (gr pX)) X f)
    (hfit : Fits w (f + alloc C n X.length k)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n X.length k) ∧
      PermListAt w y.mem (y.regs (gr res)) (derivedIter O X k) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C n X.length k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pX) = x.regs (gr pX) ∧ y.regs (gr nn) = n ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧ y.regs (gr kr) = k ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hbeta hhalf hk hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end DerivedIterW

/-! ### `LastDerivedW`: the last nontrivial term of the derived series -/

namespace LastDerivedW

variable {O : MembershipOracle}

/-- The size of the shared bank (all registers of `DerivedW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 16 + DerivedW.bk C

/-- The bank of `DerivedW`: register `j` is register `16 + j`. -/
def dbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

/-- The bank of `SubBW`: register `j` is register `16 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (C.r + 16)) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk DerivedW.bk NormalClosureW.bk; omega⟩

/-- The bank of `TrivBW`: register `j` is register `16 + j`. -/
def vbank (C : MembershipCode O) (j : Fin 16) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

theorem dbank_injective (C : MembershipCode O) : (dbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [dbank] at this; exact Fin.ext (by omega)

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem vbank_injective (C : MembershipCode O) : (vbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [vbank] at this; exact Fin.ext (by omega)

theorem dbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    dbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [dbank] at this; omega

theorem sbank_ne (C : MembershipCode O) (j : Fin (C.r + 16)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

theorem vbank_ne (C : MembershipCode O) (j : Fin 16) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    vbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [vbank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `X` (`PermListAt`, degree `n`; preserved). -/
abbrev pX : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (16 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨4, by omega⟩
/-- Output: the address of `lastDerivedGens O X`. -/
abbrev res : Fin (16 + M) := ⟨5, by omega⟩
/-- Loop index. -/
abbrev cc : Fin (16 + M) := ⟨6, by omega⟩
/-- The number `n² + 1` of iterations. -/
abbrev kk : Fin (16 + M) := ⟨7, by omega⟩
/-- The stop flag. -/
abbrev dn : Fin (16 + M) := ⟨8, by omega⟩
/-- The address of the current list. -/
abbrev pL : Fin (16 + M) := ⟨9, by omega⟩
/-- The address of its derived subgroup. -/
abbrev pD : Fin (16 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + M) := ⟨13, by omega⟩
/-- The flag `trivB D`, then the sum of both flags. -/
abbrev fa : Fin (16 + M) := ⟨14, by omega⟩
/-- The flag `subB O L D`. -/
abbrev fb : Fin (16 + M) := ⟨15, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `DerivedW.pX`, `TrivBW.pL`. -/
abbrev e0 : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `DerivedW.nn`, `TrivBW.nn`. -/
abbrev e1 : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `DerivedW.beta`, `TrivBW.flag`. -/
abbrev e2 : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `DerivedW.half`. -/
abbrev e3 : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `DerivedW.frontier`. -/
abbrev e4 : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register `DerivedW.res`. -/
abbrev e5 : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩
/-- Bank register `SubBW.pS`. -/
abbrev sS : Fin (16 + bk C) := ⟨16 + C.r, by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩
/-- Bank register `SubBW.pT`. -/
abbrev sT : Fin (16 + bk C) :=
  ⟨16 + (C.r + 1), by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩
/-- Bank register `SubBW.beta`. -/
abbrev sBeta : Fin (16 + bk C) :=
  ⟨16 + (C.r + 2), by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩
/-- Bank register `SubBW.half`. -/
abbrev sHalf : Fin (16 + bk C) :=
  ⟨16 + (C.r + 3), by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩
/-- Bank register `SubBW.frontier`. -/
abbrev sFr : Fin (16 + bk C) :=
  ⟨16 + (C.r + 4), by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩
/-- Bank register `SubBW.flag`. -/
abbrev sFlag : Fin (16 + bk C) :=
  ⟨16 + (C.r + 5), by unfold bk DerivedW.bk NormalClosureW.bk; omega⟩

end BRegs

/-- One iteration: unless stopped, `D = derivedGens O L`, the flags `trivB D` and `subB O L D`;
stop if one is set, otherwise continue with `D`. -/
def body (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  if dn = zero then [
    e0 ← pL; e1 ← nn; e2 ← beta; e3 ← half; e4 ← frontier;
    ⟪(DerivedW.program C).rename (dbank C)⟫; pD ← e5; frontier ← e4;
    e0 ← pD; e1 ← nn; ⟪TrivBW.program.rename (vbank C)⟫; fa ← e2;
    sS ← pL; sT ← pD; sBeta ← beta; sHalf ← half; sFr ← frontier;
    ⟪(SubBW.program C).rename (sbank C)⟫; fb ← sFlag; fa ← fa + fb;
    if fa = zero then [ pL ← pD ] else [ dn ← one ] ] else [ t ← t ];
  cc ← cc + one ]

/-- All iterations. -/
def loop (C : MembershipCode O) : Code .standard (16 + bk C) := .loop (.lt cc kk) (body C)

/-- **The last nontrivial term of the derived series** (`lastDerivedGens O X`): `n² + 1`
iterations with a stop flag, from `X`. -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; zero ← #0; pL ← pX; kk ← nn * nn; kk ← kk + one; dn ← #0; cc ← #0; ⟪loop C⟫;
  res ← pL ]

/-- The instruction bound of one iteration, for degree `n` and lists of at most `A` entries. -/
def iterTime (C : MembershipCode O) (n A : ℕ) : ℕ :=
  DerivedW.time C n A + TrivBW.time n (n * n) + SubBW.time C n A (n * n) + 40

/-- The cells of one iteration. -/
def iterAlloc (C : MembershipCode O) (n A : ℕ) : ℕ := DerivedW.alloc C n A

/-- The instruction bound for degree `n` and `a = |X|`. -/
def time (C : MembershipCode O) (n a : ℕ) : ℕ :=
  (n * n + 1) * (iterTime C n (max a (n * n)) + 2) + 12

/-- The cells used above the frontier (the last iteration's tests use scratch above the lists). -/
def alloc (C : MembershipCode O) (n a : ℕ) : ℕ :=
  (n * n + 1) * iterAlloc C n (max a (n * n)) + n * n * n + citedPolyBound C.c (n + n * n)

/-- The loop invariant after `j` iterations. -/
structure Inv (C : MembershipCode O) (w : ℕ) (x : Data (16 + bk C)) {n : ℕ}
    (X : List (Equiv.Perm (Fin n))) (f A : ℕ) (j : ℕ) (y : Data (16 + bk C)) : Prop where
  keep : ∀ q : Fin (16 + bk C), q.val < 4 → y.regs q = x.regs q
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kk_eq : y.regs kk = n * n + 1
  dn_eq : y.regs dn = if (ldIter O X j).1 then 1 else 0
  lst : PermListAt w y.mem (y.regs pL) (ldIter O X j).2 (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + j * iterAlloc C n A
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 8000000 in
/-- **One iteration.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C))
    {n f A : ℕ} {X : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hA : ∀ j, (ldIter O X j).2.length ≤ A)
    (hfit : Fits w (f + (n * n + 1) * iterAlloc C n A + n * n * n +
      citedPolyBound C.c (n + n * n)))
    (y : Data (16 + bk C)) (hy : Inv C w x X f A (y.regs cc) y) (hlt : y.regs cc < n * n + 1) :
    ∃ z, ExecWithin w (body C) y z (iterTime C n A) ∧
      Inv C w x X f A (y.regs cc + 1) z ∧ z.regs cc = y.regs cc + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs cc = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have ynn : y.regs nn = n := (hy.keep nn (by simp)).trans hnn
  have ybeta : y.regs beta = radix w := (hy.keep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hy.keep half (by simp)).trans hhalf
  have yzero := hy.zero_eq
  have yone := hy.one_eq
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hFlo : f ≤ F := hF ▸ hy.fr_lo
  have hFhi : F ≤ f + j * iterAlloc C n A := hF ▸ hy.fr_hi
  have hjA : (j + 1) * iterAlloc C n A ≤ (n * n + 1) * iterAlloc C n A :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hjA
  have hexp : (j + 1) * iterAlloc C n A = j * iterAlloc C n A + iterAlloc C n A := by ring
  have hA1 : 1 ≤ iterAlloc C n A := DerivedW.one_le_alloc C n A
  have hA2 : (n * n + 1) * 1 ≤ (n * n + 1) * iterAlloc C n A := Nat.mul_le_mul_left _ hA1
  have f1 : Fits w (j + 1) := hfit.of_le (by omega)
  by_cases hd : (ldIter O X j).1 = true
  · -- stopped: nothing but the index
    have hdn : y.regs dn = 1 := by rw [hy.dn_eq, ite_eq_left hd]
    have e : ldIter O X (j + 1) = ldIter O X j := stopIter_succ_of_stopped hd
    unfold body
    refine WP.exists_execWithin ?_
    wram_exec [hdn, yzero, yone, hj]
    refine ⟨by unfold iterTime; omega, ⟨fun q hq => ?_, by wram_simp [yone],
      by wram_simp [yzero], by wram_simp [hy.kk_eq], by wram_simp [e, hy.dn_eq], ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp [hy.mem_lt a ha]⟩, by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
      have n2 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      wram_simp
      exact hy.keep q hq
    · wram_simp
      rw [e]
      exact hy.lst
  · -- running
    have hd' : (ldIter O X j).1 = false := by simpa using hd
    have hdn : y.regs dn = 0 := by rw [hy.dn_eq, ite_eq_right hd]
    obtain ⟨P, hP⟩ : ∃ v, y.regs pL = v := ⟨_, rfl⟩
    obtain ⟨L, hLdef⟩ : ∃ L, (ldIter O X j).2 = L := ⟨_, rfl⟩
    have hLA : L.length ≤ A := hLdef ▸ hA j
    have hL : PermListAt w y.mem P L F := by rw [← hP, ← hF, ← hLdef]; exact hy.lst
    have hDlen : (derivedGens O L).length ≤ n * n := length_derivedGens_le O L
    have hAm := DerivedW.alloc_mono C n hLA
    have hTm₁ := DerivedW.time_mono C n hLA
    have hTm₂ := TrivBW.time_mono (le_refl n) hDlen
    have hTm₃ := SubBW.time_mono C (le_refl n) hLA hDlen
    have hDn : (derivedGens O L).length * n ≤ n * n * n := Nat.mul_le_mul_right n hDlen
    have hcp := membership_citedPolyBound_le C.c (show n + (derivedGens O L).length ≤
      n + n * n by omega)
    have hIA : iterAlloc C n A = DerivedW.alloc C n A := rfl
    have h3 : Fits w 3 := by
      unfold Fits
      calc 3 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    unfold body
    refine WP.exists_execWithin ?_
    wram_exec [hdn, yzero, hP, ynn, ybeta, yhalf, hF]
    -- the derived subgroup
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (DerivedW.exec C hw (y₁.comap (dbank C)) (n := n) (f := F) (X := L)
        (by show y₁.regs e4 = F; subst hy₁; wram_simp)
        (by show y₁.regs e1 = n; subst hy₁; wram_simp)
        (by show y₁.regs e2 = radix w; subst hy₁; wram_simp)
        (by show y₁.regs e3 = w / 2; subst hy₁; wram_simp)
        (by show PermListAt w y₁.mem (y₁.regs e0) _ F; subst hy₁; wram_simp; exact hL)
        (hfit.of_le (by omega)))
      renamed (dbank_injective C) with y₂ ⟨⟨hD₂, hlo₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
    obtain ⟨R, hR⟩ : ∃ v, y₂.regs e5 = v := ⟨_, rfl⟩
    obtain ⟨F', hF'⟩ : ∃ v, y₂.regs e4 = v := ⟨_, rfl⟩
    have hD₂' : PermListAt w y₂.mem R (derivedGens O L) F' := by rw [← hR, ← hF']; exact hD₂
    have hF'lo : F ≤ F' := by rw [← hF']; exact hlo₂
    have hF'hi : F' ≤ F + DerivedW.alloc C n L.length := by rw [← hF']; exact hfr₂
    have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun k => dbank_ne C k q hq
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have y₂nn : y₂.regs nn = n := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [ynn]
    have hL₂ : PermListAt w y₂.mem P L F' := (hL.mono_mem m₂).mono hF'lo
    wram_exec [hR, hF', y₂nn]
    -- the triviality test
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (TrivBW.exec (y₃.comap (vbank C)) (N := n) (f := F') (L := derivedGens O L)
        (by show PermListAt w y₃.mem (y₃.regs e0) _ F'; subst hy₃; wram_simp; exact hD₂')
        (by show y₃.regs e1 = n; subst hy₃; wram_simp)
        (hfit.of_le (by omega)))
      renamed (vbank_injective C) with y₄ ⟨⟨hfl₄, hmem₄, -, -⟩, hout₄⟩
    have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
      fun q hq => hout₄ q fun k => vbank_ne C k q hq
    have em₄ : y₄.mem = y₂.mem := by rw [← em₃]; exact hmem₄
    have hfl₄' : y₄.regs e2 = if trivB (derivedGens O L) = true then 1 else 0 := hfl₄
    have y₄pL : y₄.regs pL = P := by
      rw [k₄ pL (by simp)]; subst hy₃; wram_simp
      rw [k₂ pL (by simp)]; subst hy₁; wram_simp [hP]
    have y₄pD : y₄.regs pD = R := by rw [k₄ pD (by simp)]; subst hy₃; wram_simp
    have y₄fr : y₄.regs frontier = F' := by rw [k₄ frontier (by simp)]; subst hy₃; wram_simp
    have y₄beta : y₄.regs beta = radix w := by
      rw [k₄ beta (by simp)]; subst hy₃; wram_simp
      rw [k₂ beta (by simp)]; subst hy₁; wram_simp [ybeta]
    have y₄half : y₄.regs half = w / 2 := by
      rw [k₄ half (by simp)]; subst hy₃; wram_simp
      rw [k₂ half (by simp)]; subst hy₁; wram_simp [yhalf]
    wram_exec [hfl₄', y₄pL, y₄pD, y₄beta, y₄half, y₄fr]
    -- the inclusion test
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    wram_call (SubBW.exec C hw (y₅.comap (sbank C)) (N := n) (f := F') (S := L)
        (T := derivedGens O L)
        (by show y₅.regs sFr = F'; subst hy₅; wram_simp)
        (by show y₅.regs sBeta = radix w; subst hy₅; wram_simp)
        (by show y₅.regs sHalf = w / 2; subst hy₅; wram_simp)
        (by show PermListAt w y₅.mem (y₅.regs sS) L F'; subst hy₅; wram_simp
            rw [em₄]; exact hL₂)
        (by show PermListAt w y₅.mem (y₅.regs sT) _ F'; subst hy₅; wram_simp
            rw [em₄]; exact hD₂')
        (hfit.of_le (by omega)))
      renamed (sbank_injective C) with y₆ ⟨⟨hfl₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
    have k₆ : ∀ q : Fin (16 + bk C), q.val < 16 → y₆.regs q = y₅.regs q :=
      fun q hq => hout₆ q fun k => sbank_ne C k q hq
    have m₆ : ∀ a < F', y₆.mem a = y₂.mem a := fun a ha => by rw [hmem₆ a ha, em₅, em₄]
    have hfl₆' : y₆.regs sFlag = if subB O L (derivedGens O L) = true then 1 else 0 := hfl₆
    -- the registers of the loop, through the three calls
    have back : ∀ q : Fin (16 + bk C), q.val < 16 → q ≠ pD → q ≠ frontier → q ≠ fa →
        y₆.regs q = y.regs q := by
      intro q hq h1 h2 h3
      have n0 : q ≠ e0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have n1 : q ≠ e1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have n2 : q ≠ e2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      have n3 : q ≠ e3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
      have n4 : q ≠ e4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
      have s0 : q ≠ sS := Fin.ne_of_val_ne (by show q.val ≠ 16 + C.r; omega)
      have s1 : q ≠ sT := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 1); omega)
      have s2 : q ≠ sBeta := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 2); omega)
      have s3 : q ≠ sHalf := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 3); omega)
      have s4 : q ≠ sFr := Fin.ne_of_val_ne (by show q.val ≠ 16 + (C.r + 4); omega)
      rw [k₆ q hq]; subst hy₅; wram_simp
      rw [k₄ q hq]; subst hy₃; wram_simp
      rw [k₂ q hq]; subst hy₁; wram_simp
    have y₆fa : y₆.regs fa = if trivB (derivedGens O L) = true then 1 else 0 := by
      rw [k₆ fa (by simp)]; subst hy₅; wram_simp
    have y₆pD : y₆.regs pD = R := by rw [k₆ pD (by simp)]; subst hy₅; wram_simp [y₄pD]
    have y₆fr : y₆.regs frontier = F' := by rw [k₆ frontier (by simp)]; subst hy₅; wram_simp [y₄fr]
    have y₆zero : y₆.regs zero = 0 := by rw [back zero (by simp) (by simp) (by simp) (by simp), yzero]
    have y₆one : y₆.regs one = 1 := by rw [back one (by simp) (by simp) (by simp) (by simp), yone]
    have y₆cc : y₆.regs cc = j := by rw [back cc (by simp) (by simp) (by simp) (by simp), hj]
    have y₆pL : y₆.regs pL = P := by rw [back pL (by simp) (by simp) (by simp) (by simp), hP]
    have y₆dn : y₆.regs dn = 0 := by rw [back dn (by simp) (by simp) (by simp) (by simp), hdn]
    have y₆kk : y₆.regs kk = n * n + 1 := by
      rw [back kk (by simp) (by simp) (by simp) (by simp), hy.kk_eq]
    obtain ⟨va, hva⟩ : ∃ v, (if trivB (derivedGens O L) = true then 1 else 0) = v := ⟨_, rfl⟩
    obtain ⟨vb, hvb⟩ : ∃ v, (if subB O L (derivedGens O L) = true then 1 else 0) = v := ⟨_, rfl⟩
    have hsum : va + vb = 0 ↔ ldTest O L = false := by
      rw [← hva, ← hvb]; exact flags_add_eq_zero_iff _ _
    have hva1 : va ≤ 1 := by rw [← hva]; split <;> omega
    have hvb1 : vb ≤ 1 := by rw [← hvb]; split <;> omega
    have fab : Fits w (va + vb) := h3.of_le (by omega)
    rw [hva] at y₆fa
    rw [hvb] at hfl₆'
    have hfin : F' ≤ f + (j + 1) * iterAlloc C n A := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hkeep : ∀ q : Fin (16 + bk C), q.val < 4 → y₆.regs q = x.regs q := fun q hq => by
      rw [back q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 10; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))
        (Fin.ne_of_val_ne (by show q.val ≠ 14; omega))]
      exact hy.keep q hq
    have hmemf : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
      rw [m₆ a (by omega), m₂ a (by omega)]; exact hy.mem_lt a ha
    wram_exec [hfl₆', y₆fa, y₆zero, y₆pD, y₆one, y₆cc]
    · -- neither flag: continue with `D`
      have hp : ldTest O L = false := hsum.1 hc
      have e : ldIter O X (j + 1) = (false, derivedGens O L) := by
        show stopIter (ldTest O) (derivedGens O) X (j + 1) = _
        have := stopIter_succ_of_not_test (p := ldTest O) (g := derivedGens O) (a₀ := X) hd'
          (by rw [show (stopIter (ldTest O) (derivedGens O) X j).2 = L from hLdef]; exact hp)
        rw [this]
        show (false, derivedGens O (ldIter O X j).2) = _
        rw [hLdef]
      refine ⟨by unfold iterTime; omega, ⟨fun q hq => ?_, by wram_simp [y₆one],
        by wram_simp [y₆zero], by wram_simp [y₆kk], ?_, ?_, by wram_simp [y₆fr]; omega,
        by wram_simp [y₆fr]; exact hfin, fun a ha => by wram_simp; exact hmemf a ha⟩,
        by wram_simp [y₆cc]⟩
      · have n1 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
        have n2 : q ≠ pL := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
        have n3 : q ≠ fa := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        have n4 : q ≠ fb := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
        wram_simp
        exact hkeep q hq
      · wram_simp [y₆dn]
        rw [e]
        rfl
      · wram_simp [y₆fr]
        rw [e]
        exact hD₂'.mono_mem m₆
    · -- a flag is set: stop with `L`
      have hp : ldTest O L = true := by
        rcases h : ldTest O L
        · exact absurd (hsum.2 h) hc
        · rfl
      have e : ldIter O X (j + 1) = (true, L) := by
        show stopIter (ldTest O) (derivedGens O) X (j + 1) = _
        have := stopIter_succ_of_test (p := ldTest O) (g := derivedGens O) (a₀ := X) hd'
          (by rw [show (stopIter (ldTest O) (derivedGens O) X j).2 = L from hLdef]; exact hp)
        rw [this]
        show (true, (ldIter O X j).2) = _
        rw [hLdef]
      refine ⟨by unfold iterTime; omega, ⟨fun q hq => ?_, by wram_simp [y₆one],
        by wram_simp [y₆zero], by wram_simp [y₆kk], ?_, ?_, by wram_simp [y₆fr]; omega,
        by wram_simp [y₆fr]; exact hfin, fun a ha => by wram_simp; exact hmemf a ha⟩,
        by wram_simp [y₆cc]⟩
      · have n1 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
        have n2 : q ≠ dn := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
        have n3 : q ≠ fa := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        have n4 : q ≠ fb := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
        wram_simp
        exact hkeep q hq
      · wram_simp [y₆one]
        rw [e]
        rfl
      · wram_simp [y₆fr, y₆pL]
        rw [e]
        exact (hL₂.mono_mem fun a ha => (m₆ a ha))

set_option maxHeartbeats 2000000 in
/-- **The last nontrivial term of the derived series.** For `w ≥ 2`, the radix in `beta`, `w / 2`
in `half`, generators `X` (degree `n`) at `pX` below the frontier `f`, `n` in `nn`, and
`f + alloc C n |X|` fitting a word, the program leaves in `res` the address of
`lastDerivedGens O X` (`PermListAt`; possibly `X` itself), within `time C n |X|` instructions.
Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {n f : ℕ}
    {X : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hX : PermListAt w x.mem (x.regs pX) X f) (hfit : Fits w (f + alloc C n X.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n X.length) ∧
      PermListAt w y.mem (y.regs res) (lastDerivedGens O X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pX = x.regs pX ∧ y.regs nn = n ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C n X.length = (n * n + 1) * iterAlloc C n (max X.length (n * n)) +
      n * n * n + citedPolyBound C.c (n + n * n) := rfl
  have hA1 : 1 ≤ iterAlloc C n (max X.length (n * n)) := DerivedW.one_le_alloc C n _
  have hA2 : (n * n + 1) * 1 ≤ (n * n + 1) * iterAlloc C n (max X.length (n * n)) :=
    Nat.mul_le_mul_left _ hA1
  have fn : Fits w (n * n) := hfit.of_le (by omega)
  have fn1 : Fits w (n * n + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hnn]
  refine WP.name fun y hy => ?_
  have hyc : y.regs cc = 0 := by subst hy; wram_simp
  have hI₀ : Inv C w x X f (max X.length (n * n)) (y.regs cc) y := by
    rw [hyc]
    subst hy
    refine ⟨fun q hq => ?_, by wram_simp, by wram_simp, by wram_simp, ?_, ?_,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a _ => by wram_simp⟩
    · have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n2 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have n3 : q ≠ pL := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have n4 : q ≠ kk := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n5 : q ≠ dn := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      have n6 : q ≠ cc := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      wram_simp
    · wram_simp
      rfl
    · wram_simp [hf]
      exact hX
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := cc) (limit := kk) (body := body C)
    (Inv C w x X f (max X.length (n * n))) (fun y hy => hy.kk_eq)
    (body_step C hw x hnn hbeta hhalf (length_ldIter_le O X) (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  wram_exec
  have hL := hIz.lst
  rw [← lastDerivedGens_eq_ldIter] at hL
  refine ⟨by wram_simp; exact hL, by wram_simp; exact hIz.fr_lo,
    by wram_simp; have := hIz.fr_hi; omega, fun a ha => by wram_simp [hIz.mem_lt a ha],
    by wram_simp [hIz.keep pX (by simp)], by wram_simp [hIz.keep nn (by simp), hnn],
    by wram_simp [hIz.keep beta (by simp), hbeta], by wram_simp [hIz.keep half (by simp), hhalf]⟩

/-- **The last derived term on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n f : ℕ} {X : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hX : PermListAt w x.mem (x.regs (gr pX)) X f) (hfit : Fits w (f + alloc C n X.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n X.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (lastDerivedGens O X) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C n X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pX) = x.regs (gr pX) ∧ y.regs (gr nn) = n ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hbeta hhalf hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end LastDerivedW

end ShortestVectorLIP.WordRAM.KL90W
