import ShortestVectorLIP.WordRAM.KL90.SocleWCodes

/-!
# [KL90] stage W5 on the word RAM: the simple subnormal search

Word-RAM (Level W) refinement of `simpleSub O p Y` (`Algorithm/KL90/SocleSearch.lean`, the first
step of the socle-factor procedure): while the simplicity test `p` (Luk87, Problem 5.1) returns a
proper normal subgroup `N` of `⟨Y⟩`, replace `Y` by `prune O N`; stop when `p` reports simplicity.
No result of the paper is proved here.

## Level F

* `stopLoop_eq`: a recursion `loop (k + 1) a = if p a then out a else loop k (g a)` is read off the
  iterations with a stop flag (`stopIter` of `LastDerivedW.lean`): the output at the stop, or
  `loop 0` of the last value if the fuel runs out. It is used for all four loops of stage W5.
* `ssubP`, `ssubG`, `ssubRec_eq_stopIter`: the search as such a loop;
  `length_stopIter_ssub_le`: every value has at most `max |Y| n²` generators.
* `PnsSizeOK p`: the answers `some N` of `p` have at most `(m + m²)²` generators (true for Luks's
  test, `length_pns_le`); it bounds the cost of pruning.

## The program `SsubW.program P C` (`16 + max P.r (C.r + 16)` registers: `pY 0, nn 1, beta 2,
half 3, frontier 4, res 5, …`; one bank at `16` shared by `P.code` and `PruneW`)

`n² + 1` iterations with a stop flag: the test `P.code` on the current list; tag `0` stops; tag `1`
gives `N`, and `PruneW` gives the next list. At the end, the current list if stopped, the empty
list otherwise: **`simpleSub O p Y`**. `exec` (the `CitedRun` shape) within `time P C n |Y|`
instructions, monotone (`time_mono`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F: fuel recursions as loops with a stop flag -/

section StopLoop

variable {α β : Type*}

/-- A fuel recursion with an output at the stop is read off the iterations with a stop flag, after
any number `j ≤ K` of them. -/
theorem stopLoop_eq_aux (p : α → Bool) (g : α → α) (out : α → β) (loop : ℕ → α → β)
    (hs : ∀ k a, loop (k + 1) a = if p a then out a else loop k (g a)) (a₀ : α) (K : ℕ) :
    ∀ j ≤ K, loop K a₀ =
      if (stopIter p g a₀ j).1 then out (stopIter p g a₀ j).2
      else loop (K - j) (stopIter p g a₀ j).2
  | 0, _ => by simp [stopIter]
  | j + 1, hj => by
    have ih := stopLoop_eq_aux p g out loop hs a₀ K j (by omega)
    by_cases h1 : (stopIter p g a₀ j).1 = true
    · rw [stopIter_succ_of_stopped h1, ite_eq_left h1]
      rw [ite_eq_left h1] at ih
      exact ih
    · have h1' : (stopIter p g a₀ j).1 = false := by simpa using h1
      rw [ite_eq_right h1] at ih
      have hK : K - j = (K - (j + 1)) + 1 := by omega
      rw [hK, hs] at ih
      by_cases h2 : p (stopIter p g a₀ j).2 = true
      · rw [stopIter_succ_of_test h1' h2]
        rw [ite_eq_left h2] at ih
        simpa using ih
      · have h2' : p (stopIter p g a₀ j).2 = false := by simpa using h2
        rw [stopIter_succ_of_not_test h1' h2']
        rw [ite_eq_right h2] at ih
        simpa using ih

/-- **A fuel recursion with a stop test** is the output at the stop after `K` iterations with a
stop flag, or `loop 0` of the last value if the loop has not stopped. -/
theorem stopLoop_eq (p : α → Bool) (g : α → α) (out : α → β) (loop : ℕ → α → β)
    (hs : ∀ k a, loop (k + 1) a = if p a then out a else loop k (g a)) (a₀ : α) (K : ℕ) :
    loop K a₀ =
      if (stopIter p g a₀ K).1 then out (stopIter p g a₀ K).2
      else loop 0 (stopIter p g a₀ K).2 := by
  rw [stopLoop_eq_aux p g out loop hs a₀ K K le_rfl, Nat.sub_self]

end StopLoop

/-! ### Level F: the search as a loop -/

section LevelF

variable (O : MembershipOracle) (p : PNSFn) {n : ℕ}

/-- The stop test of the search: `p` reports simplicity. -/
def ssubP (Y : List (Equiv.Perm (Fin n))) : Bool := (p n Y).isNone

/-- One step of the search: the pruned proper normal subgroup. -/
def ssubG (Y : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  match p n Y with
  | none => Y
  | some N => PermGroup.prune O N

/-- **The search** with fuel `k` is the value after `k` iterations with a stop flag if it has
stopped, and `[]` otherwise. -/
theorem ssubRec_eq_stopIter (k : ℕ) (Y : List (Equiv.Perm (Fin n))) :
    ssubRec O p k Y =
      if (stopIter (ssubP p) (ssubG O p) Y k).1 then (stopIter (ssubP p) (ssubG O p) Y k).2
      else [] :=
  stopLoop_eq (ssubP p) (ssubG O p) id (ssubRec O p) (fun k a => by
    rw [ssubRec_succ]; unfold ssubP ssubG; cases p n a <;> rfl) Y k

/-- Every value of the search has at most `max |Y| n²` generators. -/
theorem length_stopIter_ssub_le (Y : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (stopIter (ssubP p) (ssubG O p) Y j).2.length ≤ max Y.length (n * n) :=
  stopIter_induction (ssubP p) (ssubG O p) Y (fun L => L.length ≤ max Y.length (n * n))
    (le_max_left _ _) (fun L h => by
      unfold ssubG
      cases p n L with
      | none => exact h
      | some N =>
        exact ((PermGroup.length_prune_le O N).trans (PermGroup.log_card_le _)).trans
          (le_max_right _ _)) j

/-- **Answers of a simplicity test are small**: a proper normal subgroup is returned with at most
`(m + m²)²` generators. -/
def PnsSizeOK (p : PNSFn) : Prop :=
  ∀ (m : ℕ) (T N : List (Equiv.Perm (Fin m))), p m T = some N →
    N.length ≤ (m + m * m) * (m + m * m)

end LevelF

/-! ### The program -/

namespace SsubW

variable {O : MembershipOracle} {p : PNSFn}

/-- The size of the shared bank. -/
abbrev KB (P : PnsFnCodeW p) (C : MembershipCode O) : ℕ := max P.r (C.r + 16)

theorem le_KB_p (P : PnsFnCodeW p) (C : MembershipCode O) : P.r ≤ KB P C := le_max_left _ _
theorem le_KB_q (P : PnsFnCodeW p) (C : MembershipCode O) : C.r + 16 ≤ KB P C :=
  le_max_right _ _

variable (P : PnsFnCodeW p) (C : MembershipCode O)

/-- The bank of the simplicity test: register `j` is register `16 + j`. -/
def pb (j : Fin P.r) : Fin (16 + KB P C) :=
  ⟨16 + j.val, by have := j.2; have := le_KB_p P C; omega⟩
/-- The bank of `PruneW`: register `j` is register `16 + j`. -/
def qb (j : Fin (C.r + 16)) : Fin (16 + KB P C) :=
  ⟨16 + j.val, by have := j.2; have := le_KB_q P C; omega⟩

theorem pb_injective : (pb P C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)
theorem qb_injective : (qb P C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [qb] at this; exact Fin.ext (by omega)
theorem pb_ne (j : Fin P.r) (i : Fin (16 + KB P C)) (hi : i.val < 16) : pb P C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega
theorem qb_ne (j : Fin (C.r + 16)) (i : Fin (16 + KB P C)) (hi : i.val < 16) : qb P C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [qb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `Y` (kept). -/
abbrev pY : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (16 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (16 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨4, by omega⟩
/-- Output: the address of `simpleSub O p Y`. -/
abbrev res : Fin (16 + M) := ⟨5, by omega⟩
/-- The current list. -/
abbrev cur : Fin (16 + M) := ⟨6, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (16 + M) := ⟨7, by omega⟩
/-- The iteration index. -/
abbrev ii : Fin (16 + M) := ⟨8, by omega⟩
/-- The number `n² + 1` of iterations. -/
abbrev kmax : Fin (16 + M) := ⟨9, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨10, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨11, by omega⟩
/-- The answer of the test. -/
abbrev pa : Fin (16 + M) := ⟨12, by omega⟩
/-- Its tag. -/
abbrev tg : Fin (16 + M) := ⟨13, by omega⟩
/-- The list `N`. -/
abbrev pN : Fin (16 + M) := ⟨14, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + M) := ⟨15, by omega⟩

end Regs

section BRegs

variable {P : PnsFnCodeW p} {C : MembershipCode O}

/-- Bank register `P.pT`. -/
abbrev ppT : Fin (16 + KB P C) := pb P C P.pT
/-- Bank register `P.nn`. -/
abbrev pnn : Fin (16 + KB P C) := pb P C P.nn
/-- Bank register `P.beta`. -/
abbrev pbeta : Fin (16 + KB P C) := pb P C P.beta
/-- Bank register `P.half`. -/
abbrev phalf : Fin (16 + KB P C) := pb P C P.half
/-- Bank register `P.frontier`. -/
abbrev pfr : Fin (16 + KB P C) := pb P C P.frontier
/-- Bank register `P.res`. -/
abbrev pres : Fin (16 + KB P C) := pb P C P.res
/-- Bank register `PruneW.pl`. -/
abbrev qpl : Fin (16 + KB P C) := qb P C PruneW.pl
/-- Bank register `PruneW.beta`. -/
abbrev qbeta : Fin (16 + KB P C) := qb P C PruneW.beta
/-- Bank register `PruneW.half`. -/
abbrev qhalf : Fin (16 + KB P C) := qb P C PruneW.half
/-- Bank register `PruneW.frontier`. -/
abbrev qfr : Fin (16 + KB P C) := qb P C PruneW.frontier
/-- Bank register `PruneW.res`. -/
abbrev qres : Fin (16 + KB P C) := qb P C PruneW.res

end BRegs

/-- **One iteration** of the search (skipped once stopped). -/
def body : Code .standard (16 + KB P C) := ram[
  if stop = zero then [
    ppT ← cur; pnn ← nn; pbeta ← beta; phalf ← half; pfr ← frontier;
    ⟪P.code.rename (pb P C)⟫; pa ← pres; frontier ← pfr;
    tg ← *pa;
    if tg = zero then [ stop ← one ] else [
      pN ← pa + one; pN ← *pN;
      qpl ← pN; qbeta ← beta; qhalf ← half; qfr ← frontier;
      ⟪(PruneW.program C).rename (qb P C)⟫; cur ← qres; frontier ← qfr ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The iterations. -/
def loop : Code .standard (16 + KB P C) := .loop (.lt ii kmax) (body P C)

/-- **The simple subnormal search** `simpleSub O p Y`. -/
def program : Code .standard (16 + KB P C) := ram[
  one ← #1; zero ← #0; stop ← #0; cur ← pY; kmax ← nn * nn; kmax ← kmax + one; ii ← #0;
  ⟪loop P C⟫;
  if stop = zero then [ res ← frontier; *res ← zero; t ← frontier + one; frontier ← t ]
  else [ res ← cur ] ]

/-- The bound `(n + n²)²` on the answers of the test. -/
def lenB (n : ℕ) : ℕ := (n + n * n) * (n + n * n)

/-- The instruction and cell bound of one iteration, for degree `n` and lists of at most `A`
generators. -/
def iterB (n A : ℕ) : ℕ :=
  P.time n A + PruneW.time C n (lenB n) + PruneW.alloc C n (lenB n) + 40

/-- **The instruction bound** for degree `n` and `a = |Y|`. -/
def time (n a : ℕ) : ℕ := (n * n + 1) * (iterB P C n (max a (n * n)) + 2) + 20

theorem pruneTime_mono' {N m m' : ℕ} (h : m ≤ m') : PruneW.time C N m ≤ PruneW.time C N m' := by
  unfold PruneW.time PruneW.bodyTime
  have h1 : citedPolyBound C.c (N + m) ≤ citedPolyBound C.c (N + m') :=
    citedPolyBound_le_of_le _ (by omega)
  have h2 := Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_right h1 18) 2)
  omega

theorem pruneAlloc_mono' {N m m' : ℕ} (h : m ≤ m') :
    PruneW.alloc C N m ≤ PruneW.alloc C N m' := by
  unfold PruneW.alloc
  have h1 : citedPolyBound C.c (N + m) ≤ citedPolyBound C.c (N + m') :=
    citedPolyBound_le_of_le _ (by omega)
  omega

theorem pruneTime_monoN {N N' m : ℕ} (h : N ≤ N') : PruneW.time C N m ≤ PruneW.time C N' m := by
  unfold PruneW.time PruneW.bodyTime
  have h1 : citedPolyBound C.c (N + m) ≤ citedPolyBound C.c (N' + m) :=
    citedPolyBound_le_of_le _ (by omega)
  have h2 := Nat.mul_le_mul (le_refl m) (Nat.add_le_add_right (Nat.add_le_add_right h1 18) 2)
  omega

theorem pruneAlloc_monoN {N N' m : ℕ} (h : N ≤ N') :
    PruneW.alloc C N m ≤ PruneW.alloc C N' m := by
  unfold PruneW.alloc
  have h1 : citedPolyBound C.c (N + m) ≤ citedPolyBound C.c (N' + m) :=
    citedPolyBound_le_of_le _ (by omega)
  omega

theorem lenB_mono {n n' : ℕ} (h : n ≤ n') : lenB n ≤ lenB n' := by
  unfold lenB
  have := Nat.mul_le_mul h h
  exact Nat.mul_le_mul (by omega) (by omega)

theorem iterB_mono {n n' A A' : ℕ} (hn : n ≤ n') (hA : A ≤ A') :
    iterB P C n A ≤ iterB P C n' A' := by
  unfold iterB
  have h1 := P.time_mono hn hA
  have h2 := (pruneTime_mono' C (N := n) (lenB_mono hn)).trans (pruneTime_monoN C (m := lenB n') hn)
  have h3 := (pruneAlloc_mono' C (N := n) (lenB_mono hn)).trans
    (pruneAlloc_monoN C (m := lenB n') hn)
  omega

/-- **The bound is monotone.** -/
theorem time_mono {n n' a a' : ℕ} (hn : n ≤ n') (ha : a ≤ a') : time P C n a ≤ time P C n' a' := by
  unfold time
  have h1 : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have h2 := iterB_mono P C hn (show max a (n * n) ≤ max a' (n' * n') from max_le_max ha h1)
  have h3 := Nat.mul_le_mul (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 2)
  omega

/-- The loop invariant after `j` iterations. -/
structure Inv (w : ℕ) (x : Data (16 + KB P C)) {n : ℕ} (Y : List (Equiv.Perm (Fin n)))
    (f A : ℕ) (j : ℕ) (y : Data (16 + KB P C)) : Prop where
  keep : ∀ q : Fin (16 + KB P C), q.val < 4 → y.regs q = x.regs q
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n + 1
  stop_eq : y.regs stop = if (stopIter (ssubP p) (ssubG O p) Y j).1 then 1 else 0
  cur : PermListAt w y.mem (y.regs cur) (stopIter (ssubP p) (ssubG O p) Y j).2 (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + j * iterB P C n A
  mem_lt : ∀ a < f, y.mem a = x.mem a

/-- The distinct roles of a simplicity-test code. -/
theorem pnsFnCodeW_roles_ne :
    P.pT ≠ P.nn ∧ P.pT ≠ P.beta ∧ P.pT ≠ P.half ∧ P.pT ≠ P.frontier ∧ P.pT ≠ P.res ∧
    P.nn ≠ P.beta ∧ P.nn ≠ P.half ∧ P.nn ≠ P.frontier ∧ P.nn ≠ P.res ∧
    P.beta ≠ P.half ∧ P.beta ≠ P.frontier ∧ P.beta ≠ P.res ∧ P.half ≠ P.frontier ∧
    P.half ≠ P.res ∧ P.frontier ≠ P.res := by
  have h := P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 16000000 in
/-- **One iteration** of the search. -/
theorem body_step (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + KB P C)) {n f A : ℕ}
    {Y : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hA : ∀ j, (stopIter (ssubP p) (ssubG O p) Y j).2.length ≤ A)
    (hfit : Fits w (f + (n * n + 1) * iterB P C n A)) (y : Data (16 + KB P C))
    (hy : Inv P C w x Y f A (y.regs ii) y) (hlt : y.regs ii < n * n + 1) :
    ∃ z, ExecWithin w (body P C) y z (iterB P C n A) ∧
      Inv P C w x Y f A (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, h4, h5, h6, hst, hcur, hflo, hfhi, hmlo⟩ := hy
  have h0 : y.regs pY = x.regs pY := hkeep pY (by simp)
  have h1 : y.regs nn = n := (hkeep nn (by simp)).trans hnn
  have h2 : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have h3 : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  set T := (stopIter (ssubP p) (ssubG O p) Y j).2 with hT
  have hTA : T.length ≤ A := hA j
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hcur hflo hfhi
  have hjA : (j + 1) * iterB P C n A ≤ (n * n + 1) * iterB P C n A :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (j + 1) * iterB P C n A = j * iterB P C n A + iterB P C n A := by ring
  have hIB : iterB P C n A = P.time n A + PruneW.time C n (lenB n) +
      PruneW.alloc C n (lenB n) + 40 := rfl
  have hPT := P.time_mono (le_refl n) hTA
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n + 1 ≤ (n * n + 1) * iterB P C n A :=
      Nat.le_mul_of_pos_right _ (by rw [hIB]; omega)
    omega
  by_cases hs : (stopIter (ssubP p) (ssubG O p) Y j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := ssubP p) (g := ssubG O p) (a₀ := Y) hs
    unfold body
    wram_exec [hst, h5, hj, h4]
    refine ⟨⟨fun q hq => ?_, by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], ?_, ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmlo a ha⟩,
      by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
      have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      wram_simp
      exact hkeep q hq
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact hcur
  · -- running: the test on the current list
    have hsf : (stopIter (ssubP p) (ssubG O p) Y j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    obtain ⟨d1, d2, d3, d4, -, d6, d7, d8, -, d10, d11, -, d13, -, -⟩ := pnsFnCodeW_roles_ne P
    have hPi := pb_injective P C
    have s1 : ppT (P := P) (C := C) ≠ pnn := fun e => d1 (hPi e)
    have s2 : ppT (P := P) (C := C) ≠ pbeta := fun e => d2 (hPi e)
    have s3 : ppT (P := P) (C := C) ≠ phalf := fun e => d3 (hPi e)
    have s4 : ppT (P := P) (C := C) ≠ pfr := fun e => d4 (hPi e)
    have s5 : pnn (P := P) (C := C) ≠ pbeta := fun e => d6 (hPi e)
    have s6 : pnn (P := P) (C := C) ≠ phalf := fun e => d7 (hPi e)
    have s7 : pnn (P := P) (C := C) ≠ pfr := fun e => d8 (hPi e)
    have s8 : pbeta (P := P) (C := C) ≠ phalf := fun e => d10 (hPi e)
    have s9 : pbeta (P := P) (C := C) ≠ pfr := fun e => d11 (hPi e)
    have s10 : phalf (P := P) (C := C) ≠ pfr := fun e => d13 (hPi e)
    have o1 : ∀ k, pb P C k ≠ nn := fun k => pb_ne P C k nn (by simp)
    have o2 : ∀ k, pb P C k ≠ beta := fun k => pb_ne P C k beta (by simp)
    have o3 : ∀ k, pb P C k ≠ half := fun k => pb_ne P C k half (by simp)
    have o4 : ∀ k, pb P C k ≠ frontier := fun k => pb_ne P C k frontier (by simp)
    have o5 : ∀ k, pb P C k ≠ cur := fun k => pb_ne P C k cur (by simp)
    unfold body
    wram_exec [hst, h5]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ q : Fin (16 + KB P C), q.val < 16 → y₁.regs q = y.regs q := by
      intro q hq
      have e1 : ∀ k, pb P C k ≠ q := fun k => pb_ne P C k q hq
      subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
      P.exec_rename hPi y₁ hw (T := T)
        (by show y₁.regs pbeta = radix w; subst hy₁; wram_simp [h2])
        (by show y₁.regs phalf = w / 2; subst hy₁; wram_simp [h3])
        (by show y₁.regs pfr = F; subst hy₁; wram_simp [hF])
        (by show y₁.regs pnn = n; subst hy₁; wram_simp [h1])
        (by show PermListAt w y₁.mem (y₁.regs ppT) T F; rw [em₁]; subst hy₁; wram_simp
            exact hcur)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ q : Fin (16 + KB P C), q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hframe₂ q fun k => pb_ne P C k q hq
    obtain ⟨Pa, hPa⟩ : ∃ v, y₂.regs pres = v := ⟨_, rfl⟩
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs pfr = v := ⟨_, rfl⟩
    have hans : OptListAt w y₂.mem Pa (p n T) F₁ := by rw [← hPa, ← hF₁]; exact hout₂
    have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hhi₂' : F₁ ≤ F + P.time n T.length := by rw [← hF₁]; exact hhi₂
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have y₂c : ∀ q : Fin (16 + KB P C), q.val < 16 → y₂.regs q = y.regs q :=
      fun q hq => (k₂ q hq).trans (r₁ q hq)
    cases hpT : p n T with
    | none =>
      rw [hpT] at hans
      obtain ⟨hPa1, hPa0⟩ := hans
      have hpp : ssubP p T = true := by unfold ssubP; rw [hpT]; rfl
      have hnext := stopIter_succ_of_test (p := ssubP p) (g := ssubG O p) (a₀ := Y) hsf hpp
      have fPa : Fits w (Pa + 1) := hfit.of_le (by omega)
      wram_exec [hPa, hF₁, hPa0, y₂c zero (by simp), h5, y₂c one (by simp), h4,
        y₂c ii (by simp), hj]
      refine ⟨⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
      · have n1 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
        have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
        have n3 : q ≠ tg := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
        have n4 : q ≠ pa := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
        have n5 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
        wram_simp; rw [y₂c q (by omega)]; exact hkeep q hq
      · wram_simp; rw [y₂c one (by simp), h4]
      · wram_simp; rw [y₂c zero (by simp), h5]
      · wram_simp; rw [y₂c kmax (by simp), h6]
      · rw [hnext]; wram_simp
      · rw [hnext]
        wram_simp
        rw [y₂c cur (by simp)]
        exact (hcur.mono_mem m₂).mono hlo₂'
      · wram_simp; rw [m₂ a (by omega), hmlo a ha]
    | some N =>
      rw [hpT] at hans
      obtain ⟨hPa1, hPa0, hN⟩ := hans
      have hpp : ssubP p T = false := by unfold ssubP; rw [hpT]; rfl
      have hnext := stopIter_succ_of_not_test (p := ssubP p) (g := ssubG O p) (a₀ := Y) hsf hpp
      have hgT : ssubG O p T = PermGroup.prune O N := by unfold ssubG; rw [hpT]
      have hNl : N.length ≤ lenB n := hp n T N hpT
      have hPrT := pruneTime_mono' C (N := n) hNl
      have hPrA := pruneAlloc_mono' C (N := n) hNl
      have fPa : Fits w (Pa + 1 + 1) := hfit.of_le (by omega)
      have q1 : qpl (P := P) (C := C) ≠ qbeta := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      have q2 : qpl (P := P) (C := C) ≠ qhalf := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      have q3 : qpl (P := P) (C := C) ≠ qfr := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      have q4 : qbeta (P := P) (C := C) ≠ qhalf := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      have q5 : qbeta (P := P) (C := C) ≠ qfr := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      have q6 : qhalf (P := P) (C := C) ≠ qfr := fun e => by
        have := congrArg Fin.val e; simp [qb] at this
      wram_exec [hPa, hF₁, hPa0, y₂c zero (by simp), h5, y₂c one (by simp), h4,
        y₂c beta (by simp), h2, y₂c half (by simp), h3]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      wram_call (PruneW.exec_rename C (qb P C) (qb_injective P C) hw y₃ (ps := N) (f := F₁)
          (by show y₃.regs qfr = F₁; subst hy₃; wram_simp [hF₁])
          (by show y₃.regs qbeta = radix w; subst hy₃; wram_simp [y₂c beta (by simp), h2])
          (by show y₃.regs qhalf = w / 2; subst hy₃; wram_simp [y₂c half (by simp), h3])
          (by show PermListAt w y₃.mem (y₃.regs qpl) N F₁; rw [em₃]; subst hy₃; wram_simp [hPa]
              exact hN)
          (hfit.of_le (by omega)))
        with y₄ ⟨hres₄, hpr₄, -, -, hfr₄, hmem₄, -, -, -, hout₄⟩
      have k₄ : ∀ q : Fin (16 + KB P C), q.val < 16 → y₄.regs q = y₃.regs q :=
        fun q hq => hout₄ q fun k => qb_ne P C k q hq
      have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
      have hpr₄' : PermListAt w y₄.mem F₁ (PermGroup.prune O N) (F₁ + 2 + 2 * N.length) := by
        rw [← hfr₄]; exact hpr₄
      have r₃ : ∀ q : Fin (16 + KB P C), q.val < 16 → q ≠ pa → q ≠ frontier → q ≠ tg →
          q ≠ pN → y₄.regs q = y.regs q := by
        intro q hq e1 e2 e3 e4
        have e5 : ∀ k, qb P C k ≠ q := fun k => qb_ne P C k q hq
        rw [k₄ q hq, ← y₂c q hq]; subst hy₃; wram_simp
      have hiiv := r₃ ii (by simp) (by simp) (by simp) (by simp) (by simp)
      have hone4 := (r₃ one (by simp) (by simp) (by simp) (by simp) (by simp)).trans h4
      have hPA2 : PruneW.alloc C n N.length = 2 + 2 * N.length + citedPolyBound C.c (n + N.length) :=
        rfl
      wram_exec [hres₄, hfr₄, hiiv, hj, hone4]
      refine ⟨⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
      · wram_simp
        rw [r₃ q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 12; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 4; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 13; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 14; omega))]
        exact hkeep q hq
      · wram_simp; exact hone4
      · wram_simp; rw [r₃ zero (by simp) (by simp) (by simp) (by simp) (by simp), h5]
      · wram_simp; rw [r₃ kmax (by simp) (by simp) (by simp) (by simp) (by simp), h6]
      · rw [hnext]
        wram_simp
        rw [r₃ stop (by simp) (by simp) (by simp) (by simp) (by simp), hst]
        rfl
      · rw [hnext, hgT]
        wram_simp
        exact hpr₄'
      · wram_simp
        rw [m₄ a (by omega), m₂ a (by omega), hmlo a ha]

set_option maxHeartbeats 4000000 in
/-- **The simple subnormal search on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `Y` (degree `n` in `nn`) at `pY` below the frontier `f`, and
`f + time P C n |Y|` fitting a word, the program puts in `res` a pointer to `simpleSub O p Y`
(`PermListAt`) within `time P C n |Y|` instructions. -/
theorem exec (hp : PnsSizeOK p) {w : ℕ} (x : Data (16 + KB P C)) {n f : ℕ}
    {Y : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hY : PermListAt w x.mem (x.regs pY) Y f) (hfit : Fits w (f + time P C n Y.length)) :
    CitedRun w (program P C) x frontier [pY, nn, beta, half] f (time P C n Y.length) fun y =>
      PermListAt w y.mem (y.regs res) (simpleSub O p Y) (y.regs frontier) := by
  set A := max Y.length (n * n) with hAdef
  have htime : time P C n Y.length = (n * n + 1) * (iterB P C n A + 2) + 20 := rfl
  have hA := length_stopIter_ssub_le O p Y
  have hIB1 : 1 ≤ iterB P C n A := by unfold iterB; omega
  have hm1 : (n * n + 1) * 1 ≤ (n * n + 1) * iterB P C n A := Nat.mul_le_mul_left _ hIB1
  have hm2 : (n * n + 1) * iterB P C n A ≤ (n * n + 1) * (iterB P C n A + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [htime] at hfit ⊢
  have fn : Fits w (n * n) := hfit.of_le (by omega)
  have fn1 : Fits w (n * n + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  wram_exec [hnn]
  refine WP.name fun y hy => ?_
  have hyc : y.regs ii = 0 := by subst hy; wram_simp
  have hI₀ : Inv P C w x Y f A (y.regs ii) y := by
    rw [hyc]
    subst hy
    refine ⟨fun q hq => ?_, by wram_simp, by wram_simp, by wram_simp, ?_, ?_,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a _ => by wram_simp⟩
    · have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have n2 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n3 : q ≠ cur := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n4 : q ≠ kmax := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have n5 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n6 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      wram_simp
    · wram_simp
      rfl
    · wram_simp [hf]
      exact hY
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := ii) (limit := kmax)
    (body := body P C) (Inv P C w x Y f A) (fun y hy => hy.kmax_eq)
    (body_step P C hp hw x hnn hbeta hhalf hA (hfit.of_le (by omega))) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hz0 := hIz.zero_eq
  have hz1 := hIz.one_eq
  have hzst := hIz.stop_eq
  have hzc := hIz.cur
  have hzlo := hIz.fr_lo
  have hzhi := hIz.fr_hi
  have hout := ssubRec_eq_stopIter O p (n * n + 1) Y
  obtain ⟨Fz, hFz⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hFz] at hzc hzlo hzhi
  have hkz : ∀ q : Fin (16 + KB P C), q.val < 4 → z.regs q = x.regs q := hIz.keep
  by_cases hs : (stopIter (ssubP p) (ssubG O p) Y (n * n + 1)).1 = true
  · rw [ite_eq_left hs] at hzst
    have fz : Fits w (Fz + 1) := hfit.of_le (by omega)
    wram_exec [hzst, hz0]
    refine ⟨?_, by wram_simp [hFz]; omega, by wram_simp [hFz]; omega,
      fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun q hq => ?_⟩
    · wram_simp [hFz]
      rw [simpleSub, hout, ite_eq_left hs]
      exact hzc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;> exact hkz _ (by simp)
  · rw [ite_eq_right hs] at hzst
    have fz : Fits w (Fz + 1) := hfit.of_le (by omega)
    wram_exec [hzst, hz0, hFz, hz1]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun q hq => ?_⟩
    · wram_simp
      rw [simpleSub, hout, ite_eq_right hs]
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;> exact hkz _ (by simp)

end SsubW

end ShortestVectorLIP.WordRAM.KL90W
