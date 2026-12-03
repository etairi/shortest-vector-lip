import ShortestVectorLIP.WordRAM.KL90.ConjSubsW2
import ShortestVectorLIP.WordRAM.KL90.SocleWLists

/-!
# [KL90] stage W5 on the word RAM: the conjugates of a subgroup

Word-RAM (Level W) refinement of `conjSubs O S T` (`Algorithm/KL90/SocleConj.lean`, the second step
of the socle-factor procedure): `n²` rounds with a stop flag, each adding the first new conjugate
(`cNew`, `ScanW`) to the list (`conjSubs_eq_cLoop`, `cLoop_eq_stopIter`). No result of the paper is
proved here.

## The program `ConjSubsW.program C` (`32 + ScanW.KB C`… registers: `pS 0, pT 1, nn 2, beta 3,
half 4, frontier 5, res 6, …`; one bank at `32` shared by `ScanW` and `PermListAppendW`)

The list `[T]` (`PermListListAt`, the pointer to `T` shared), then `n²` rounds: `ScanW`; no new
image stops; a new image `Y` is appended (the singleton `[Y]` and `PermListAppendW`, a fresh copy
of the pointer array). **`conjSubs O S T`** (`exec`, in the `CitedRun` shape) within
`time C n |S| |T|` instructions, monotone (`time_mono`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace ConjSubsW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ := 32 + ScanW.KB C

variable (C : MembershipCode O)

/-- The bank of `ScanW`. -/
def sb (j : Fin (32 + ScanW.KB C)) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; simp only [KB]; omega⟩
/-- The bank of `PermListAppendW`. -/
def ab (j : Fin 12) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; simp only [KB, ScanW.KB]; omega⟩

theorem sb_injective : (sb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)
theorem ab_injective : (ab C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)
theorem sb_ne (j : Fin (32 + ScanW.KB C)) (i : Fin (32 + KB C)) (hi : i.val < 32) : sb C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega
theorem ab_ne (j : Fin 12) (i : Fin (32 + KB C)) (hi : i.val < 32) : ab C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the address of `conjSubs O S T`. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- The current list of lists. -/
abbrev arr : Fin (32 + M) := ⟨7, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (32 + M) := ⟨8, by omega⟩
/-- The round index. -/
abbrev ii : Fin (32 + M) := ⟨9, by omega⟩
/-- The number `n²` of rounds. -/
abbrev kmax : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨13, by omega⟩
/-- The pointer to the new image. -/
abbrev u : Fin (32 + M) := ⟨14, by omega⟩
/-- The address of the singleton `[Y]`. -/
abbrev sg : Fin (32 + M) := ⟨15, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

/-- Bank register `ScanW.pS`. -/
abbrev sPS : Fin (32 + KB C) := sb C ScanW.pS
/-- Bank register `ScanW.pA`. -/
abbrev sPA : Fin (32 + KB C) := sb C ScanW.pA
/-- Bank register `ScanW.beta`. -/
abbrev sBeta : Fin (32 + KB C) := sb C ScanW.beta
/-- Bank register `ScanW.half`. -/
abbrev sHalf : Fin (32 + KB C) := sb C ScanW.half
/-- Bank register `ScanW.frontier`. -/
abbrev sFr : Fin (32 + KB C) := sb C ScanW.frontier
/-- Bank register `ScanW.fd`. -/
abbrev sFd : Fin (32 + KB C) := sb C ScanW.fd
/-- Bank register `ScanW.ny`. -/
abbrev sNy : Fin (32 + KB C) := sb C ScanW.ny
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa : Fin (32 + KB C) := ab C PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb : Fin (32 + KB C) := ab C PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr : Fin (32 + KB C) := ab C PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes : Fin (32 + KB C) := ab C PermListAppendW.res

end BRegs

/-- **One round** (skipped once stopped). -/
def body : Code .standard (32 + KB C) := ram[
  if stop = zero then [
    sPS ← pS; sPA ← arr; sBeta ← beta; sHalf ← half; sFr ← frontier;
    ⟪(ScanW.program C).rename (sb C)⟫; t ← sFd; u ← sNy; frontier ← sFr;
    if t = zero then [ stop ← one ] else [
      sg ← frontier; *sg ← one; t ← sg + one; *t ← u; t ← t + one; frontier ← t;
      aPa ← arr; aPb ← sg; aFr ← frontier; ⟪PermListAppendW.program.rename (ab C)⟫;
      arr ← aRes; frontier ← aFr ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The rounds. -/
def loop : Code .standard (32 + KB C) := .loop (.lt ii kmax) (body C)

/-- **The conjugates of `⟨T⟩` under `⟨S⟩`** (`conjSubs O S T`). -/
def program : Code .standard (32 + KB C) := ram[
  one ← #1; zero ← #0; stop ← #0;
  arr ← frontier; *arr ← one; t ← arr + one; *t ← pT; t ← t + one; frontier ← t;
  kmax ← nn * nn; ii ← #0; ⟪loop C⟫; res ← arr ]

/-- The instruction and cell bound of one round, for degree `n`, `s` generators and lists of `a`
generators. -/
def roundB (n s a : ℕ) : ℕ := ScanW.time C n (n * n + 1) s a + 7 * (n * n + 2) + 60

/-- **The instruction bound** for degree `n`, `s = |S|` and `a = |T|`. -/
def time (n s a : ℕ) : ℕ := n * n * (roundB C n s a + 2) + 30

/-- **The bound is monotone.** -/
theorem time_mono {n n' s s' a a' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (ha : a ≤ a') :
    time C n s a ≤ time C n' s' a' := by
  unfold time roundB
  have h1 : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have h2 := ScanW.time_mono C hn (show n * n + 1 ≤ n' * n' + 1 by omega) hs ha
  have h3 := Nat.mul_le_mul h1 (show ScanW.time C n (n * n + 1) s a + 7 * (n * n + 2) + 60 + 2 ≤
    ScanW.time C n' (n' * n' + 1) s' a' + 7 * (n' * n' + 2) + 60 + 2 by omega)
  omega

/-- The loop invariant after `j` rounds. -/
structure Inv (w : ℕ) (x : Data (32 + KB C)) {n : ℕ} (S T : List (Equiv.Perm (Fin n)))
    (f B : ℕ) (j : ℕ) (y : Data (32 + KB C)) : Prop where
  keep : ∀ r : Fin (32 + KB C), r.val < 5 → y.regs r = x.regs r
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n
  stop_eq : y.regs stop = if (stopIter (cP O S) (cG O S) [T] j).1 then 1 else 0
  arr_at : PermListListAt w y.mem (y.regs arr) (stopIter (cP O S) (cG O S) [T] j).2
    (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + 3 + j * B
  mem_lt : ∀ a < f, y.mem a = x.mem a

set_option maxHeartbeats 16000000 in
/-- **One round.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S T : List (Equiv.Perm (Fin n))} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + time C n S.length T.length)) (y : Data (32 + KB C))
    (hy : Inv C w x S T f (roundB C n S.length T.length) (y.regs ii) y) (hlt : y.regs ii < n * n) :
    ∃ z, ExecWithin w (body C) y z (roundB C n S.length T.length) ∧
      Inv C w x S T f (roundB C n S.length T.length) (y.regs ii + 1) z ∧
        z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, h1, h0, hkm, hst, harr, hflo, hfhi, hmlo⟩ := hy
  have yS : y.regs pS = x.regs pS := hkeep pS (by simp)
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  set Lj := (stopIter (cP O S) (cG O S) [T] j).2 with hLj
  have hLlen : Lj.length ≤ 1 + j := length_stopIter_cLoop_le O S [T] j
  have hLa : ∀ e ∈ Lj, e.length = T.length :=
    length_of_mem_stopIter_cLoop O S [T] (fun e he => by
      rw [List.mem_singleton] at he; rw [he]) j
  have hLa' : ∀ e ∈ Lj, e.length ≤ T.length := fun e he => (hLa e he).le
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at harr hflo hfhi
  set B := roundB C n S.length T.length with hB
  have htime : time C n S.length T.length = n * n * (B + 2) + 30 := rfl
  have hjB : (j + 1) * B ≤ n * n * B := Nat.mul_le_mul_right _ hlt
  have hjB2 : n * n * B ≤ n * n * (B + 2) := Nat.mul_le_mul_left _ (by omega)
  have hexp : (j + 1) * B = j * B + B := by ring
  have hBd : B = ScanW.time C n (n * n + 1) S.length T.length + 7 * (n * n + 2) + 60 := rfl
  have hST := ScanW.time_mono C (le_refl n) (show Lj.length ≤ n * n + 1 by omega)
    (le_refl S.length) (le_refl T.length)
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n ≤ n * n * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases hs : (stopIter (cP O S) (cG O S) [T] j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := cP O S) (g := cG O S) (a₀ := [T]) hs
    unfold body
    wram_exec [hst, h0, hj, h1]
    refine ⟨⟨fun r hr => ?_, by wram_simp [h1], by wram_simp [h0], by wram_simp [hkm], ?_, ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun a ha => by wram_simp; exact hmlo a ha⟩,
      by wram_simp⟩
    · have n1 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 13; omega)
      have n2 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      wram_simp
      exact hkeep r hr
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact harr
  · -- running: one scan
    have hsf : (stopIter (cP O S) (cG O S) [T] j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    have hSi := sb_injective C
    have b1 : sPS (C := C) ≠ sPA := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b2 : sPS (C := C) ≠ sBeta := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b3 : sPS (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b4 : sPS (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b5 : sPA (C := C) ≠ sBeta := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b6 : sPA (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b7 : sPA (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b8 : sBeta (C := C) ≠ sHalf := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b9 : sBeta (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have b10 : sHalf (C := C) ≠ sFr := fun e => by have := congrArg Fin.val e; simp [sb] at this
    have hSy : PermListAt w y.mem (x.regs pS) S F := (hS.mono_mem hmlo).mono hflo
    unfold body
    wram_exec [hst, h0]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨y₂, hy₂, hfd₂, hny₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
      ScanW.exec_rename C (sb C) hSi hw y₁ (S := S) (L := Lj) (a := T.length) (f := F)
        (by show y₁.regs sFr = F; subst hy₁; wram_simp [hF])
        (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [ybeta])
        (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [yhalf])
        (by show PermListAt w y₁.mem (y₁.regs sPS) S F; rw [em₁]; subst hy₁; wram_simp [yS]
            exact hSy)
        (by show PermListListAt w y₁.mem (y₁.regs sPA) Lj F; rw [em₁]; subst hy₁; wram_simp
            exact harr)
        hLa' (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ r : Fin (32 + KB C), r.val < 32 → y₂.regs r = y₁.regs r :=
      fun r hr => hframe₂ r fun k => sb_ne C k r hr
    have r₁ : ∀ r : Fin (32 + KB C), r.val < 32 → y₂.regs r = y.regs r := by
      intro r hr
      rw [k₂ r hr]
      have e1 : ∀ k, sb C k ≠ r := fun k => sb_ne C k r hr
      subst hy₁; wram_simp
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs sFr = v := ⟨_, rfl⟩
    rw [hF₁] at hlo₂ hhi₂ hny₂
    have hcand : Lj.length * S.length * ScanW.candT C n Lj.length T.length ≤
        ScanW.time C n Lj.length S.length T.length := by
      unfold ScanW.time
      have := Nat.mul_le_mul_left (Lj.length * S.length)
        (show ScanW.candT C n Lj.length T.length ≤ ScanW.candT C n Lj.length T.length + 2 by omega)
      omega
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have hz2 := (r₁ zero (by simp)).trans h0
    have ho2 := (r₁ one (by simp)).trans h1
    have hii2 := (r₁ ii (by simp)).trans hj
    have harr2 : PermListListAt w y₂.mem (y.regs arr) Lj F₁ :=
      permListListAt_le (harr.mono_mem m₂) hlo₂
    have hmF : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [m₂ a (by omega), hmlo a ha]
    cases hnew : cNew O S Lj with
    | none =>
      rw [hnew] at hfd₂
      have hp : cP O S Lj = true := by unfold cP; rw [hnew]; rfl
      have hnext := stopIter_succ_of_test (p := cP O S) (g := cG O S) (a₀ := [T]) hsf hp
      have hfd₂' : y₂.regs sFd = 0 := hfd₂
      wram_exec [hfd₂', hF₁, hz2, ho2, hii2]
      refine ⟨⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => by wram_simp; exact hmF a ha⟩, by wram_simp⟩
      · have n1 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 13; omega)
        have n2 : r ≠ u := Fin.ne_of_val_ne (by show r.val ≠ 14; omega)
        have n3 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
        have n4 : r ≠ stop := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
        have n5 : r ≠ frontier := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
        wram_simp; rw [r₁ r (by omega)]; exact hkeep r hr
      · wram_simp; exact ho2
      · wram_simp; exact hz2
      · wram_simp; rw [r₁ kmax (by simp), hkm]
      · rw [hnext]; wram_simp
      · rw [hnext]; wram_simp; rw [r₁ arr (by simp)]; exact harr2
    | some Y =>
      rw [hnew] at hfd₂ hny₂
      have hY := hny₂ Y rfl
      have hp : cP O S Lj = false := by unfold cP; rw [hnew]; rfl
      have hnext := stopIter_succ_of_not_test (p := cP O S) (g := cG O S) (a₀ := [T]) hsf hp
      have hg : cG O S Lj = Lj ++ [Y] := by unfold cG; rw [hnew]
      have hfd₂' : y₂.regs sFd = 1 := hfd₂
      obtain ⟨PY, hPY⟩ : ∃ v, y₂.regs sNy = v := ⟨_, rfl⟩
      rw [hPY] at hY
      have fF : Fits w (F₁ + 2) := hfit.of_le (by omega)
      have a1 : aPa (C := C) ≠ aPb := fun e => by have := congrArg Fin.val e; simp [ab] at this
      have a2 : aPa (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
      have a3 : aPb (C := C) ≠ aFr := fun e => by have := congrArg Fin.val e; simp [ab] at this
      wram_exec [hfd₂', hF₁, hz2, ho2, hPY]
      refine WP.name fun y₃ hy₃ => ?_
      have hy₃m : ∀ a < F₁, y₃.mem a = y₂.mem a := fun a ha => by
        subst hy₃; wram_simp
      have hPa3 : y₃.regs aPa = y.regs arr := by subst hy₃; wram_simp [r₁ arr (by simp)]
      have hPb3 : y₃.regs aPb = F₁ := by subst hy₃; wram_simp
      have hFr3 : y₃.regs aFr = F₁ + 2 := by subst hy₃; wram_simp
      have hsing : PermListListAt w y₃.mem F₁ [Y] (F₁ + 2) := by
        refine ⟨by simp, ?_, fun k hk => ?_⟩
        · subst hy₃; wram_simp; rfl
        · simp only [List.length_singleton, Nat.lt_one_iff] at hk
          subst hk
          have e : y₃.mem (F₁ + 1 + 0) = PY := by subst hy₃; wram_simp
          rw [e]
          exact ((hY.mono_mem hy₃m).mono (by omega))
      obtain ⟨y₄, hy₄, hres₄, hl₄, hfr₄, hmem₄, -, -, hout₄⟩ :=
        llAppend_exec_rename (ab C) (ab_injective C) y₃ (l₁ := Lj) (l₂ := [Y]) (f := F₁ + 2) hFr3
          (by rw [hPa3]; exact permListListAt_le (harr2.mono_mem hy₃m) (by omega))
          (by rw [hPb3]; exact hsing) (hfit.of_le (by simp only [List.length_singleton]; omega))
      refine WP.of_execWithin hy₄ ?_
      have hY1 : [Y].length = 1 := rfl
      have k₄ : ∀ r : Fin (32 + KB C), r.val < 32 → y₄.regs r = y₃.regs r :=
        fun r hr => hout₄ r fun k => ab_ne C k r hr
      have r₃ : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ t → r ≠ u → r ≠ frontier → r ≠ sg →
          y₄.regs r = y.regs r := by
        intro r hr d1 d2 d3 d4
        rw [k₄ r hr, ← r₁ r hr]
        have e1 : ∀ k, ab C k ≠ r := fun k => ab_ne C k r hr
        subst hy₃; wram_simp
      have hii4 := (r₃ ii (by simp) (by simp) (by simp) (by simp) (by simp)).trans hj
      have ho4 := (r₃ one (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1
      have hLlen' : Lj.length + 1 ≤ n * n + 2 := by omega
      wram_exec [hres₄, hfr₄, hii4, ho4]
      refine ⟨by unfold PermListAppendW.time; simp only [List.length_singleton]; omega,
        ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
        fun a ha => ?_⟩, by wram_simp⟩
      · have n1 : r ≠ arr := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
        have n2 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
        wram_simp
        rw [r₃ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 13; omega))
          (Fin.ne_of_val_ne (by show r.val ≠ 14; omega)) (Fin.ne_of_val_ne (by show r.val ≠ 5; omega))
          (Fin.ne_of_val_ne (by show r.val ≠ 15; omega))]
        exact hkeep r hr
      · wram_simp; exact ho4
      · wram_simp; rw [r₃ zero (by simp) (by simp) (by simp) (by simp) (by simp), h0]
      · wram_simp; rw [r₃ kmax (by simp) (by simp) (by simp) (by simp) (by simp), hkm]
      · rw [hnext]; wram_simp
        rw [r₃ stop (by simp) (by simp) (by simp) (by simp) (by simp), hst]
        rfl
      · rw [hnext, hg]; wram_simp
        rw [hfr₄] at hl₄
        exact hl₄
      · wram_simp
        rw [hmem₄ a (by omega), hy₃m a (by omega), hmF a ha]

set_option maxHeartbeats 4000000 in
/-- **The conjugates on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `S`, `T` (degree `n` in `nn`) at `pS`, `pT` below the frontier `f`, and
`f + time C n |S| |T|` fitting a word, the program puts in `res` a pointer to `conjSubs O S T`
(`PermListListAt`; the entries are fresh lists except `T` itself) within `time C n |S| |T|`
instructions. -/
theorem exec {w : ℕ} (x : Data (32 + KB C)) {n f : ℕ} {S T : List (Equiv.Perm (Fin n))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + time C n S.length T.length)) :
    CitedRun w (program C) x frontier [pS, pT, nn, beta, half] f (time C n S.length T.length)
      fun y => PermListListAt w y.mem (y.regs res) (conjSubs O S T) (y.regs frontier) := by
  have htime : time C n S.length T.length =
      n * n * (roundB C n S.length T.length + 2) + 30 := rfl
  have hm2 : n * n * roundB C n S.length T.length ≤
      n * n * (roundB C n S.length T.length + 2) := Nat.mul_le_mul_left _ (by omega)
  have hm1 : n * n ≤ n * n * (roundB C n S.length T.length + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have fn : Fits w (n * n) := hfit.of_le (by omega)
  have ff : Fits w (f + 3) := hfit.of_le (by omega)
  have hpT : x.regs pT < f := by have := hT.1; omega
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  wram_exec [hnn, hf]
  refine WP.name fun y hy => ?_
  have hyc : y.regs ii = 0 := by subst hy; wram_simp
  have hyf : y.regs frontier = f + 2 := by subst hy; wram_simp
  have hya : y.regs arr = f := by subst hy; wram_simp
  have hym : ∀ a < f, y.mem a = x.mem a := fun a ha => by subst hy; wram_simp
  have hy0 : y.mem f = 1 := by subst hy; wram_simp
  have hy1 : y.mem (f + 1) = x.regs pT := by subst hy; wram_simp
  have hI₀ : Inv C w x S T f (roundB C n S.length T.length) (y.regs ii) y := by
    rw [hyc]
    have hinit : PermListListAt w y.mem f [T] (f + 2) := by
      refine ⟨by simp, by rw [hy0]; rfl, fun k hk => ?_⟩
      simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      rw [Nat.add_zero, hy1]
      exact (hT.mono_mem hym).mono (by omega)
    refine ⟨fun r hr => ?_, by subst hy; wram_simp, by subst hy; wram_simp,
      by subst hy; wram_simp, by subst hy; wram_simp; rfl, ?_, by omega, by omega, hym⟩
    · have n1 : r ≠ one := Fin.ne_of_val_ne (by show r.val ≠ 11; omega)
      have n2 : r ≠ zero := Fin.ne_of_val_ne (by show r.val ≠ 12; omega)
      have n3 : r ≠ stop := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
      have n4 : r ≠ arr := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
      have n5 : r ≠ t := Fin.ne_of_val_ne (by show r.val ≠ 13; omega)
      have n6 : r ≠ frontier := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
      have n7 : r ≠ kmax := Fin.ne_of_val_ne (by show r.val ≠ 10; omega)
      have n8 : r ≠ ii := Fin.ne_of_val_ne (by show r.val ≠ 9; omega)
      subst hy; wram_simp
    · rw [hya, hyf]
      exact hinit
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := ii) (limit := kmax) (body := body C)
    (Inv C w x S T f (roundB C n S.length T.length)) (fun y hy => hy.kmax_eq)
    (body_step C hw x hbeta hhalf hS hfit) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hout : conjSubs O S T = (stopIter (cP O S) (cG O S) [T] (n * n)).2 := by
    rw [conjSubs_eq_cLoop, cLoop_eq_stopIter]
  have hzhi := hIz.fr_hi
  have hzlo := hIz.fr_lo
  have hzarr := hIz.arr_at
  rw [← hout] at hzarr
  obtain ⟨Fz, hFz⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hFz] at hzhi hzlo
  wram_exec [hFz]
  refine ⟨by wram_simp; exact hzarr, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> wram_simp <;> exact hIz.keep _ (by simp)

end ConjSubsW

end ShortestVectorLIP.WordRAM.KL90W
