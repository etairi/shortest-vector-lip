import SingleExponentialLIP.WordRAM.Linear.Lemma16WGuard

/-!
# The guard of Lemma 16 on the word RAM, part 2: the guard

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*) is used in the final theorem in guarded form
(`Algorithm.guardedBS`, `Final.lean`): the balanced split runs only if
`bsGuard Q S = 2 ≤ k ∧ posDefTest Q ∧ ∀ g ∈ S, IsQIsometry Q g` holds, with
`posDefTest Q = Q.IsSymm ∧ ∀ i, 0 < (ldl Q).2 i`. This file decides the guard exactly on every
input (any square rational `Q`, any list `S`). No numbered statement of the paper is proved here.

## The program

`GuardW` (159 registers; the routines run in the shared bank `0, …, 146` by `natBank`, own
registers from `147`: `pq 147, ps 148, beta 149, half 150, frontier 151, flag 152`):

1. `2 ≤ k`, with `k` read from the header of `Q` (`MatAt`); otherwise the flag is `0`.
2. Symmetry: the transpose `Qᵀ` (`TransW`, entries shared) and `Q = Qᵀ` (`PointFilterW.MatEqW`).
3. For symmetric `Q`: the early-exit elimination `PosDefW` (all pivots of `ldl Q` positive).
4. For positive definite `Q`: the isometry test of every generator (`PointFilterW.GensTestW`).

Each stage runs only if the previous tests passed; the flag is `1` exactly when `bsGuard Q S`
holds (`GuardW.exec`).

## Costs

In bit lengths: with `b = matBits Q` (the largest `ratBits` of an entry of `Q`) and
`g = gensBits S` (the largest `ratBits` of an entry of a generator),
`GuardW.time k b g s = TransW.time k + MatEqW.time k b b + PosDefW.time k b +
GensTestW.time s k (max b g) + 60` and
`GuardW.alloc k b g s = TransW.alloc k + PosDefW.alloc k b + GensTestW.alloc s k (max b g)`
for `s = |S|`; the heights of the elimination are `ht ≤ ratBits ≤ matBits Q`
(`guard_ht_le_ratBits`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

/-! ### Bit lengths of the generators -/

/-- **The bit length of the generators**: the largest `ratBits` of an entry of an element of
`S` (`0` for the empty list). -/
def gensBits {k : ℕ} (S : List (GL (Fin k) ℤ)) : ℕ :=
  PointFilterW.Heights.lmax (S.map fun g => PointFilterW.Heights.intMatBits g.1)

/-- Every entry of a generator has at most `gensBits S` bits. -/
theorem ratBits_le_gensBits {k : ℕ} {S : List (GL (Fin k) ℤ)} {g : GL (Fin k) ℤ} (hg : g ∈ S)
    (i j : Fin k) : ratBits ((g.1 i j : ℤ) : ℚ) ≤ gensBits S :=
  (PointFilterW.Heights.ratBits_le_intMatBits g.1 i j).trans
    (PointFilterW.Heights.le_lmax (List.mem_map_of_mem
      (f := fun g : GL (Fin k) ℤ => PointFilterW.Heights.intMatBits g.1) hg))

/-- Every entry of `Q` has height at most `matBits Q`. -/
theorem ht_le_matBits {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    ht (Q i j) ≤ PointFilterW.Heights.matBits Q :=
  (guard_ht_le_ratBits _).trans (PointFilterW.Heights.ratBits_le_matBits Q i j)

/-- `Q = Qᵀ` is the symmetry of `posDefTest`. -/
theorem eq_transpose_iff_isSymm {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℚ) :
    Q = Q.transpose ↔ Q.IsSymm :=
  ⟨fun h => h.symm, fun h => h.symm⟩

namespace GuardW

/-! ### Registers -/

/-- Bank register `TransW.pq`. -/
abbrev tPq : Fin 159 := 0
/-- Bank register `TransW.frontier`. -/
abbrev tFr : Fin 159 := 1
/-- Bank register `TransW.res`. -/
abbrev tRes : Fin 159 := 2
/-- Bank register `MatEqW.pa`. -/
abbrev ePa : Fin 159 := 24
/-- Bank register `MatEqW.pb`. -/
abbrev ePb : Fin 159 := 25
/-- Bank register `MatEqW.flag`. -/
abbrev eFlag : Fin 159 := 26
/-- Bank register `PosDefW.pq`. -/
abbrev dPq : Fin 159 := 96
/-- Bank register `PosDefW.beta`. -/
abbrev dBeta : Fin 159 := 97
/-- Bank register `PosDefW.half`. -/
abbrev dHalf : Fin 159 := 98
/-- Bank register `PosDefW.frontier`. -/
abbrev dFr : Fin 159 := 99
/-- Bank register `PosDefW.flag`. -/
abbrev dFlag : Fin 159 := 100
/-- Bank register `GensTestW.pl`. -/
abbrev gPl : Fin 159 := 136
/-- Bank register `GensTestW.pq`. -/
abbrev gPq : Fin 159 := 137
/-- Bank register `GensTestW.beta`. -/
abbrev gBeta : Fin 159 := 138
/-- Bank register `GensTestW.half`. -/
abbrev gHalf : Fin 159 := 139
/-- Bank register `GensTestW.frontier`. -/
abbrev gFr : Fin 159 := 140
/-- Bank register `GensTestW.flag`. -/
abbrev gFlag : Fin 159 := 141
/-- Input: the address of `Q` (`MatAt`; preserved). -/
abbrev pq : Fin 159 := 147
/-- Input: the address of the generators `S` (`GLListAt`; preserved). -/
abbrev ps : Fin 159 := 148
/-- The radix (preserved). -/
abbrev beta : Fin 159 := 149
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 159 := 150
/-- The frontier. -/
abbrev frontier : Fin 159 := 151
/-- Output: `1` if `bsGuard Q S` holds and `0` otherwise. -/
abbrev flag : Fin 159 := 152
/-- Constant one. -/
abbrev one : Fin 159 := 153
/-- Constant two. -/
abbrev two : Fin 159 := 154
/-- Constant zero. -/
abbrev zero : Fin 159 := 155
/-- The size `k`. -/
abbrev kk : Fin 159 := 156
/-- Scratch. -/
abbrev t : Fin 159 := 157
/-- The address of `Qᵀ`. -/
abbrev pqt : Fin 159 := 158

/-! ### The program -/

/-- The isometry test of the generators (`GensTestW`); its flag is the result. -/
def isoPart : Code .standard 159 := ram[
  gPl ← ps; gPq ← pq; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪PointFilterW.GensTestW.program.rename (natBank (by norm_num))⟫;
  frontier ← gFr; flag ← gFlag ]

/-- The positive-definiteness test (`PosDefW`), then the isometry test if it passes. -/
def pdPart : Code .standard 159 := ram[
  dPq ← pq; dBeta ← beta; dHalf ← half; dFr ← frontier;
  ⟪PosDefW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFr; t ← dFlag;
  if t = one then [ ⟪isoPart⟫ ] else [ flag ← zero ] ]

/-- The symmetry test (`TransW`, `MatEqW`), then the remaining tests if it passes. -/
def symPart : Code .standard 159 := ram[
  tPq ← pq; tFr ← frontier;
  ⟪TransW.program.rename (natBank (by norm_num))⟫;
  pqt ← tRes; frontier ← tFr;
  ePa ← pq; ePb ← pqt;
  ⟪PointFilterW.MatEqW.program.rename (natBank (by norm_num))⟫;
  t ← eFlag;
  if t = one then [ ⟪pdPart⟫ ] else [ flag ← zero ] ]

/-- **The guard of the balanced split** on the word RAM: `2 ≤ k`, then the symmetry, the
positive-definiteness and the isometry tests, each only if the previous ones passed. -/
def program : Code .standard 159 := ram[
  one ← #1; two ← #2; zero ← #0; flag ← #0; kk ← *pq;
  if kk < two then [ flag ← zero ] else [ ⟪symPart⟫ ] ]

/-- The instruction bound of the tests after `2 ≤ k`, for size `k`, `b = matBits Q`,
`g = gensBits S` and `s = |S|`. -/
def symTime (k b g s : ℕ) : ℕ :=
  TransW.time k + PointFilterW.MatEqW.time k b b + PosDefW.time k b +
    PointFilterW.GensTestW.time s k (max b g) + 50

/-- The instruction bound, for size `k`, `b = matBits Q`, `g = gensBits S` and `s = |S|`. -/
def time (k b g s : ℕ) : ℕ := symTime k b g s + 10

/-- The cells allocated. -/
def alloc (k b g s : ℕ) : ℕ :=
  TransW.alloc k + PosDefW.alloc k b + PointFilterW.GensTestW.alloc s k (max b g)

/-! ### The parts -/

set_option maxHeartbeats 4000000 in
/-- **The isometry test.** With `Q` at `pq` (`MatAt`) and `S` at `ps` (`GLListAt`) below the
frontier `F`, entries of at most `β` bits, the radix in `beta` and `w / 2` in `half`, `isoPart`
sets `flag` to the isometry flag of `GensTestW`. Memory below `F` and the own registers other
than `frontier`, `flag` are unchanged. -/
theorem isoPart_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 159) {k F β : ℕ}
    {Q : Matrix (Fin k) (Fin k) ℚ} {S : List (GL (Fin k) ℤ)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hQ : MatAt w y.mem (y.regs pq) Q F) (hS : GLListAt w y.mem (y.regs ps) S F)
    (hQb : ∀ i j, ratBits (Q i j) ≤ β) (hSb : ∀ g ∈ S, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (F + PointFilterW.GensTestW.alloc S.length k β)) :
    ∃ z, ExecWithin w isoPart y z (PointFilterW.GensTestW.time S.length k β + 7) ∧
      z.regs flag = (if ∀ g ∈ S, IsQIsometry Q g then 1 else 0) ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + PointFilterW.GensTestW.alloc S.length k β ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 159, 147 ≤ q.val → q ≠ frontier → q ≠ flag → z.regs q = y.regs q := by
  unfold isoPart
  wram_exec [hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 159, 147 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ gPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ gPq := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ gHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ gFr := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (PointFilterW.GensTestW.exec hw
      (x₁.comap (natBank (k := 147) (n := 159) (by norm_num))) (d := k) (f := F) (β := β)
      (Q := Q) (S := S)
      (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs gFr = F; subst hx₁; wram_simp [hF])
      (by
        show GLListAt w x₁.mem (x₁.regs gPl) S F
        have e : x₁.regs gPl = y.regs ps := by subst hx₁; wram_simp
        rw [e, em₁]; exact hS)
      (by
        show MatAt w x₁.mem (x₁.regs gPq) Q F
        have e : x₁.regs gPq = y.regs pq := by subst hx₁; wram_simp
        rw [e, em₁]; exact hQ)
      hQb hSb hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  have hfl₂' : y₂.regs gFlag = if ∀ g ∈ S, IsQIsometry Q g then 1 else 0 := hfl₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PointFilterW.GensTestW.alloc S.length k β := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 159, 147 ≤ q.val → y₂.regs q = x₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  wram_exec [hF₂, hfl₂']
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq h₁ h₂ => ?_⟩
  · wram_simp
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · wram_simp
    rw [k₂ q hq, g₁ q hq]

set_option maxHeartbeats 4000000 in
/-- **The positive-definiteness test, then the isometry test.** For a symmetric `Q`, `pdPart`
sets `flag` to `1` exactly when all pivots of `ldl Q` are positive and every generator is a
`Q`-isometry. -/
theorem pdPart_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 159) {k F β : ℕ}
    {Q : Matrix (Fin k) (Fin k) ℚ} {S : List (GL (Fin k) ℤ)} (hs : ∀ i j, Q i j = Q j i)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hQ : MatAt w y.mem (y.regs pq) Q F) (hS : GLListAt w y.mem (y.regs ps) S F)
    (hQb : ∀ i j, ratBits (Q i j) ≤ β) (hSb : ∀ g ∈ S, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (F + (PosDefW.alloc k (PointFilterW.Heights.matBits Q) +
      PointFilterW.GensTestW.alloc S.length k β))) :
    ∃ z, ExecWithin w pdPart y z (PosDefW.time k (PointFilterW.Heights.matBits Q) +
        PointFilterW.GensTestW.time S.length k β + 20) ∧
      z.regs flag = (if (∀ i, 0 < (ldl Q).2 i) ∧ ∀ g ∈ S, IsQIsometry Q g then 1 else 0) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (PosDefW.alloc k (PointFilterW.Heights.matBits Q) +
        PointFilterW.GensTestW.alloc S.length k β) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 159, 147 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ t → z.regs q = y.regs q := by
  unfold pdPart
  wram_exec [hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 159, 147 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ dPq := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ dBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ dHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ dFr := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (PosDefW.exec hw (x₁.comap (natBank (k := 111) (n := 159) (by norm_num)))
      (Q := Q) hs (H := PointFilterW.Heights.matBits Q) (f := F) (ht_le_matBits Q)
      (by show x₁.regs dBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs dHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs dFr = F; subst hx₁; wram_simp [hF])
      (by
        show MatAt w x₁.mem (x₁.regs dPq) Q F
        have e : x₁.regs dPq = y.regs pq := by subst hx₁; wram_simp
        rw [e, em₁]; exact hQ)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hfl₂' : y₂.regs dFlag = if ∀ i, 0 < (ldl Q).2 i then 1 else 0 := hfl₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs dFr = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PosDefW.alloc k (PointFilterW.Heights.matBits Q) := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 159, 147 ≤ q.val → y₂.regs q = y.regs q :=
    fun q hq => by rw [hout₂ q (natBank_ne _ (by omega)), g₁ q hq]
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), hone]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide), hzero]
  by_cases hpd : ∀ i, 0 < (ldl Q).2 i
  · have hfl : y₂.regs dFlag = 1 := by rw [hfl₂', ite_eq_left hpd]
    wram_exec [hF₂, hfl, y₂one]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have g₃ : ∀ q : Fin 159, 147 ≤ q.val → q ≠ frontier → q ≠ t → x₃.regs q = y.regs q := by
      intro q hq h₁ h₂
      subst hx₃; wram_simp
      exact k₂ q hq
    have x₃fr : x₃.regs frontier = F₂ := by subst hx₃; wram_simp
    wram_call (isoPart_exec hw x₃ (k := k) (F := F₂) (β := β) (Q := Q) (S := S)
      (by rw [g₃ beta (by decide) (by decide) (by decide), hbeta])
      (by rw [g₃ half (by decide) (by decide) (by decide), hhalf]) x₃fr
      (by
        rw [g₃ pq (by decide) (by decide) (by decide), em₃]
        exact RatVec.matAt_mono (hQ.mono_mem m₂) hlo₂')
      (by
        rw [g₃ ps (by decide) (by decide) (by decide), em₃]
        exact (hS.mono_mem m₂).mono hlo₂')
      hQb hSb (hfit.of_le (by omega))) with z ⟨hzfl, hzlo, hzhi, hzmem, hzreg⟩
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq h₁ h₂ h₃ => ?_⟩
    · rw [hzfl]
      by_cases hiso : ∀ g ∈ S, IsQIsometry Q g
      · rw [ite_eq_left hiso, ite_eq_left ⟨hpd, hiso⟩]
      · rw [ite_eq_right hiso, ite_eq_right fun h => hiso h.2]
    · rw [hzmem a (by omega), em₃, m₂ a ha]
    · rw [hzreg q hq h₁ h₂, g₃ q hq h₁ h₃]
  · have hfl : y₂.regs dFlag = 0 := by rw [hfl₂', ite_eq_right hpd]
    wram_exec [hF₂, hfl, y₂one, y₂zero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq h₁ h₂ h₃ => ?_⟩
    · wram_simp
      rw [ite_eq_right fun h => hpd h.1]
    · wram_simp
      exact m₂ a ha
    · wram_simp
      exact k₂ q hq

set_option maxHeartbeats 4000000 in
/-- **The symmetry test, then the other tests.** `symPart` sets `flag` to `1` exactly when
`posDefTest Q` holds and every generator is a `Q`-isometry. -/
theorem symPart_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 159) {k F : ℕ}
    {Q : Matrix (Fin k) (Fin k) ℚ} {S : List (GL (Fin k) ℤ)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hQ : MatAt w y.mem (y.regs pq) Q F) (hS : GLListAt w y.mem (y.regs ps) S F)
    (hfit : Fits w (F + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length)) :
    ∃ z, ExecWithin w symPart y z
        (symTime k (PointFilterW.Heights.matBits Q) (gensBits S) S.length) ∧
      z.regs flag = (if posDefTest Q ∧ ∀ g ∈ S, IsQIsometry Q g then 1 else 0) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 159, 147 ≤ q.val → q ≠ frontier → q ≠ flag → q ≠ t → q ≠ pqt →
        z.regs q = y.regs q := by
  obtain ⟨b, hb⟩ : ∃ b, PointFilterW.Heights.matBits Q = b := ⟨_, rfl⟩
  rw [hb] at hfit ⊢
  have hal : alloc k b (gensBits S) S.length = TransW.alloc k + PosDefW.alloc k b +
      PointFilterW.GensTestW.alloc S.length k (max b (gensBits S)) := rfl
  have hti : symTime k b (gensBits S) S.length = TransW.time k + PointFilterW.MatEqW.time k b b +
      PosDefW.time k b + PointFilterW.GensTestW.time S.length k (max b (gensBits S)) + 50 := rfl
  have hQd : ∀ i j, ratDigits w (Q i j) ≤ b := fun i j =>
    (GramRealizeW.ratDigits_le_ratBits hw _).trans
      (hb ▸ PointFilterW.Heights.ratBits_le_matBits Q i j)
  have hQb : ∀ i j, ratBits (Q i j) ≤ max b (gensBits S) := fun i j =>
    (hb ▸ PointFilterW.Heights.ratBits_le_matBits Q i j).trans (le_max_left _ _)
  have hSb : ∀ g ∈ S, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ max b (gensBits S) :=
    fun g hg i j => (ratBits_le_gensBits hg i j).trans (le_max_right _ _)
  unfold symPart
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 159, 147 ≤ q.val → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ tPq := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ tFr := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (TransW.exec (w := w) (x₁.comap (natBank (k := 12) (n := 159) (by norm_num)))
      (k := k) (f := F) (Q := Q)
      (by show x₁.regs tFr = F; subst hx₁; wram_simp [hF])
      (by
        show MatAt w x₁.mem (x₁.regs tPq) Q F
        have e : x₁.regs tPq = y.regs pq := by subst hx₁; wram_simp
        rw [e, em₁]; exact hQ)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs tRes = F := hres₂
  have hfr₂' : y₂.regs tFr = F + TransW.alloc k := hfr₂
  have hT₂' : MatAt w y₂.mem F Q.transpose (F + TransW.alloc k) := by
    have h := hT₂; rw [hfr₂] at h; exact h
  have k₂ : ∀ q : Fin 159, 147 ≤ q.val → y₂.regs q = y.regs q :=
    fun q hq => by rw [hout₂ q (natBank_ne _ (by omega)), g₁ q hq]
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hQ₂ : MatAt w y₂.mem (y.regs pq) Q (F + TransW.alloc k) :=
    RatVec.matAt_mono (hQ.mono_mem m₂) (by omega)
  have y₂pq : y₂.regs pq = y.regs pq := k₂ pq (by decide)
  wram_exec [hres₂', hfr₂', y₂pq]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ q : Fin 159, 147 ≤ q.val → q ≠ pqt → q ≠ frontier → x₃.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ ePa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ ePb := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
    exact k₂ q hq
  have x₃fr : x₃.regs frontier = F + TransW.alloc k := by subst hx₃; wram_simp
  have x₃pqt : x₃.regs pqt = F := by subst hx₃; wram_simp
  have hfF₁ : Fits w (F + TransW.alloc k) := hfit.of_le (by omega)
  wram_call (PointFilterW.MatEqW.exec hw (x₃.comap (natBank (k := 34) (n := 159) (by norm_num)))
      (d := k) (f := F + TransW.alloc k) (ℓ₁ := b) (ℓ₂ := b) (A := Q) (B := Q.transpose)
      (by
        show MatAt w x₃.mem (x₃.regs ePa) Q (F + TransW.alloc k)
        have e : x₃.regs ePa = y.regs pq := by subst hx₃; wram_simp [y₂pq]
        rw [e, em₃]; exact hQ₂)
      (by
        show MatAt w x₃.mem (x₃.regs ePb) Q.transpose (F + TransW.alloc k)
        have e : x₃.regs ePb = F := by subst hx₃; wram_simp
        rw [e, em₃]; exact hT₂')
      hQd (fun i j => hQd j i) hfF₁)
    renamed (natBank_injective _) with y₄ ⟨⟨hfl₄, hmem₄, -, -⟩, hout₄⟩
  have hfl₄' : y₄.regs eFlag = if Q = Q.transpose then 1 else 0 := hfl₄
  have hmem₄' : y₄.mem = y₂.mem := by rw [hmem₄, em₃]
  have k₄ : ∀ q : Fin 159, 147 ≤ q.val → q ≠ pqt → q ≠ frontier → y₄.regs q = y.regs q :=
    fun q hq h₁ h₂ => by rw [hout₄ q (natBank_ne _ (by omega)), g₃ q hq h₁ h₂]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by decide) (by decide) (by decide), hone]
  have y₄zero : y₄.regs zero = 0 := by rw [k₄ zero (by decide) (by decide) (by decide), hzero]
  have y₄fr : y₄.regs frontier = F + TransW.alloc k := by
    rw [hout₄ frontier (natBank_ne _ (by decide)), x₃fr]
  have y₄pqt : y₄.regs pqt = F := by rw [hout₄ pqt (natBank_ne _ (by decide)), x₃pqt]
  by_cases hsym : Q = Q.transpose
  · have hfl : y₄.regs eFlag = 1 := by rw [hfl₄', ite_eq_left hsym]
    have hs : ∀ i j, Q i j = Q j i := fun i j =>
      (((eq_transpose_iff_isSymm Q).1 hsym).apply i j).symm
    wram_exec [hfl, y₄one]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₂.mem := by subst hx₅; rw [← hmem₄']; rfl
    have g₅ : ∀ q : Fin 159, 147 ≤ q.val → q ≠ pqt → q ≠ frontier → q ≠ t →
        x₅.regs q = y.regs q := by
      intro q hq h₁ h₂ h₃
      subst hx₅; wram_simp
      exact k₄ q hq h₁ h₂
    have x₅fr : x₅.regs frontier = F + TransW.alloc k := by subst hx₅; wram_simp [y₄fr]
    wram_call (pdPart_exec hw x₅ (k := k) (F := F + TransW.alloc k) (β := max b (gensBits S))
      (Q := Q) (S := S) hs
      (by rw [g₅ beta (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [g₅ half (by decide) (by decide) (by decide) (by decide), hhalf]) x₅fr
      (by rw [g₅ one (by decide) (by decide) (by decide) (by decide), hone])
      (by rw [g₅ zero (by decide) (by decide) (by decide) (by decide), hzero])
      (by
        rw [g₅ pq (by decide) (by decide) (by decide) (by decide), em₅]
        exact hQ₂)
      (by
        rw [g₅ ps (by decide) (by decide) (by decide) (by decide), em₅]
        exact (hS.mono_mem m₂).mono (by omega))
      hQb hSb (by rw [hb]; exact hfit.of_le (by omega))) with z
        ⟨hzfl, hzlo, hzhi, hzmem, hzreg⟩
    rw [hb] at hzhi
    refine ⟨by rw [hb]; omega, ?_, by omega, by omega, fun a ha => ?_,
      fun q hq h₁ h₂ h₃ h₄ => ?_⟩
    · rw [hzfl]
      have hsymm : Q.IsSymm := (eq_transpose_iff_isSymm Q).1 hsym
      by_cases hc : (∀ i, 0 < (ldl Q).2 i) ∧ ∀ g ∈ S, IsQIsometry Q g
      · rw [ite_eq_left hc, ite_eq_left ⟨⟨hsymm, hc.1⟩, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1.2, h.2⟩]
    · rw [hzmem a (by omega), em₅, m₂ a ha]
    · rw [hzreg q hq h₁ h₂ h₃, g₅ q hq h₄ h₁ h₃]
  · have hfl : y₄.regs eFlag = 0 := by rw [hfl₄', ite_eq_right hsym]
    wram_exec [hfl, y₄one, y₄zero, y₄fr]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq h₁ h₂ h₃ h₄ => ?_⟩
    · wram_simp
      rw [ite_eq_right fun h => hsym ((eq_transpose_iff_isSymm Q).2 h.1.1)]
    · wram_simp
      rw [hmem₄', m₂ a ha]
    · wram_simp
      exact k₄ q hq h₄ h₁

/-! ### The guard -/

set_option maxHeartbeats 4000000 in
/-- **The guard of Lemma 16 on the word RAM** (exact on every input). For `w ≥ 2`, any square
rational matrix `Q : Matrix (Fin k) (Fin k) ℚ` at `pq` (`MatAt`) and any list
`S : List (GL (Fin k) ℤ)` at `ps` (`GLListAt`), both below the frontier `f`, the radix in `beta`,
`w / 2` in `half`, and `f + alloc k (matBits Q) (gensBits S) |S|` fitting a word, the program sets
`flag` to `1` if `bsGuard Q S` holds (`2 ≤ k`, `Q` symmetric with positive pivots of `ldl Q`, every
generator a `Q`-isometry) and to `0` otherwise, within `time k (matBits Q) (gensBits S) |S|`
instructions. Memory below `f` and the registers `pq`, `ps`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 159) {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ}
    {S : List (GL (Fin k) ℤ)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hQ : MatAt w x.mem (x.regs pq) Q f)
    (hS : GLListAt w x.mem (x.regs ps) S f)
    (hfit : Fits w (f + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length)) :
    ∃ y, ExecWithin w program x y
        (time k (PointFilterW.Heights.matBits Q) (gensBits S) S.length) ∧
      y.regs flag = (if bsGuard Q S then 1 else 0) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pq = x.regs pq ∧ y.regs ps = x.regs ps ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pQ, hpQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  have hQ' := hQ
  rw [hpQ] at hQ'
  have hk : x.mem pQ = k := hQ'.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have hti : time k (PointFilterW.Heights.matBits Q) (gensBits S) S.length =
      symTime k (PointFilterW.Heights.matBits Q) (gensBits S) S.length + 10 := rfl
  by_cases hk2 : k < 2
  · unfold program
    wram_exec [hpQ, hk, hk2]
    refine ⟨?_, by wram_simp [hf]; exact le_refl f, by wram_simp [hf]; omega,
      fun c _ => by wram_simp, by wram_simp [hpQ], by wram_simp, by wram_simp [hbeta],
      by wram_simp [hhalf]⟩
    wram_simp
    rw [ite_eq_right fun h => absurd h.1 (by omega)]
  · unfold program
    wram_exec [hpQ, hk, hk2]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin 159, q ≠ one → q ≠ two → q ≠ zero → q ≠ flag → q ≠ kk →
        x₁.regs q = x.regs q := by
      intro q h₁ h₂ h₃ h₄ h₅
      subst hx₁; wram_simp
    wram_call (symPart_exec hw x₁ (k := k) (F := f) (Q := Q) (S := S)
      (by rw [g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [g₁ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf])
      (by rw [g₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf])
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
      (by rw [g₁ pq (by decide) (by decide) (by decide) (by decide) (by decide), em₁]; exact hQ)
      (by rw [g₁ ps (by decide) (by decide) (by decide) (by decide) (by decide), em₁]; exact hS)
      hfit) with z ⟨hzfl, hzlo, hzhi, hzmem, hzreg⟩
    refine ⟨by omega, ?_, hzlo, hzhi, fun c hc => by rw [hzmem c hc, em₁], ?_, ?_, ?_, ?_⟩
    · rw [hzfl]
      by_cases hc : posDefTest Q ∧ ∀ g ∈ S, IsQIsometry Q g
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc h.2]
    · rw [hzreg pq (by decide) (by decide) (by decide) (by decide) (by decide),
        g₁ pq (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hzreg ps (by decide) (by decide) (by decide) (by decide) (by decide),
        g₁ ps (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hzreg beta (by decide) (by decide) (by decide) (by decide) (by decide),
        g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    · rw [hzreg half (by decide) (by decide) (by decide) (by decide) (by decide),
        g₁ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]

/-- **The guard on renamed registers** (`exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged). -/
theorem exec_rename {r w : ℕ} (g : Fin 159 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ} {S : List (GL (Fin k) ℤ)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hQ : MatAt w x.mem (x.regs (g pq)) Q f)
    (hS : GLListAt w x.mem (x.regs (g ps)) S f)
    (hfit : Fits w (f + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length)) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time k (PointFilterW.Heights.matBits Q) (gensBits S) S.length) ∧
      y.regs (g flag) = (if bsGuard Q S then 1 else 0) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc k (PointFilterW.Heights.matBits Q) (gensBits S) S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g ps) = x.regs (g ps) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ q, (∀ j, g j ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hQ hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GuardW

end SingleExponentialLIP.WordRAM.Lemma16W
