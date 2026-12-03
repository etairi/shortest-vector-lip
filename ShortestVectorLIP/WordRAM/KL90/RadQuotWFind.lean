import ShortestVectorLIP.WordRAM.KL90.RadQuotWReps

/-!
# [KL90] stage W9 on the word RAM: the search of `factIdx`

Word-RAM (Level W) refinement of the search in `factIdx` (`Algorithm/KL90/RadQuotFactors.lean`):
the first index `j < |fs|` with `subB O Lc fs[j]`, where `Lc` is the list of conjugates of a factor
by an element `c`. No result of the paper is proved here.

## The program `FactFindW C` (`C.r + 32` registers: `SubBW` in the first `C.r + 16`, then
`pL, pF, beta, half, frontier, idx, …`)

From `Lc` (`PermListAt`) at `pL`, the factors `fs` (`PermListListAt`) at `pF` and a default index
`x₀` in `idx`, a loop over `j < |fs|` with a found flag: while nothing is found, `SubBW` on
`(Lc, fs[j])`, and the first `j` with flag `1` is put in `idx`. On exit `idx` holds
`((List.range |fs|).find? (subB O Lc fs[·])).getD x₀`. The tests run in scratch above the frontier,
which is unchanged.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace FactFindW

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Input: the conjugated list `Lc` (preserved). -/
abbrev pL : Fin (C.r + 16 + 16) := ⟨C.r + 16, by omega⟩
/-- Input: the factors `fs` (`PermListListAt`; preserved). -/
abbrev pF : Fin (C.r + 16 + 16) := ⟨C.r + 17, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (C.r + 16 + 16) := ⟨C.r + 18, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (C.r + 16 + 16) := ⟨C.r + 19, by omega⟩
/-- The frontier (preserved). -/
abbrev frontier : Fin (C.r + 16 + 16) := ⟨C.r + 20, by omega⟩
/-- Input: the default index; output: the index found. -/
abbrev idx : Fin (C.r + 16 + 16) := ⟨C.r + 21, by omega⟩
/-- The number of factors. -/
abbrev lf : Fin (C.r + 16 + 16) := ⟨C.r + 22, by omega⟩
/-- Loop index. -/
abbrev jj : Fin (C.r + 16 + 16) := ⟨C.r + 23, by omega⟩
/-- `1` once an index is found. -/
abbrev found : Fin (C.r + 16 + 16) := ⟨C.r + 24, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 16 + 16) := ⟨C.r + 25, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (C.r + 16 + 16) := ⟨C.r + 26, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 16 + 16) := ⟨C.r + 27, by omega⟩
/-- `SubBW.pS`. -/
abbrev bS : Fin (C.r + 16 + 16) := ⟨C.r, by omega⟩
/-- `SubBW.pT`. -/
abbrev bT : Fin (C.r + 16 + 16) := ⟨C.r + 1, by omega⟩
/-- `SubBW.beta`. -/
abbrev bbeta : Fin (C.r + 16 + 16) := ⟨C.r + 2, by omega⟩
/-- `SubBW.half`. -/
abbrev bhalf : Fin (C.r + 16 + 16) := ⟨C.r + 3, by omega⟩
/-- `SubBW.frontier`. -/
abbrev bfr : Fin (C.r + 16 + 16) := ⟨C.r + 4, by omega⟩
/-- `SubBW.flag`. -/
abbrev bflag : Fin (C.r + 16 + 16) := ⟨C.r + 5, by omega⟩

/-- The registers of `SubBW` are not the registers of the search. -/
theorem castAdd_ne_mine (C : MembershipCode O) {i : ℕ} (hi : C.r + 16 + i < C.r + 16 + 16)
    (k : Fin (C.r + 16)) : Fin.castAdd 16 k ≠ ⟨C.r + 16 + i, hi⟩ := by
  intro e
  have := congrArg Fin.val e
  simp only [Fin.val_castAdd] at this
  have := k.2
  omega

/-- One index: the test `subB O Lc fs[jj]` unless an index was found before. -/
def body (C : MembershipCode O) : Code .standard (C.r + 16 + 16) := ram[
  if found = zero then [
    t ← pF + one; t ← t + jj; t ← *t;
    bS ← pL; bT ← t; bbeta ← beta; bhalf ← half; bfr ← frontier;
    ⟪(SubBW.program C).rename (Fin.castAdd 16)⟫; t ← bflag;
    if t = one then [ found ← one; idx ← jj ] else [ t ← t ] ]
  else [ t ← t ];
  jj ← jj + one ]

/-- **The search** over the indices `0, …, |fs| - 1`. -/
def program (C : MembershipCode O) : Code .standard (C.r + 16 + 16) := ram[
  one ← #1; zero ← #0; found ← #0; lf ← *pF; jj ← #0; ⟪.loop (.lt jj lf) (body C)⟫ ]

/-- The instruction bound of one index (`s = |Lc|`, `l` a bound on the factor lengths). -/
def bodyTime (C : MembershipCode O) (N s l : ℕ) : ℕ := SubBW.time C N s l + 20

/-- The instruction bound for `k` factors. -/
def time (C : MembershipCode O) (N s l k : ℕ) : ℕ := k * (bodyTime C N s l + 2) + 8

/-- The search predicate. -/
def pred (O : MembershipOracle) {N : ℕ} (Lc : List (Equiv.Perm (Fin N)))
    (fs : List (List (Equiv.Perm (Fin N)))) (j : ℕ) : Bool :=
  subB O Lc (fs.getD j [])

/-- The loop invariant after `j` indices. -/
def Inv (C : MembershipCode O) (w : ℕ) (x : Data (C.r + 16 + 16)) {N : ℕ}
    (Lc : List (Equiv.Perm (Fin N))) (fs : List (List (Equiv.Perm (Fin N)))) (f x₀ j : ℕ)
    (y : Data (C.r + 16 + 16)) : Prop :=
  y.regs pL = x.regs pL ∧ y.regs pF = x.regs pF ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs frontier = f ∧ y.regs lf = fs.length ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs found = (if ((List.range j).find? (pred O Lc fs)).isSome then 1 else 0) ∧
    y.regs idx = ((List.range j).find? (pred O Lc fs)).getD x₀ ∧ (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 4000000 in
/-- **One index** of the search. -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (C.r + 16 + 16)}
    {N f l x₀ : ℕ} {Lc : List (Equiv.Perm (Fin N))} {fs : List (List (Equiv.Perm (Fin N)))}
    (hL : PermListAt w x.mem (x.regs pL) Lc f) (hF : PermListListAt w x.mem (x.regs pF) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + citedPolyBound C.c (N + l))) (y : Data (C.r + 16 + 16))
    (hy : Inv C w x Lc fs f x₀ (y.regs jj) y) (hlt : y.regs jj < fs.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C N Lc.length l) ∧
      Inv C w x Lc fs f x₀ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpL, hpF, hbeta, hhalf, hfr, hlf, hone, hzero, hfound, hidx, hmem⟩ := hy
  have hFf := hF.1
  have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold Inv
  rw [radQ_find?_range_succ]
  cases hfind : (List.range j).find? (pred O Lc fs) with
  | some a =>
    rw [hfind, Option.isSome_some, ite_eq_left rfl] at hfound
    rw [hfind, Option.getD_some] at hidx
    unfold body
    wram_exec [hfound, hzero, hj, hone]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp; exact hpL
    · wram_simp; exact hpF
    · wram_simp; exact hbeta
    · wram_simp; exact hhalf
    · wram_simp; exact hfr
    · wram_simp; exact hlf
    · wram_simp; exact hone
    · wram_simp; exact hzero
    · wram_simp; simpa using hfound
    · wram_simp; simpa using hidx
    · intro a ha; wram_simp; exact hmem a ha
  | none =>
    rw [hfind] at hfound hidx
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hfound
    rw [Option.getD_none] at hidx
    have hFj := hF.2.2 j hlt
    have hpj : x.mem (x.regs pF + 1 + j) = y.mem (x.regs pF + 1 + j) := (hmem _ (by omega)).symm
    have fpj : Fits w (x.regs pF + 1 + j) := hfit.of_le (by omega)
    have fp1 : Fits w (x.regs pF + 1) := hfit.of_le (by omega)
    unfold body
    wram_exec [hfound, hzero, hpF, hone, hj, hpL, hbeta, hhalf, hfr]
    refine WP.name fun y₁ hy₁ => ?_
    have own₁ : ∀ i (hi : C.r + 16 + i < C.r + 16 + 16), 11 ≠ i →
        y₁.regs ⟨C.r + 16 + i, hi⟩ = y.regs ⟨C.r + 16 + i, hi⟩ := by
      intro i hi h₁
      subst hy₁
      have n₀ : (⟨C.r + 16 + i, hi⟩ : Fin (C.r + 16 + 16)) ≠ t := fun h => h₁ (by
        have := congrArg Fin.val h; simp at this; omega)
      have n₁ := castAdd_ne_mine C hi (SubBW.pS (C := C))
      have n₂ := castAdd_ne_mine C hi (SubBW.pT (C := C))
      have n₃ := castAdd_ne_mine C hi (SubBW.beta (C := C))
      have n₄ := castAdd_ne_mine C hi (SubBW.half (C := C))
      have n₅ := castAdd_ne_mine C hi (SubBW.frontier (C := C))
      wram_simp
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [em₁, hmem a ha]
    have hS₁ : PermListAt w y₁.mem (y₁.regs bS) Lc f := by
      have e : y₁.regs bS = x.regs pL := by
        subst hy₁; wram_simp [hpL]
      rw [e]; exact hL.mono_mem m₁
    have hT₁ : PermListAt w y₁.mem (y₁.regs bT) fs[j] f := by
      have e : y₁.regs bT = x.mem (x.regs pF + 1 + j) := by
        subst hy₁; wram_simp [hpF, hone, hj]; exact hpj.symm
      rw [e]; exact hFj.mono_mem m₁
    have hcpb : citedPolyBound C.c (N + fs[j].length) ≤ citedPolyBound C.c (N + l) :=
      membership_citedPolyBound_le C.c (by have := hl j hlt; omega)
    obtain ⟨y₂, hy₂, hfl₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
      SubBW.exec_rename C (Fin.castAdd 16) (Fin.castAdd_injective _ _) hw y₁
        (by show y₁.regs bfr = f; subst hy₁; wram_simp [hfr])
        (by show y₁.regs bbeta = radix w; subst hy₁; wram_simp [hbeta])
        (by show y₁.regs bhalf = w / 2; subst hy₁; wram_simp [hhalf]) hS₁ hT₁
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have own₂ : ∀ i (hi : C.r + 16 + i < C.r + 16 + 16), 11 ≠ i →
        y₂.regs ⟨C.r + 16 + i, hi⟩ = y.regs ⟨C.r + 16 + i, hi⟩ :=
      fun i hi h => (hframe₂ _ (castAdd_ne_mine C hi)).trans (own₁ i hi h)
    have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, m₁ a ha]
    have one₂ : y₂.regs one = 1 := (own₂ 9 _ (by decide)).trans hone
    have jj₂ : y₂.regs jj = j := (own₂ 7 _ (by decide)).trans hj
    have hgetj : fs.getD j [] = fs[j] := List.getD_eq_getElem _ _ hlt
    have htm := SubBW.time_mono C (le_refl N) (le_refl Lc.length) (hl j hlt)
    have hfl₂' : y₂.regs bflag = if pred O Lc fs j = true then 1 else 0 := by
      rw [pred, hgetj]; exact hfl₂
    by_cases hp : pred O Lc fs j = true
    · rw [ite_eq_left hp] at hfl₂'
      wram_exec [hfl₂', one₂, jj₂]
      refine ⟨by unfold bodyTime; omega,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [jj₂]⟩
      · wram_simp; exact (own₂ 0 _ (by decide)).trans hpL
      · wram_simp; exact (own₂ 1 _ (by decide)).trans hpF
      · wram_simp; exact (own₂ 2 _ (by decide)).trans hbeta
      · wram_simp; exact (own₂ 3 _ (by decide)).trans hhalf
      · wram_simp; exact (own₂ 4 _ (by decide)).trans hfr
      · wram_simp; exact (own₂ 6 _ (by decide)).trans hlf
      · wram_simp; exact one₂
      · wram_simp; exact (own₂ 10 _ (by decide)).trans hzero
      · wram_simp [one₂]; simp [hp]
      · wram_simp [jj₂]; simp [hp]
      · intro a ha; wram_simp; exact m₂ a ha
    · have hfl0 : y₂.regs bflag = 0 := by rw [hfl₂', ite_eq_right hp]
      have hne : (0 : ℕ) ≠ 1 := by omega
      wram_exec [hfl0, one₂, jj₂]
      refine ⟨by unfold bodyTime; omega,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [jj₂]⟩
      · wram_simp; exact (own₂ 0 _ (by decide)).trans hpL
      · wram_simp; exact (own₂ 1 _ (by decide)).trans hpF
      · wram_simp; exact (own₂ 2 _ (by decide)).trans hbeta
      · wram_simp; exact (own₂ 3 _ (by decide)).trans hhalf
      · wram_simp; exact (own₂ 4 _ (by decide)).trans hfr
      · wram_simp; exact (own₂ 6 _ (by decide)).trans hlf
      · wram_simp; exact one₂
      · wram_simp; exact (own₂ 10 _ (by decide)).trans hzero
      · wram_simp; rw [(own₂ 8 _ (by decide)).trans hfound]; simp [hp]
      · wram_simp; rw [(own₂ 5 _ (by decide)).trans hidx]; simp [hp]
      · intro a ha; wram_simp; exact m₂ a ha

set_option maxHeartbeats 4000000 in
/-- **The search.** With `Lc` (`PermListAt`, degree `N`) at `pL`, the factors `fs`
(`PermListListAt`) at `pF`, all below the frontier `f`, every factor of length at most `l`, `x₀`
in `idx`, `radix w` and `w / 2` in `beta`, `half`, and `f + (C.c (N + l + 1))^C.c` fitting a word,
the program puts `((List.range |fs|).find? (subB O Lc fs[·])).getD x₀` in `idx`, within
`time C N |Lc| l |fs|` instructions. Memory below `f`, the inputs and the frontier are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 16 + 16))
    {N f l x₀ : ℕ} {Lc : List (Equiv.Perm (Fin N))} {fs : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hidx : x.regs idx = x₀)
    (hL : PermListAt w x.mem (x.regs pL) Lc f) (hF : PermListListAt w x.mem (x.regs pF) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + citedPolyBound C.c (N + l))) :
    ∃ y, ExecWithin w (program C) x y (time C N Lc.length l fs.length) ∧
      y.regs idx = ((List.range fs.length).find? (pred O Lc fs)).getD x₀ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pL = x.regs pL ∧ y.regs pF = x.regs pF ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs frontier = f := by
  have hFf := hF.1
  have hFl := hF.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hFl]
  refine WP.name fun x₁ hx₁ => ?_
  have h0 : Inv C w x Lc fs f x₀ (x₁.regs jj) x₁ := by
    have e : x₁.regs jj = 0 := by subst hx₁; wram_simp
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => by subst hx₁; rfl⟩
    · subst hx₁; wram_simp
    · subst hx₁; wram_simp
    · subst hx₁; wram_simp [hbeta]
    · subst hx₁; wram_simp [hhalf]
    · subst hx₁; wram_simp [hf]
    · subst hx₁; wram_simp [hFl]
    · subst hx₁; wram_simp
    · subst hx₁; wram_simp
    · subst hx₁; wram_simp; simp
    · subst hx₁; wram_simp [hidx]; simp
  have hjj0 : x₁.regs jj = 0 := by subst hx₁; wram_simp
  obtain ⟨z, hz, hI, -⟩ := ExecWithin.loop_count (index := jj) (limit := lf)
    (body := body C) (N := fs.length) (T := bodyTime C N Lc.length l)
    (fun j y => Inv C w x Lc fs f x₀ j y) (fun y hy => hy.2.2.2.2.2.1)
    (fun y hy hlt => body_step C hw (x := x) hL hF hl hfit y hy hlt) (by omega) h0
  refine WP.of_execWithin hz ?_
  obtain ⟨hpL, hpF, hbeta', hhalf', hfr, -, -, -, -, hidx', hmem⟩ := hI
  refine ⟨?_, hidx', hmem, hpL, hpF, hbeta', hhalf', hfr⟩
  rw [hjj0, Nat.sub_zero]
  omega

/-- **The search on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (C.r + 16 + 16) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f l x₀ : ℕ}
    {Lc : List (Equiv.Perm (Fin N))} {fs : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hidx : x.regs (gr idx) = x₀)
    (hL : PermListAt w x.mem (x.regs (gr pL)) Lc f)
    (hF : PermListListAt w x.mem (x.regs (gr pF)) fs f)
    (hl : ∀ k (hk : k < fs.length), fs[k].length ≤ l)
    (hfit : Fits w (f + citedPolyBound C.c (N + l))) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N Lc.length l fs.length) ∧
      y.regs (gr idx) = ((List.range fs.length).find? (pred O Lc fs)).getD x₀ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, -, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hbeta hhalf hidx hL hF hl hfit)
  exact ⟨y, hy, h₁, h₂, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (C : MembershipCode O) {N N' s s' l l' k k' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hl : l ≤ l') (hk : k ≤ k') : time C N s l k ≤ time C N' s' l' k' := by
  have := SubBW.time_mono C hN hs hl
  unfold time bodyTime
  gcongr

end FactFindW

end ShortestVectorLIP.WordRAM.KL90W
