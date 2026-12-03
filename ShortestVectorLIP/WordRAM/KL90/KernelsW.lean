import ShortestVectorLIP.WordRAM.KL90.PairW
import ShortestVectorLIP.WordRAM.Groups.RadicalRemoval5
import ShortestVectorLIP.Algorithm.KL90.Kernels

/-!
# [KL90] toolkit on the word RAM (stage W1): stabilizers and kernels through an action

Word-RAM (Level W) refinements of `homStab` and `kernelGens` of `Algorithm/KL90/Kernels.lean`
(Luk87, Lemma 1.1(8); the stabilizer of points of the image is a pointwise stabilizer in the pair
group). The membership oracle is a `MembershipCode O`. No result of the paper is proved here.

## Programs

* `HomStabW C` (`32 + (16 + (110 + OrderW.bk C))` registers; one shared bank at `32`): from
  generators `S` (degree `n`), images `T` (degree `m`) and points `βs` (a word array), the pair group
  (`PairGensW`), the points `n + β` (`BlockW.loop`), the stabilizer chain (`RadicalRemovalW.PStabW`)
  and the restrictions of its generators to the first block (`RestrListW`): **`homStab O S T βs`
  exactly** (`homStab_eq_perms`; the chain's generators are pair permutations,
  `pair_of_mem_perms_pstabChain`).
* `KernelGensW C`: the points `0, …, m - 1` (`PermOne`), then `HomStabW C`: `kernelGens O S T`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90

/-! ### Level F: `homStab` is read off the stabilizer chain of the pair group -/

section LevelF

variable {n m : ℕ}

/-- `homStab` is the restriction of the generators of the last state of the chain. -/
theorem homStab_eq_perms (O : MembershipOracle) (S : List (Equiv.Perm (Fin n)))
    (T : List (Equiv.Perm (Fin m))) (βs : List (Fin m)) :
    homStab O S T βs =
      (PermGroup.pstabChain O (pairGens S T) (βs.map (Fin.natAdd n))).perms.map fstPerm := by
  rw [homStab_eq, PermGroup.map_fst_pstab]

/-- The generators of the chain of the pair group are pair permutations. -/
theorem pair_of_mem_perms_pstabChain (O : MembershipOracle) (S : List (Equiv.Perm (Fin n)))
    (T : List (Equiv.Perm (Fin m))) (pts : List (Fin (n + m))) :
    ∀ σ ∈ (PermGroup.pstabChain O (pairGens S T) pts).perms, ∃ g h, σ = pairPerm n m g h := by
  intro σ hσ
  have h1 : σ ∈ Subgroup.closure {x | x ∈ (PermGroup.pstab O (pairGens S T) pts).map Prod.fst} := by
    rw [PermGroup.map_fst_pstab]
    exact Subgroup.subset_closure hσ
  rw [PermGroup.closure_pstab] at h1
  have h2 : Subgroup.closure {x | x ∈ pairGens S T} ≤ (PermGroup.sumPerm n m).range := by
    rw [Subgroup.closure_le]
    intro x hx
    have hx' : x ∈ pairGens S T := hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
    have hi' : i < min S.length T.length := by rw [pairGens, List.length_zipWith] at hi; exact hi
    simp only [pairGens, List.getElem_zipWith]
    exact MonoidHom.mem_range.2 ⟨(S[i]'(by omega), T[i]'(by omega)), rfl⟩
  obtain ⟨⟨g, h⟩, e⟩ := MonoidHom.mem_range.1 (h2 (Subgroup.mem_inf.1 h1).1)
  exact ⟨g, h, e.symm⟩

end LevelF

/-! ### `HomStabW` -/

namespace HomStabW

variable {O : MembershipOracle}

/-- The size of the shared bank (that of `PStabW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 16 + (110 + OrderW.bk C)

/-- The shared bank, for `PStabW`: register `j` is register `32 + j`. -/
def sbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (32 + bk C) := ⟨32 + j.val, by omega⟩

/-- The shared bank, for `PairGensW` and `RestrListW`. -/
def pbank (C : MembershipCode O) (j : Fin 32) : Fin (32 + bk C) :=
  ⟨32 + j.val, by have := j.2; unfold bk; omega⟩

/-- The shared bank, for `BlockW`. -/
def bbank (C : MembershipCode O) (j : Fin 16) : Fin (32 + bk C) :=
  ⟨32 + j.val, by have := j.2; unfold bk; omega⟩

theorem sbank_injective (C : MembershipCode O) : (sbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sbank] at this; exact Fin.ext (by omega)

theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pbank] at this; exact Fin.ext (by omega)

theorem bbank_injective (C : MembershipCode O) : (bbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bbank] at this; exact Fin.ext (by omega)

theorem sbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (32 + bk C))
    (hi : i.val < 32) : sbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sbank] at this; omega

theorem pbank_ne (C : MembershipCode O) (j : Fin 32) (i : Fin (32 + bk C)) (hi : i.val < 32) :
    pbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pbank] at this; omega

theorem bbank_ne (C : MembershipCode O) (j : Fin 16) (i : Fin (32 + bk C)) (hi : i.val < 32) :
    bbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bbank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (`PermListAt`, degree `n`; preserved). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the images `T` (`PermListAt`, degree `m`; preserved). -/
abbrev pT : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (32 + M) := ⟨2, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (32 + M) := ⟨3, by omega⟩
/-- Input: the address of the points `βs` (a word array; preserved). -/
abbrev pB : Fin (32 + M) := ⟨4, by omega⟩
/-- Input: the number of points (preserved). -/
abbrev nb : Fin (32 + M) := ⟨5, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + M) := ⟨6, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + M) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨8, by omega⟩
/-- Output: the address of `homStab O S T βs`. -/
abbrev res : Fin (32 + M) := ⟨9, by omega⟩
/-- The address of the pair group. -/
abbrev pP : Fin (32 + M) := ⟨10, by omega⟩
/-- The address of the points `n + β`. -/
abbrev pQ : Fin (32 + M) := ⟨11, by omega⟩
/-- The address of the chain record. -/
abbrev pR : Fin (32 + M) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨14, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨15, by omega⟩
/-- The degree `n + m`. -/
abbrev nmm : Fin (32 + M) := ⟨16, by omega⟩

/-- Bank register `PairGensW.pS`, `PStabW.pS`, `RestrListW.pL`. -/
abbrev b0 {C : MembershipCode O} : Fin (32 + bk C) := ⟨32, by unfold bk; omega⟩
/-- Bank register `PairGensW.pT`, `PStabW.nn`. -/
abbrev b1 {C : MembershipCode O} : Fin (32 + bk C) := ⟨33, by unfold bk; omega⟩
/-- Bank register `PairGensW.frontier`, `PStabW.beta`, `RestrListW.frontier`. -/
abbrev b2 {C : MembershipCode O} : Fin (32 + bk C) := ⟨34, by unfold bk; omega⟩
/-- Bank register `PairGensW.res`, `PStabW.half`, `RestrListW.res`. -/
abbrev b3 {C : MembershipCode O} : Fin (32 + bk C) := ⟨35, by unfold bk; omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev b4 {C : MembershipCode O} : Fin (32 + bk C) := ⟨36, by unfold bk; omega⟩
/-- Bank register `PStabW.res`. -/
abbrev b5 {C : MembershipCode O} : Fin (32 + bk C) := ⟨37, by unfold bk; omega⟩
/-- Bank register `PStabW.pts`, `BlockW.i`. -/
abbrev b6 {C : MembershipCode O} : Fin (32 + bk C) := ⟨38, by unfold bk; omega⟩
/-- Bank register `PStabW.np`, `BlockW.src`. -/
abbrev b7 {C : MembershipCode O} : Fin (32 + bk C) := ⟨39, by unfold bk; omega⟩
/-- Bank register `BlockW.dst`. -/
abbrev b8 {C : MembershipCode O} : Fin (32 + bk C) := ⟨40, by unfold bk; omega⟩
/-- Bank register `RestrListW.oo`. -/
abbrev b10 {C : MembershipCode O} : Fin (32 + bk C) := ⟨42, by unfold bk; omega⟩
/-- Bank register `BlockW.one`, `RestrListW.kv`. -/
abbrev b11 {C : MembershipCode O} : Fin (32 + bk C) := ⟨43, by unfold bk; omega⟩
/-- Bank register `BlockW.off`. -/
abbrev b12 {C : MembershipCode O} : Fin (32 + bk C) := ⟨44, by unfold bk; omega⟩
/-- Bank register `BlockW.sub`. -/
abbrev b13 {C : MembershipCode O} : Fin (32 + bk C) := ⟨45, by unfold bk; omega⟩
/-- Bank register `BlockW.lim`. -/
abbrev b14 {C : MembershipCode O} : Fin (32 + bk C) := ⟨46, by unfold bk; omega⟩

end Regs

/-- **Stabilizers through an action** (`homStab O S T βs`). -/
def program (C : MembershipCode O) : Code .standard (32 + bk C) := ram[
  one ← #1; zero ← #0;
  b0 ← pS; b1 ← pT; b2 ← frontier; ⟪PairGensW.program.rename (pbank C)⟫; pP ← b3;
  frontier ← b2;
  pQ ← frontier; b7 ← pB; b8 ← pQ; b12 ← nn; b13 ← zero; b14 ← nb; b6 ← zero; b11 ← one;
  ⟪BlockW.loop.rename (bbank C)⟫; frontier ← pQ + nb;
  nmm ← nn + mm; b0 ← pP; b1 ← nmm; b2 ← beta; b3 ← half; b4 ← frontier; b6 ← pQ; b7 ← nb;
  ⟪(PStabW.program C).rename (sbank C)⟫; pR ← b5; frontier ← b4;
  t ← pR + one; t ← *t; b0 ← t; b10 ← zero; b11 ← nn; b2 ← frontier;
  ⟪RestrListW.program.rename (pbank C)⟫; res ← b3; frontier ← b2 ]

/-- The instruction bound for degrees `n`, `m`, `s = min |S| |T|` generators and `np` points. -/
def time (C : MembershipCode O) (n m s np : ℕ) : ℕ :=
  PairGensW.time n m s + (9 * np + 2) + PStabW.time C (n + m) s np +
    RestrListW.time n ((n + m) * (n + m)) + 40

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n m s np : ℕ) : ℕ :=
  n + m + PairGensW.alloc n m s + np + PStabW.alloc C (n + m) s np +
    RestrListW.alloc n ((n + m) * (n + m))

set_option maxHeartbeats 4000000 in
/-- **Stabilizers through an action.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `S` (degree `n`) at `pS` and images `T` (degree `m`) at `pT` (`PermListAt`), the points
`βs` as a word array at `pB` (`|βs|` in `nb`), all below the frontier `f`, `n`, `m` in `nn`, `mm`,
and `f + alloc C n m (min |S| |T|) |βs|` fitting a word, the program writes `homStab O S T βs`
(`PermListAt`) at the address in `res`, within `time C n m (min |S| |T|) |βs|` instructions.
Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C)) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))} {βs : List (Fin m)}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hmm : x.regs mm = m)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hB : WordsAt x.mem (x.regs pB) (βs.map Fin.val) f) (hnb : x.regs nb = βs.length)
    (hfit : Fits w (f + alloc C n m (min S.length T.length) βs.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n m (min S.length T.length) βs.length) ∧
      PermListAt w y.mem (y.regs res) (homStab O S T βs) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C n m (min S.length T.length) βs.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧
      y.regs nn = n ∧ y.regs mm = m ∧ y.regs pB = x.regs pB ∧ y.regs nb = βs.length ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨s, hs⟩ : ∃ s, min S.length T.length = s := ⟨_, rfl⟩
  rw [hs] at hfit ⊢
  have hal : alloc C n m s βs.length = n + m + PairGensW.alloc n m s + βs.length +
      PStabW.alloc C (n + m) s βs.length + RestrListW.alloc n ((n + m) * (n + m)) := rfl
  have hBf := hB.1
  rw [List.length_map] at hBf
  have hPA : 1 ≤ PairGensW.alloc n m s := by unfold PairGensW.alloc; omega
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf]
  -- the pair group
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ q : Fin (32 + bk C), q.val < 32 → q ≠ one → q ≠ zero → y₁.regs q = x.regs q := by
    intro q hq h1 h2
    have e0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have e1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have e2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    subst hy₁; wram_simp
  wram_call (PairGensW.exec (y₁.comap (pbank C)) (f := f) (S := S) (T := T)
      (by show y₁.regs b2 = f; subst hy₁; wram_simp [hf])
      (by show PermListAt w y₁.mem (y₁.regs b0) S f; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs b1) T f; subst hy₁; wram_simp; exact hT)
      (by rw [hs]; exact hfit.of_le (by omega)))
    renamed (pbank_injective C) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hout₂⟩
  rw [hs] at hfr₂
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b2 = v := ⟨_, rfl⟩
  have hP₂' : PermListAt w y₂.mem f (pairGens S T) F₁ := by rw [← hF₁]; exact hP₂
  have hF₁hi : F₁ ≤ f + PairGensW.alloc n m s := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f ≤ F₁ := by have := hP₂'.1; omega
  have k₂ : ∀ q : Fin (32 + bk C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => pbank_ne C k q hq
  have hres₂' : y₂.regs b3 = f := hres₂
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  have y₂pB : y₂.regs pB = x.regs pB := by rw [k₂ pB (by simp)]; exact g₁ pB (by simp) (by simp) (by simp)
  have y₂nn : y₂.regs nn = n := by
    rw [k₂ nn (by simp), g₁ nn (by simp) (by simp) (by simp), hnn]
  have y₂nb : y₂.regs nb = βs.length := by
    rw [k₂ nb (by simp), g₁ nb (by simp) (by simp) (by simp), hnb]
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hres₂', hF₁, y₂one, y₂zero, y₂pB, y₂nn, y₂nb]
  -- the points `n + β`
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hval : ∀ k < βs.length, Fits w ((y₃.comap (bbank C)).mem (x.regs pB + k) + n) := by
    intro k hk
    show Fits w (y₃.mem (x.regs pB + k) + n)
    rw [em₃, m₂ _ (by omega), hB.2 k (by rw [List.length_map]; exact hk),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map]
    exact hfit.of_le (by have := (βs[k]).2; omega)
  obtain ⟨y₄, hy₄, ⟨hdone₄, hrest₄, -⟩, hout₄⟩ :=
    ExecWithin.rename_post (bbank_injective C) (BlockW.loop_exec (y₃.comap (bbank C))
      (Sb := x.regs pB) (D := F₁) (Off := n) (Sub := 0) (K := βs.length)
      (by show y₃.regs b7 = x.regs pB; subst hy₃; wram_simp)
      (by show y₃.regs b8 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs b12 = n; subst hy₃; wram_simp)
      (by show y₃.regs b13 = 0; subst hy₃; wram_simp)
      (by show y₃.regs b11 = 1; subst hy₃; wram_simp)
      (by show y₃.regs b14 = βs.length; subst hy₃; wram_simp)
      (by show y₃.regs b6 = 0; subst hy₃; wram_simp)
      (by omega) (hfit.of_le (by omega)) hval)
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ q : Fin (32 + bk C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => bbank_ne C k q hq
  have y₄Q : y₄.regs pQ = F₁ := by rw [k₄ pQ (by simp)]; subst hy₃; wram_simp
  have y₄nb : y₄.regs nb = βs.length := by rw [k₄ nb (by simp)]; subst hy₃; wram_simp [y₂nb]
  have y₄nn : y₄.regs nn = n := by rw [k₄ nn (by simp)]; subst hy₃; wram_simp [y₂nn]
  have y₄mm : y₄.regs mm = m := by
    rw [k₄ mm (by simp)]; subst hy₃; wram_simp
    rw [k₂ mm (by simp), g₁ mm (by simp) (by simp) (by simp), hmm]
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp
    rw [k₂ beta (by simp), g₁ beta (by simp) (by simp) (by simp), hbeta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by simp)]; subst hy₃; wram_simp
    rw [k₂ half (by simp), g₁ half (by simp) (by simp) (by simp), hhalf]
  have y₄P : y₄.regs pP = f := by rw [k₄ pP (by simp)]; subst hy₃; wram_simp
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hy₃; wram_simp [y₂one]
  have y₄zero : y₄.regs zero = 0 := by rw [k₄ zero (by simp)]; subst hy₃; wram_simp [y₂zero]
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha =>
    (hrest₄ a (by omega)).trans (by show y₃.mem a = y₂.mem a; rw [em₃])
  have hQ₄ : WordsAt y₄.mem F₁ ((βs.map (Fin.natAdd n)).map Fin.val) (F₁ + βs.length) := by
    refine ⟨by simp, fun k hk => ?_⟩
    simp only [List.length_map] at hk
    refine (hdone₄ k hk).trans ?_
    show y₃.mem (x.regs pB + k) + n - 0 = _
    rw [em₃, m₂ _ (by omega), hB.2 k (by rw [List.length_map]; exact hk),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
      List.getD_eq_getElem _ _ (by simp; exact hk)]
    simp only [List.getElem_map, Fin.val_natAdd]
    omega
  have hP₄ : PermListAt w y₄.mem f (pairGens S T) (F₁ + βs.length) :=
    (hP₂'.mono_mem m₄).mono (by omega)
  have f₂ : Fits w (F₁ + βs.length) := hfit.of_le (by omega)
  have f₃ : Fits w (n + m) := hfit.of_le (by omega)
  wram_exec [y₄Q, y₄nb, y₄nn, y₄mm, y₄beta, y₄half, y₄P]
  -- the stabilizer chain
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (PStabW.exec C hw (y₅.comap (sbank C)) (N := n + m) (f := F₁ + βs.length)
      (P := F₁) (S := pairGens S T) (βs := βs.map (Fin.natAdd n))
      (by show y₅.regs b4 = F₁ + βs.length; subst hy₅; wram_simp)
      (by show y₅.regs b1 = n + m; subst hy₅; wram_simp)
      (by show y₅.regs b2 = radix w; subst hy₅; wram_simp)
      (by show y₅.regs b3 = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs b0) (pairGens S T) (F₁ + βs.length)
          subst hy₅; wram_simp; exact hP₄)
      (by show y₅.regs b6 = F₁; subst hy₅; wram_simp)
      (by show y₅.regs b7 = (βs.map (Fin.natAdd n)).length; subst hy₅; wram_simp
          rw [List.length_map])
      (by show WordsAt y₅.mem F₁ _ _; rw [em₅]; exact hQ₄)
      (by
        rw [pairGens, List.length_zipWith, hs, List.length_map]
        exact hfit.of_le (by omega)))
    renamed (sbank_injective C) with y₆ ⟨⟨hst₆, hlo₆, hfr₆, hmem₆, -, -, -, -, -, -⟩, hout₆⟩
  rw [pairGens, List.length_zipWith, hs, List.length_map] at hfr₆
  obtain ⟨R, hR⟩ : ∃ v, y₆.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₆.regs b4 = v := ⟨_, rfl⟩
  have hst₆' : StabChainAt w y₆.mem R
      (PermGroup.pstabChain O (pairGens S T) (βs.map (Fin.natAdd n))) F₃ := by
    rw [← hR, ← hF₃]; exact hst₆
  have hF₃hi : F₃ ≤ F₁ + βs.length + PStabW.alloc C (n + m) s βs.length := by
    rw [← hF₃]; exact hfr₆
  have hRlo : F₁ + βs.length ≤ R := by rw [← hR]; exact hlo₆
  have k₆ : ∀ q : Fin (32 + bk C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => sbank_ne C k q hq
  have y₆one : y₆.regs one = 1 := by rw [k₆ one (by simp)]; subst hy₅; wram_simp [y₄one]
  have y₆zero : y₆.regs zero = 0 := by rw [k₆ zero (by simp)]; subst hy₅; wram_simp [y₄zero]
  have y₆nn : y₆.regs nn = n := by rw [k₆ nn (by simp)]; subst hy₅; wram_simp [y₄nn]
  have hR1 : R + 1 < F₃ := by have := hst₆'.1; omega
  have hperms := hst₆'.2.2.1
  have hplen := RemRadF.length_perms_pstabChain_le O (pairGens S T) (βs.map (Fin.natAdd n))
  have hRT := RestrListW.time_mono (k := n) (k' := n) le_rfl hplen
  have hRA := RestrListW.alloc_mono (k := n) (k' := n) le_rfl hplen
  have f₄ : Fits w (R + 1) := hfit.of_le (by omega)
  wram_exec [hR, hF₃, y₆one, y₆zero, y₆nn]
  -- the restrictions
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  wram_call (RestrListW.exec_fst (y₇.comap (pbank C)) (n := n) (m := m) (f := F₃)
      (L := (PermGroup.pstabChain O (pairGens S T) (βs.map (Fin.natAdd n))).perms)
      (by show y₇.regs b2 = F₃; subst hy₇; wram_simp)
      (by show PermListAt w y₇.mem (y₇.regs b0) _ F₃; subst hy₇; wram_simp; exact hperms)
      (by show y₇.regs b10 = 0; subst hy₇; wram_simp)
      (by show y₇.regs b11 = n; subst hy₇; wram_simp)
      (pair_of_mem_perms_pstabChain O S T _)
      (hfit.of_le (by omega)))
    renamed (pbank_injective C) with y₈ ⟨⟨hres₈, hL₈, hfr₈, hmem₈, -, -, -⟩, hout₈⟩
  have k₈ : ∀ q : Fin (32 + bk C), q.val < 32 → y₈.regs q = y₇.regs q :=
    fun q hq => hout₈ q fun k => pbank_ne C k q hq
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₈.regs b2 = v := ⟨_, rfl⟩
  have hres₈' : y₈.regs b3 = F₃ := hres₈
  have hF₄hi : F₄ ≤ F₃ + RestrListW.alloc n
      (PermGroup.pstabChain O (pairGens S T) (βs.map (Fin.natAdd n))).perms.length := by
    rw [← hF₄]; exact hfr₈
  have hPGT : PairGensW.time n m (min S.length T.length) = PairGensW.time n m s := by rw [hs]
  have hPT : PStabW.time C (n + m) (pairGens S T).length (βs.map (Fin.natAdd n)).length =
      PStabW.time C (n + m) s βs.length := by
    rw [pairGens, List.length_zipWith, hs, List.length_map]
  have hF₃lo : R + 1 < F₃ := hR1
  wram_exec [hres₈', hF₄]
  have back : y₈.regs pS = x.regs pS ∧ y₈.regs pT = x.regs pT ∧ y₈.regs nn = x.regs nn ∧
      y₈.regs mm = x.regs mm ∧ y₈.regs pB = x.regs pB ∧ y₈.regs nb = x.regs nb ∧
      y₈.regs beta = x.regs beta ∧ y₈.regs half = x.regs half := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · refine (k₈ _ (by simp)).trans ?_; subst hy₇; wram_simp
      refine (k₆ _ (by simp)).trans ?_; subst hy₅; wram_simp
      refine (k₄ _ (by simp)).trans ?_; subst hy₃; wram_simp
      refine (k₂ _ (by simp)).trans ?_; exact g₁ _ (by simp) (by simp) (by simp)
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := back
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, by wram_simp [b₁],
    by wram_simp [b₂], by wram_simp [b₃, hnn], by wram_simp [b₄, hmm], by wram_simp [b₅],
    by wram_simp [b₆, hnb], by wram_simp [b₇, hbeta], by wram_simp [b₈, hhalf]⟩
  · wram_simp
    rw [homStab_eq_perms, ← hF₄]
    exact hL₈
  · wram_simp
    rw [hmem₈ a (by omega), em₇, hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha]

/-- **`HomStabW` on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (32 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))} {βs : List (Fin m)}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n) (hmm : x.regs (gr mm) = m)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (gr pS)) S f) (hT : PermListAt w x.mem (x.regs (gr pT)) T f)
    (hB : WordsAt x.mem (x.regs (gr pB)) (βs.map Fin.val) f) (hnb : x.regs (gr nb) = βs.length)
    (hfit : Fits w (f + alloc C n m (min S.length T.length) βs.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y
        (time C n m (min S.length T.length) βs.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (homStab O S T βs) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧
      y.regs (gr frontier) ≤ f + alloc C n m (min S.length T.length) βs.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pT) = x.regs (gr pT) ∧ y.regs (gr nn) = n ∧ y.regs (gr mm) = m ∧
      y.regs (gr pB) = x.regs (gr pB) ∧ y.regs (gr nb) = βs.length ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hgr
      (exec C hw (x.comap gr) hf hnn hmm hbeta hhalf hS hT hB hnb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end HomStabW

/-! ### `KernelGensW` -/

namespace KernelGensW

variable {O : MembershipOracle}

/-- The size of the bank (that of `HomStabW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 32 + HomStabW.bk C

/-- The bank of `HomStabW` (and of `PermOne`): register `j` is register `16 + j`. -/
def hbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

/-- The bank, for `PermOne`. -/
def obank (C : MembershipCode O) (j : Fin 12) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

theorem hbank_injective (C : MembershipCode O) : (hbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [hbank] at this; exact Fin.ext (by omega)

theorem obank_injective (C : MembershipCode O) : (obank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [obank] at this; exact Fin.ext (by omega)

theorem hbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C))
    (hi : i.val < 16) : hbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [hbank] at this; omega

theorem obank_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    obank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [obank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (preserved). -/
abbrev pS : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the images `T` (preserved). -/
abbrev pT : Fin (16 + M) := ⟨1, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (16 + M) := ⟨2, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨6, by omega⟩
/-- Output: the address of `kernelGens O S T`. -/
abbrev res : Fin (16 + M) := ⟨7, by omega⟩
/-- Scratch: the address of the points `0, …, m - 1`. -/
abbrev t : Fin (16 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨9, by omega⟩
/-- Bank register `HomStabW.pS`. -/
abbrev h0 {C : MembershipCode O} : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `HomStabW.pT`. -/
abbrev h1 {C : MembershipCode O} : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `HomStabW.nn`, `PermOne.frontier`. -/
abbrev h2 {C : MembershipCode O} : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `HomStabW.mm`, `PermOne.res`. -/
abbrev h3 {C : MembershipCode O} : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `HomStabW.pB`, `PermOne.n`. -/
abbrev h4 {C : MembershipCode O} : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register `HomStabW.nb`. -/
abbrev h5 {C : MembershipCode O} : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩
/-- Bank register `HomStabW.beta`. -/
abbrev h6 {C : MembershipCode O} : Fin (16 + bk C) := ⟨22, by unfold bk; omega⟩
/-- Bank register `HomStabW.half`. -/
abbrev h7 {C : MembershipCode O} : Fin (16 + bk C) := ⟨23, by unfold bk; omega⟩
/-- Bank register `HomStabW.frontier`. -/
abbrev h8 {C : MembershipCode O} : Fin (16 + bk C) := ⟨24, by unfold bk; omega⟩
/-- Bank register `HomStabW.res`. -/
abbrev h9 {C : MembershipCode O} : Fin (16 + bk C) := ⟨25, by unfold bk; omega⟩

end Regs

/-- **Kernels** (`kernelGens O S T`): the identity of `Fin m` (its entries are the points
`0, …, m - 1`), then `HomStabW` at those points. -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; h2 ← frontier; h4 ← mm; ⟪PermOne.program.rename (obank C)⟫; t ← h3; t ← t + one;
  frontier ← h2;
  h0 ← pS; h1 ← pT; h2 ← nn; h3 ← mm; h4 ← t; h5 ← mm; h6 ← beta; h7 ← half; h8 ← frontier;
  ⟪(HomStabW.program C).rename (hbank C)⟫; res ← h9; frontier ← h8 ]

/-- The instruction bound. -/
def time (C : MembershipCode O) (n m s : ℕ) : ℕ :=
  PermOne.time m + HomStabW.time C n m s m + 20

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n m s : ℕ) : ℕ := PermOne.alloc m + HomStabW.alloc C n m s m

/-- The points `0, …, m - 1` are the entries of the identity. -/
theorem ofFn_one_eq (m : ℕ) :
    List.ofFn (fun i : Fin m => ((1 : Equiv.Perm (Fin m)) i : ℕ)) = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

set_option maxHeartbeats 2000000 in
/-- **Kernels.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `S` (degree `n`)
at `pS` and images `T` (degree `m`) at `pT` below the frontier `f`, `n`, `m` in `nn`, `mm`, the
program writes `kernelGens O S T` (`PermListAt`) at the address in `res`, within
`time C n m (min |S| |T|)` instructions and `alloc C n m (min |S| |T|)` cells. Memory below `f` and
the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {n m f : ℕ}
    {S : List (Equiv.Perm (Fin n))} {T : List (Equiv.Perm (Fin m))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hmm : x.regs mm = m)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + alloc C n m (min S.length T.length))) :
    ∃ y, ExecWithin w (program C) x y (time C n m (min S.length T.length)) ∧
      PermListAt w y.mem (y.regs res) (kernelGens O S T) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C n m (min S.length T.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pT = x.regs pT ∧
      y.regs nn = n ∧ y.regs mm = m ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C n m (min S.length T.length) =
      PermOne.alloc m + HomStabW.alloc C n m (min S.length T.length) m := rfl
  have hOA : 1 ≤ PermOne.alloc m := by unfold PermOne.alloc; omega
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hmm]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermOne.exec (y₁.comap (obank C)) (N := m) (f := f)
      (by show y₁.regs h2 = f; subst hy₁; wram_simp)
      (by show y₁.regs h4 = m; subst hy₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (obank_injective C) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F, hF⟩ : ∃ v, y₂.regs h2 = v := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin m)) F := by rw [← hF]; exact hP₂
  have hFhi : F ≤ f + PermOne.alloc m := by rw [← hF]; exact hfr₂
  have hFlo : f + 1 + m ≤ F := hP₂'.1
  have hres₂' : y₂.regs h3 = f := hres₂
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => obank_ne C k q hq
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  have back₂ : ∀ q : Fin (16 + bk C), q.val < 6 → y₂.regs q = x.regs q := by
    intro q hq
    rw [k₂ q (by omega)]
    have e1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have e2 : q ≠ h2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e3 : q ≠ h4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    subst hy₁; wram_simp
  have hB : WordsAt y₂.mem (f + 1) ((List.finRange m).map Fin.val) F := by
    rw [← ofFn_one_eq]; exact hP₂'.wordsAt
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', y₂one, hF, back₂ pS (by simp), back₂ pT (by simp), back₂ nn (by simp),
    back₂ mm (by simp), back₂ beta (by simp), back₂ half (by simp), hnn, hmm, hbeta, hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (HomStabW.exec C hw (y₃.comap (hbank C)) (n := n) (m := m) (f := F) (S := S)
      (T := T) (βs := List.finRange m)
      (by show y₃.regs h8 = F; subst hy₃; wram_simp)
      (by show y₃.regs h2 = n; subst hy₃; wram_simp)
      (by show y₃.regs h3 = m; subst hy₃; wram_simp)
      (by show y₃.regs h6 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs h7 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs h0) S F; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono (by omega))
      (by show PermListAt w y₃.mem (y₃.regs h1) T F; subst hy₃; wram_simp
          exact (hT.mono_mem m₂).mono (by omega))
      (by show WordsAt y₃.mem (y₃.regs h4) _ F; subst hy₃; wram_simp; exact hB)
      (by show y₃.regs h5 = (List.finRange m).length; subst hy₃; wram_simp
          rw [List.length_finRange])
      (by rw [List.length_finRange]; exact hfit.of_le (by omega)))
    renamed (hbank_injective C) with y₄
      ⟨⟨hL₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -, -, -, -⟩, hout₄⟩
  rw [List.length_finRange] at hfr₄
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => hbank_ne C k q hq
  obtain ⟨R, hR⟩ : ∃ v, y₄.regs h9 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs h8 = v := ⟨_, rfl⟩
  have hL₄' : PermListAt w y₄.mem R (homStab O S T (List.finRange m)) F₂ := by
    rw [← hR, ← hF₂]; exact hL₄
  have hRlo : F ≤ R := by rw [← hR]; exact hlo₄
  have hF₂hi : F₂ ≤ F + HomStabW.alloc C n m (min S.length T.length) m := by
    rw [← hF₂]; exact hfr₄
  have hHT : HomStabW.time C n m (min S.length T.length) (List.finRange m).length =
      HomStabW.time C n m (min S.length T.length) m := by rw [List.length_finRange]
  wram_exec [hR, hF₂]
  have back : ∀ q : Fin (16 + bk C), q.val < 6 → y₄.regs q = x.regs q := by
    intro q hq
    rw [k₄ q (by omega)]
    have e1 : q ≠ h0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e2 : q ≠ h1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e3 : q ≠ h2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e4 : q ≠ h3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e5 : q ≠ h4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e6 : q ≠ h5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have e7 : q ≠ h6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    have e8 : q ≠ h7 := Fin.ne_of_val_ne (by show q.val ≠ 23; omega)
    have e9 : q ≠ h8 := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
    have e10 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e11 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    subst hy₃; wram_simp
    exact back₂ q hq
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [back pS (by simp)], by wram_simp [back pT (by simp)],
    by wram_simp [back nn (by simp), hnn], by wram_simp [back mm (by simp), hmm],
    by wram_simp [back beta (by simp), hbeta], by wram_simp [back half (by simp), hhalf]⟩
  · wram_simp
    exact hL₄'
  · wram_simp
    rw [hmem₄ a (by omega), em₃, m₂ a ha]

end KernelGensW

end ShortestVectorLIP.WordRAM.KL90W
