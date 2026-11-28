import SingleExponentialLIP.Algorithm.HalvingTools
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5

/-!
# Tools of the halving step (Lemma 16) on the word RAM, part 3: kernels of auxiliary actions

Continuation of `WordRAM/Linear/HalvingTools.lean`: the word-RAM (Level W) routine refining
exactly `kerGensF` of `Algorithm/HalvingTools.lean` (Lemma 16 of the paper, "Kernels and preimages
are thus permutation-group computations"): the generators of the kernel `{g ∈ ⟨gens⟩ | α g = 1}`
of an auxiliary permutation action `α` of the generators, by the pointwise stabilizer
(`PermGroup.pstab`) of the second block of `M/3M ⊔ Fin k` under the combined permutations
`combinedPermFun α`, the programs evaluated on the matrices, compressed by `matPrune`. It follows
the allocation discipline of `docs/BIGNUM_BRIEF.md` and the hazard note there (the arrays written
after a cited call are allocated after it). No numbered statement of the paper is proved here.

## Level F

* `kerGensF_eq`: `kerGensF M gens α = matPrune M [] (stabGensAt M gens (combinedPermFun α) pts)`
  for the points `pts = (List.finRange k).map (Fin.natAdd (3 ^ d))` (by definition).
* `length_stabGensAt_le`: at most `N²` generators before pruning (`N = 3^d + k`).

## The program

`KerGensW` (`C.r + 249` registers: the bank `0, …, C.r + 225` shared by `PermOf3ListW`,
`SumPermW`, `ChainRepsW.front` and `MatPruneW`, own registers from `C.r + 226`):
`3^d` by repeated multiplication, the permutations `permOf3 g` (`PermOf3ListW`), the combined
permutations `sumPerm (permOf3 g) (α g)` (`SumPermW`, from the input list `gens.map α`), the word
array of the points `3^d + j`, the generators of the pointwise stabilizer with inverses
(`ChainRepsW.front`, one membership call per pruning step), their matrices as a `GLListAt`, and
`MatPruneW`. `time` and `alloc` are explicit sums of the components' bounds, with the number
`s = |stabGensAt …|` of generators before pruning (`s ≤ N²`).
-/

namespace SingleExponentialLIP.WordRAM.HalvingToolsW

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.BalancedSplitF RadicalRemovalW

/-! ### Level F -/

section KerF

/-- The points of the second block, `3^d + j` for `j < k`. -/
abbrev kerPts (d k : ℕ) : List (Fin (3 ^ d + k)) := (List.finRange k).map (Fin.natAdd (3 ^ d))

/-- **`kerGensF` through `stabGensAt`** (by definition). -/
theorem kerGensF_eq {d k : ℕ} (M : MembershipOracle) (gens : List (GL (Fin d) ℤ))
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) :
    kerGensF M gens α = matPrune M [] (RadicalRemoval.stabGensAt M gens (combinedPermFun α)
      (kerPts d k)) :=
  rfl

/-- **At most `N²` generators before pruning.** -/
theorem length_stabGensAt_le {Γ : Type*} [Group Γ] {N : ℕ} (O : MembershipOracle) (S : List Γ)
    (fa : Γ → Equiv.Perm (Fin N)) (pts : List (Fin N)) :
    (RadicalRemoval.stabGensAt O S fa pts).length ≤ N * N := by
  have h := RemRadF.length_perms_pstabChain_le O (S.map fa) pts
  unfold RadicalRemoval.stabGensAt
  rw [List.length_map]
  have e : (PermGroup.pstab O (S.map fa) pts).length =
      (PermGroup.pstabChain O (S.map fa) pts).perms.length := by
    simp [PermGroup.pstab, PermGroup.ChainState.perms]
  omega

/-- The values of the points. -/
theorem kerPts_getD (d k c : ℕ) (hc : c < k) :
    ((kerPts d k).map Fin.val).getD c 0 = 3 ^ d + c := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

/-- The number of points. -/
theorem length_kerPts_map (d k : ℕ) : ((kerPts d k).map Fin.val).length = k := by
  simp

/-- A write below a permutation keeps it. -/
theorem permAt_update_of_lt {w : ℕ} {m : ℕ → ℕ} {p N f a v : ℕ} {σ : Equiv.Perm (Fin N)}
    (h : PermAt w m p σ f) (ha : a < p) : PermAt w (Function.update m a v) p σ f :=
  ⟨h.1, by rw [Function.update_of_ne (by omega)]; exact h.2.1,
    fun i => by rw [Function.update_of_ne (by omega)]; exact h.2.2 i⟩

end KerF

/-! ### Registers -/

namespace KerGensW

variable {O : MembershipOracle}

section Regs

variable {C : MembershipCode O}

/-- `PermOf3ListW.pl` in the bank. -/
abbrev poPl : Fin (C.r + 249) := ⟨32, by omega⟩
/-- `PermOf3ListW.beta` in the bank. -/
abbrev poBeta : Fin (C.r + 249) := ⟨33, by omega⟩
/-- `PermOf3ListW.frontier` in the bank. -/
abbrev poFr : Fin (C.r + 249) := ⟨34, by omega⟩
/-- `PermOf3ListW.res` in the bank. -/
abbrev poRes : Fin (C.r + 249) := ⟨35, by omega⟩
/-- `SumPermW.pa` in the bank. -/
abbrev spPa : Fin (C.r + 249) := ⟨0, by omega⟩
/-- `SumPermW.pb` in the bank. -/
abbrev spPb : Fin (C.r + 249) := ⟨1, by omega⟩
/-- `SumPermW.frontier` in the bank. -/
abbrev spFr : Fin (C.r + 249) := ⟨2, by omega⟩
/-- `SumPermW.res` in the bank. -/
abbrev spRes : Fin (C.r + 249) := ⟨3, by omega⟩
/-- `ChainRepsW.pS` in the bank. -/
abbrev crPS : Fin (C.r + 249) := ⟨0, by omega⟩
/-- `ChainRepsW.pSc` in the bank. -/
abbrev crPSc : Fin (C.r + 249) := ⟨1, by omega⟩
/-- `ChainRepsW.nn` in the bank. -/
abbrev crNn : Fin (C.r + 249) := ⟨2, by omega⟩
/-- `ChainRepsW.pts` in the bank. -/
abbrev crPts : Fin (C.r + 249) := ⟨3, by omega⟩
/-- `ChainRepsW.np` in the bank. -/
abbrev crNp : Fin (C.r + 249) := ⟨4, by omega⟩
/-- `ChainRepsW.dd` in the bank. -/
abbrev crDd : Fin (C.r + 249) := ⟨5, by omega⟩
/-- `ChainRepsW.beta` in the bank. -/
abbrev crBeta : Fin (C.r + 249) := ⟨6, by omega⟩
/-- `ChainRepsW.half` in the bank. -/
abbrev crHalf : Fin (C.r + 249) := ⟨7, by omega⟩
/-- `ChainRepsW.frontier` in the bank. -/
abbrev crFr : Fin (C.r + 249) := ⟨8, by omega⟩
/-- `ChainRepsW.resH` in the bank. -/
abbrev crResH : Fin (C.r + 249) := ⟨9, by omega⟩
/-- `MatPruneW.pl` in the bank. -/
abbrev mpPl : Fin (C.r + 249) := ⟨C.r + 58, by omega⟩
/-- `MatPruneW.beta` in the bank. -/
abbrev mpBeta : Fin (C.r + 249) := ⟨C.r + 59, by omega⟩
/-- `MatPruneW.half` in the bank. -/
abbrev mpHalf : Fin (C.r + 249) := ⟨C.r + 60, by omega⟩
/-- `MatPruneW.frontier` in the bank. -/
abbrev mpFr : Fin (C.r + 249) := ⟨C.r + 61, by omega⟩
/-- `MatPruneW.res` in the bank. -/
abbrev mpRes : Fin (C.r + 249) := ⟨C.r + 62, by omega⟩
/-- The generators `gens` (`GLListAt`; preserved). -/
abbrev pg : Fin (C.r + 249) := ⟨C.r + 226, by omega⟩
/-- The permutations `gens.map α` (`PermListAt`; preserved). -/
abbrev pa : Fin (C.r + 249) := ⟨C.r + 227, by omega⟩
/-- The number `k` of auxiliary symbols (preserved). -/
abbrev kk : Fin (C.r + 249) := ⟨C.r + 228, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (C.r + 249) := ⟨C.r + 229, by omega⟩
/-- The radix (preserved). -/
abbrev beta : Fin (C.r + 249) := ⟨C.r + 230, by omega⟩
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin (C.r + 249) := ⟨C.r + 231, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 249) := ⟨C.r + 232, by omega⟩
/-- The result: the address of the list `kerGensF O gens α` (`GLListAt`). -/
abbrev res : Fin (C.r + 249) := ⟨C.r + 233, by omega⟩
/-- The number of generators. -/
abbrev n : Fin (C.r + 249) := ⟨C.r + 234, by omega⟩
/-- `3 ^ d`. -/
abbrev p3 : Fin (C.r + 249) := ⟨C.r + 235, by omega⟩
/-- The degree `N = 3^d + k`. -/
abbrev nN : Fin (C.r + 249) := ⟨C.r + 236, by omega⟩
/-- Loop index. -/
abbrev i : Fin (C.r + 249) := ⟨C.r + 237, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 249) := ⟨C.r + 238, by omega⟩
/-- Scratch. -/
abbrev u : Fin (C.r + 249) := ⟨C.r + 239, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 249) := ⟨C.r + 240, by omega⟩
/-- Constant two. -/
abbrev two : Fin (C.r + 249) := ⟨C.r + 241, by omega⟩
/-- Constant three. -/
abbrev three : Fin (C.r + 249) := ⟨C.r + 242, by omega⟩
/-- The list `gens.map permOf3`. -/
abbrev P3 : Fin (C.r + 249) := ⟨C.r + 243, by omega⟩
/-- The list of the combined permutations. -/
abbrev CP : Fin (C.r + 249) := ⟨C.r + 244, by omega⟩
/-- The word array of the points. -/
abbrev PT : Fin (C.r + 249) := ⟨C.r + 245, by omega⟩
/-- The generators of the pointwise stabilizer with inverses (`GLPairListAt`). -/
abbrev PR : Fin (C.r + 249) := ⟨C.r + 246, by omega⟩
/-- Their matrices (`GLListAt`). -/
abbrev GLl : Fin (C.r + 249) := ⟨C.r + 247, by omega⟩
/-- The number of generators of the pointwise stabilizer. -/
abbrev np2 : Fin (C.r + 249) := ⟨C.r + 248, by omega⟩

end Regs

/-- `ChainRepsW` fits in the bank. -/
theorem bankCR (C : MembershipCode O) : 32 + (178 + OrderW.bk C) ≤ C.r + 249 := by
  unfold OrderW.bk; omega

/-! ### The program -/

/-- One factor of `3^d`. -/
def powBody (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  p3 ← p3 * three; i ← i + one ]

/-- `3^d` by repeated multiplication. -/
def powCode (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  p3 ← #1; i ← #0; while i < dd do [ ⟪powBody C⟫ ] ]

/-- One generator: the combined permutation `sumPerm (permOf3 g) (α g)` (`SumPermW`), its
address into the next pointer cell of the list. -/
def combBody (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  t ← P3 + one; t ← t + i; t ← *t;
  u ← pa + one; u ← u + i; u ← *u;
  spPa ← t; spPb ← u; spFr ← frontier;
  ⟪SumPermW.program.rename (natBank (by omega))⟫;
  t ← spRes; frontier ← spFr;
  u ← CP + one; u ← u + i; *u ← t; i ← i + one ]

/-- One point `3^d + i`. -/
def ptsBody (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  t ← p3 + i; u ← PT + i; *u ← t; i ← i + one ]

/-- One generator of the pointwise stabilizer: the address of its matrix. -/
def glBody (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  t ← PR + one; t ← t + i; t ← *t; t ← *t; u ← GLl + one; u ← u + i; *u ← t; i ← i + one ]

/-- **The generators of the kernel of an auxiliary action** (`kerGensF O gens α`). -/
def program (C : MembershipCode O) : Code .standard (C.r + 249) := ram[
  one ← #1; two ← #2; three ← #3;
  ⟪powCode C⟫;
  nN ← p3 + kk;
  poPl ← pg; poBeta ← beta; poFr ← frontier;
  ⟪PermOf3ListW.program.rename (natBank (by omega))⟫;
  P3 ← poRes; frontier ← poFr;
  n ← *pg; CP ← frontier; *CP ← n; t ← n + one; frontier ← frontier + t; i ← #0;
  while i < n do [ ⟪combBody C⟫ ];
  PT ← frontier; frontier ← frontier + kk; i ← #0;
  while i < kk do [ ⟪ptsBody C⟫ ];
  crPS ← pg; crPSc ← CP; crNn ← nN; crPts ← PT; crNp ← kk; crDd ← dd; crBeta ← beta;
  crHalf ← half; crFr ← frontier;
  ⟪(ChainRepsW.front C).rename (natBank (bankCR C))⟫;
  PR ← crResH; frontier ← crFr;
  np2 ← *PR; GLl ← frontier; *GLl ← np2; t ← np2 + one; frontier ← frontier + t; i ← #0;
  while i < np2 do [ ⟪glBody C⟫ ];
  mpPl ← GLl; mpBeta ← beta; mpHalf ← half; mpFr ← frontier;
  ⟪(MatPruneW.program C).rename (natBank (by omega))⟫;
  res ← mpRes; frontier ← mpFr ]

/-! ### Costs -/

/-- The instruction bound of the front of `ChainRepsW` (degree `N`, dimension `d`, digit bound
`L`, entries within `2^b`, `n` generators, `k` points). -/
def frontTime (C : MembershipCode O) (N d L b n k : ℕ) : ℕ :=
  PStabW.time C N n k + GLPairsOfW.time n d b + SLPEvalGLW.time d L (PStabW.wordBound N n k) +
    GatherW.time (N * N) + GLOneW.time d + 60

/-- **The instruction bound**, for dimension `d`, `k` symbols, `n` generators, digit bound `L`,
entries within `2^b`, and `s` generators of the pointwise stabilizer (`s ≤ (3^d + k)²`). -/
def time (C : MembershipCode O) (d k n L b s : ℕ) : ℕ :=
  4 * d + PermOf3ListW.time n d L + n * (SumPermW.time (3 ^ d) k + 17) + 6 * k +
    frontTime C (3 ^ d + k) d L b n k + 10 * s + MatPruneW.time C s d L + 80

/-- **The cells allocated.** -/
def alloc (C : MembershipCode O) (d k n L b s : ℕ) : ℕ :=
  3 ^ d + PermOf3ListW.alloc n d + 1 + n + n * SumPermW.alloc (3 ^ d) k + k +
    ChainRepsW.frontAlloc C (3 ^ d + k) d L b n k + 1 + s + MatPruneW.alloc C s d

/-! ### The loops -/

section Loops

variable (C : MembershipCode O)

/-- The invariant of the power loop after `j` factors. -/
def PowInv (x : Data (C.r + 249)) (j : ℕ) (y : Data (C.r + 249)) : Prop :=
  y.regs p3 = 3 ^ j ∧ y.mem = x.mem ∧ ∀ q : Fin (C.r + 249), q ≠ p3 → q ≠ i → y.regs q = x.regs q

/-- **`3^d`.** -/
theorem pow_exec {w : ℕ} (x : Data (C.r + 249)) {d : ℕ} (hdd : x.regs dd = d)
    (hone : x.regs one = 1) (hthree : x.regs three = 3) (hfit : Fits w (3 ^ d)) :
    ∃ y, ExecWithin w (powCode C) x y (4 * d + 4) ∧ y.regs p3 = 3 ^ d ∧ y.mem = x.mem ∧
      ∀ q : Fin (C.r + 249), q ≠ p3 → q ≠ i → y.regs q = x.regs q := by
  have h1 : Fits w 1 := hfit.of_le (Nat.one_le_pow _ _ (by norm_num))
  unfold powCode
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have hI₀ : PowInv C x (x₀.regs i) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp; simp, by subst hx₀; rfl, fun q h₁ h₂ => ?_⟩
    subst hx₀; wram_simp [h₁, h₂]
  obtain ⟨y, hy, ⟨hp, hm, hr⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := dd) (N := d)
    (body := powBody C) (T := 2) (PowInv C x)
    (fun y hy => by rw [hy.2.2 dd (by simp) (by simp), hdd])
    (fun y hy hlt => by
      obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
      rw [hj] at hy hlt ⊢
      obtain ⟨hp, hm, hr⟩ := hy
      have hthree' : y.regs three = 3 := by rw [hr three (by simp) (by simp), hthree]
      have hone' : y.regs one = 1 := by rw [hr one (by simp) (by simp), hone]
      have hle : 3 ^ j * 3 ≤ 3 ^ d := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
      have hf₁ : Fits w (3 ^ j * 3) := hfit.of_le hle
      have hf₂ : Fits w (j + 1) := hfit.of_le
        ((Nat.succ_le_of_lt hlt).trans (Nat.lt_pow_self (by norm_num)).le)
      unfold powBody
      wram_exec [hp, hthree', hj, hone']
      refine ⟨⟨by wram_simp; ring, by wram_simp [hm], fun q h₁ h₂ => ?_⟩, by wram_simp⟩
      wram_simp [h₁, h₂]
      exact hr q h₁ h₂)
    (by rw [hx₀i]; exact Nat.zero_le _) hI₀
  rw [hx₀i, Nat.sub_zero] at hy
  exact WP.of_execWithin hy ⟨by omega, hp, hm, hr⟩

/-- The invariant of the loop of the combined permutations after `j` generators, for the list at
`Q` and the cells `A` of one permutation. -/
def CInv (w : ℕ) (x : Data (C.r + 249)) {d k : ℕ} (gens : List (GL (Fin d) ℤ))
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin k)) (Q A j : ℕ) (y : Data (C.r + 249)) : Prop :=
  (∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ frontier → q ≠ i → q ≠ t → q ≠ u →
      y.regs q = x.regs q) ∧
    Q + 1 + gens.length ≤ y.regs frontier ∧
    y.regs frontier ≤ Q + 1 + gens.length + j * A ∧ y.mem Q = gens.length ∧
    (∀ l (hl : l < gens.length), l < j → Q + 1 + gens.length ≤ y.mem (Q + 1 + l) ∧
      PermAt w y.mem (y.mem (Q + 1 + l)) (combinedPermFun α gens[l]) (y.regs frontier)) ∧
    ∀ a < Q, y.mem a = x.mem a

set_option maxHeartbeats 4000000 in
/-- **One combined permutation.** -/
theorem comb_step {w : ℕ} {x : Data (C.r + 249)} {d k : ℕ} {gens : List (GL (Fin d) ℤ)}
    {α : GL (Fin d) ℤ → Equiv.Perm (Fin k)} {Q A3 AA : ℕ}
    (hP3 : x.regs P3 = A3) (hpa : x.regs pa = AA) (hCP : x.regs CP = Q) (hone : x.regs one = 1)
    (hP3l : PermListAt w x.mem A3 (gens.map fun g => permOf3 g) Q)
    (hAl : PermListAt w x.mem AA (gens.map α) Q)
    (hfit : Fits w (Q + 1 + gens.length + gens.length * SumPermW.alloc (3 ^ d) k))
    (y : Data (C.r + 249))
    (hy : CInv C w x gens α Q (SumPermW.alloc (3 ^ d) k) (y.regs i) y)
    (hlt : y.regs i < gens.length) :
    ∃ z, ExecWithin w (combBody C) y z (SumPermW.time (3 ^ d) k + 15) ∧
      CInv C w x gens α Q (SumPermW.alloc (3 ^ d) k) (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hr, hF0, hF, hk0, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  have y₀P3 : y.regs P3 = A3 := by rw [hr P3 (by simp) (by simp) (by simp) (by simp) (by simp), hP3]
  have y₀pa : y.regs pa = AA := by rw [hr pa (by simp) (by simp) (by simp) (by simp) (by simp), hpa]
  have y₀CP : y.regs CP = Q := by rw [hr CP (by simp) (by simp) (by simp) (by simp) (by simp), hCP]
  have y₀one : y.regs one = 1 := by
    rw [hr one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have hlm : (gens.map fun g => permOf3 g).length = gens.length := List.length_map _
  have hlα : (gens.map α).length = gens.length := List.length_map _
  have hP3f := hP3l.1
  have hAf := hAl.1
  rw [hlm] at hP3f
  rw [hlα] at hAf
  have e₁ : y.mem (A3 + 1 + j) = x.mem (A3 + 1 + j) := hmem _ (by omega)
  have e₂ : y.mem (AA + 1 + j) = x.mem (AA + 1 + j) := hmem _ (by omega)
  have hσ : PermAt w y.mem (y.mem (A3 + 1 + j)) (permOf3 gens[j]) F := by
    have h := hP3l.2.2 j (by rw [hlm]; exact hlt)
    simp only [List.getElem_map] at h
    rw [e₁]
    exact (h.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hτ : PermAt w y.mem (y.mem (AA + 1 + j)) (α gens[j]) F := by
    have h := hAl.2.2 j (by rw [hlα]; exact hlt)
    simp only [List.getElem_map] at h
    rw [e₂]
    exact (h.mono_mem fun a ha => hmem a ha).mono (by omega)
  have hjA : (j + 1) * SumPermW.alloc (3 ^ d) k ≤ gens.length * SumPermW.alloc (3 ^ d) k :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * SumPermW.alloc (3 ^ d) k =
      j * SumPermW.alloc (3 ^ d) k + SumPermW.alloc (3 ^ d) k := Nat.succ_mul _ _
  have hf₁ : Fits w (A3 + 1 + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (AA + 1 + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (A3 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (AA + 1) := hfit.of_le (by omega)
  unfold combBody
  wram_exec [y₀P3, y₀one, hj, y₀pa, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (SumPermW.exec (x₁.comap (natBank (k := 14) (n := C.r + 249) (by omega)))
    (σ := permOf3 gens[j]) (τ := α gens[j]) (f := F)
    (by show x₁.regs spFr = F; subst hx₁; wram_simp)
    (by show PermAt w x₁.mem (x₁.regs spPa) _ F; rw [em₁]; subst hx₁; wram_simp; exact hσ)
    (by show PermAt w x₁.mem (x₁.regs spPb) _ F; rw [em₁]; subst hx₁; wram_simp; exact hτ)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs spRes = F := hres₁
  have hfr₁' : y₁.regs spFr = F + SumPermW.alloc (3 ^ d) k := hfr₁
  have hP₁' : PermAt w y₁.mem F (sumPerm (permOf3 gens[j]) (α gens[j]))
      (F + SumPermW.alloc (3 ^ d) k) := hfr₁ ▸ hP₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ t → q ≠ u → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      have n₁ : q ≠ spPa := Fin.ne_of_val_ne (by show q.val ≠ 0; omega)
      have n₂ : q ≠ spPb := Fin.ne_of_val_ne (by show q.val ≠ 1; omega)
      have n₃ : q ≠ spFr := Fin.ne_of_val_ne (by show q.val ≠ 2; omega)
      rw [g₁ q hq]; subst hx₁; wram_simp [h₁, h₂, n₁, n₂, n₃]
  have y₁CP : y₁.regs CP = Q := by rw [k₁ CP (by simp) (by simp) (by simp), y₀CP]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp) (by simp) (by simp), y₀one]
  have y₁i : y₁.regs i = j := by rw [k₁ i (by simp) (by simp) (by simp), hj]
  have hf₅ : Fits w (Q + 1 + j) := hfit.of_le (by omega)
  have hf₆ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', y₁CP, y₁one, y₁i]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp; omega, by wram_simp; omega, ?_,
    fun l hl hlj => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp [h₁, h₂, h₃, h₄]
    rw [k₁ q hq h₃ h₄, hr q hq h₁ h₂ h₃ h₄]
  · have hne : Q ≠ Q + 1 + j := by omega
    wram_simp [hne]
    rw [hm₁ Q (by omega), hk0]
  · by_cases hlj' : l = j
    · subst hlj'
      wram_simp
      exact ⟨by omega, permAt_update_of_lt hP₁' (by omega)⟩
    · have hl' : l < j := by omega
      obtain ⟨h₁, h₂⟩ := hent l hl hl'
      have hne : Q + 1 + l ≠ Q + 1 + j := by omega
      have r₀ : y₁.mem (Q + 1 + l) = y.mem (Q + 1 + l) := hm₁ _ (by omega)
      wram_simp [hne, r₀]
      refine ⟨h₁, permAt_update_of_lt ((h₂.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega)⟩
  · have hne : a ≠ Q + 1 + j := by omega
    wram_simp [hne]
    rw [hm₁ a (by omega), hmem a ha]

/-- The invariant of the loop of the points after `j` points. -/
def TInv (x : Data (C.r + 249)) (d T j : ℕ) (y : Data (C.r + 249)) : Prop :=
  (∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ i → q ≠ t → q ≠ u → y.regs q = x.regs q) ∧
    (∀ c < j, y.mem (T + c) = 3 ^ d + c) ∧ ∀ a < T, y.mem a = x.mem a

/-- **One point.** -/
theorem pts_step {w : ℕ} {x : Data (C.r + 249)} {d k T : ℕ} (hp3 : x.regs p3 = 3 ^ d)
    (hPT : x.regs PT = T) (hone : x.regs one = 1) (hfit : Fits w (3 ^ d + T + k))
    (y : Data (C.r + 249)) (hy : TInv C x d T (y.regs i) y) (hlt : y.regs i < k) :
    ∃ z, ExecWithin w (ptsBody C) y z 4 ∧ TInv C x d T (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hr, hc, hmem⟩ := hy
  have y₀p3 : y.regs p3 = 3 ^ d := by rw [hr p3 (by simp) (by simp) (by simp) (by simp), hp3]
  have y₀PT : y.regs PT = T := by rw [hr PT (by simp) (by simp) (by simp) (by simp), hPT]
  have y₀one : y.regs one = 1 := by rw [hr one (by simp) (by simp) (by simp) (by simp), hone]
  have hf₁ : Fits w (3 ^ d + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (T + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold ptsBody
  wram_exec [y₀p3, hj, y₀PT, y₀one]
  refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, fun c hc' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp [h₁, h₂, h₃]; exact hr q hq h₁ h₂ h₃
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc'' | hc''
    · have hne : T + c ≠ T + j := by omega
      wram_simp [hne]; exact hc c hc''
    · subst hc''; wram_simp
  · have hne : a ≠ T + j := by omega
    wram_simp [hne]; exact hmem a ha

/-- The invariant of the loop of the matrices after `j` of them, for the pairs at `R` and the
list at `G`. -/
def GInv (x : Data (C.r + 249)) (R G j : ℕ) (y : Data (C.r + 249)) : Prop :=
  (∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ i → q ≠ t → q ≠ u → y.regs q = x.regs q) ∧
    (∀ l < j, y.mem (G + 1 + l) = x.mem (x.mem (R + 1 + l))) ∧
    ∀ a < G + 1, y.mem a = x.mem a

/-- **One matrix.** -/
theorem gl_step {w : ℕ} {x : Data (C.r + 249)} {R G s : ℕ} (hPR : x.regs PR = R)
    (hGL : x.regs GLl = G) (hone : x.regs one = 1) (hRG : R + 1 + s ≤ G)
    (hRv : ∀ l < s, x.mem (R + 1 + l) < G)
    (hfit : Fits w (G + 1 + s)) (y : Data (C.r + 249)) (hy : GInv C x R G (y.regs i) y)
    (hlt : y.regs i < s) :
    ∃ z, ExecWithin w (glBody C) y z 8 ∧ GInv C x R G (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hr, hc, hmem⟩ := hy
  have y₀PR : y.regs PR = R := by rw [hr PR (by simp) (by simp) (by simp) (by simp), hPR]
  have y₀GL : y.regs GLl = G := by rw [hr GLl (by simp) (by simp) (by simp) (by simp), hGL]
  have y₀one : y.regs one = 1 := by rw [hr one (by simp) (by simp) (by simp) (by simp), hone]
  have hrd₁ : y.mem (R + 1 + j) = x.mem (R + 1 + j) := hmem _ (by omega)
  have hv := hRv j hlt
  have hrd₂ : y.mem (x.mem (R + 1 + j)) = x.mem (x.mem (R + 1 + j)) := hmem _ (by omega)
  have hf₁ : Fits w (R + 1 + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (R + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (G + 1 + j) := hfit.of_le (by omega)
  have hf₄ : Fits w (G + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold glBody
  wram_exec [y₀PR, y₀one, hj, hrd₁, hrd₂, y₀GL]
  refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, fun l hl => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp [h₁, h₂, h₃]; exact hr q hq h₁ h₂ h₃
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | hl'
    · have hne : G + 1 + l ≠ G + 1 + j := by omega
      wram_simp [hne]; exact hc l hl'
    · subst hl'; wram_simp
  · have hne : a ≠ G + 1 + j := by omega
    wram_simp [hne]; exact hmem a ha

end Loops

/-! ### The main theorem -/

/-- The elements of `stabGensAt` lie in the generated group. -/
theorem stabGensAt_mem {d N : ℕ} (O : MembershipOracle) (S : List (GL (Fin d) ℤ))
    (fa : GL (Fin d) ℤ → Equiv.Perm (Fin N)) (pts : List (Fin N)) :
    ∀ h ∈ RadicalRemoval.stabGensAt O S fa pts, h ∈ Subgroup.closure {u | u ∈ S} := by
  intro h hh
  unfold RadicalRemoval.stabGensAt at hh
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hh
  exact SLP.eval_mem_closure S y.2

set_option maxHeartbeats 16000000 in
/-- **The generators of the kernel of an auxiliary action on the word RAM** (refines `kerGensF`).
For `w ≥ 2`, a membership code `C`, generators `gens` of `GL_d(ℤ)` at `pg` (`GLListAt`) and the
permutations `gens.map α` of `Fin k` at `pa` (`PermListAt`), below the frontier `f`, `k` in `kk`,
`d` in `dd`, the radix in `beta`, `w / 2` in `half`, the entries of the generators within `2^b`, a
digit bound `L` for the entries of every element of `⟨gens⟩`, and `f + alloc …` fitting a word, the
program writes the list `kerGensF O gens α` (`GLListAt`) at the address in `res`, within
`time C d k |gens| L b s` instructions, with `s = |stabGensAt O gens (combinedPermFun α) pts|`
(`s ≤ (3^d + k)²`, `length_stabGensAt_le`). Memory below `f` and the input registers are
unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 249)) {d k : ℕ}
    {gens : List (GL (Fin d) ℤ)} {α : GL (Fin d) ℤ → Equiv.Perm (Fin k)} {f L b : ℕ}
    (hf : x.regs frontier = f) (hkk : x.regs kk = k) (hdd : x.regs dd = d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : GLListAt w x.mem (x.regs pg) gens f)
    (hA : PermListAt w x.mem (x.regs pa) (gens.map α) f)
    (hb : ∀ g ∈ gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C d k gens.length L b
      (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length)) :
    ∃ y, ExecWithin w (program C) x y (time C d k gens.length L b
        (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length) ∧
      f ≤ y.regs res ∧ GLListAt w y.mem (y.regs res) (kerGensF O gens α) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C d k gens.length L b
        (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg ∧ y.regs pa = x.regs pa ∧
      y.regs kk = k ∧ y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpG] at hS ⊢
  rw [hpA] at hA ⊢
  set SG := RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k) with hSG
  set s := SG.length with hs
  have hal : alloc C d k gens.length L b s = 3 ^ d + PermOf3ListW.alloc gens.length d + 1 +
      gens.length + gens.length * SumPermW.alloc (3 ^ d) k + k +
      ChainRepsW.frontAlloc C (3 ^ d + k) d L b gens.length k + 1 + s +
      MatPruneW.alloc C s d := rfl
  have hT : time C d k gens.length L b s = 4 * d + PermOf3ListW.time gens.length d L +
      gens.length * (SumPermW.time (3 ^ d) k + 17) + 6 * k +
      frontTime C (3 ^ d + k) d L b gens.length k + 10 * s + MatPruneW.time C s d L + 80 := rfl
  have hp1 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hpl : (kerPts d k).length = k := by simp
  have hSf := hS.1
  have hSlen := hS.2.1
  have hAf := hA.1
  rw [List.length_map] at hAf
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h3d : Fits w (3 ^ d) := hfit.of_le (by omega)
  unfold program
  -- constants and `3^d`
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y₁, hy₁, hp3₁, hm₁, hr₁⟩ := pow_exec C x₁ (d := d)
    (by subst hx₁; wram_simp [hdd]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) h3d
  refine WP.of_execWithin hy₁ ?_
  have K₁ : ∀ q : Fin (C.r + 249), q ≠ p3 → q ≠ i → q ≠ one → q ≠ two → q ≠ three →
      y₁.regs q = x.regs q := fun q a₁ a₂ a₃ a₄ a₅ => by
    rw [hr₁ q a₁ a₂]; subst hx₁; wram_simp [a₃, a₄, a₅]
  have y₁one : y₁.regs one = 1 := by rw [hr₁ one (by simp) (by simp)]; subst hx₁; wram_simp
  have y₁kk : y₁.regs kk = k := by
    rw [K₁ kk (by simp) (by simp) (by simp) (by simp) (by simp), hkk]
  have y₁pg : y₁.regs pg = pG := by
    rw [K₁ pg (by simp) (by simp) (by simp) (by simp) (by simp), hpG]
  have y₁beta : y₁.regs beta = radix w := by
    rw [K₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have y₁fr : y₁.regs frontier = f := by
    rw [K₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp), hf]
  have hfk : Fits w (3 ^ d + k) := hfit.of_le (by omega)
  -- the permutations `permOf3 g`
  wram_exec [hp3₁, y₁kk, y₁pg, y₁beta, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x.mem := by subst hx₂; show y₁.mem = x.mem; rw [hm₁]; subst hx₁; rfl
  wram_call (PermOf3ListW.exec (x₂.comap (natBank (k := 42) (n := C.r + 249) (by omega)))
    (S := gens) (f := f) (L := L)
    (by show x₂.regs poBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs poFr = f; subst hx₂; wram_simp)
    (by show GLListAt w x₂.mem (x₂.regs poPl) gens f; rw [em₂]; subst hx₂; wram_simp; exact hS)
    (fun g hg i j => hL g (Subgroup.subset_closure hg) i j) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hlo₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs poRes = f := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs poFr = F := ⟨_, rfl⟩
  have hP₂' : PermListAt w y₂.mem f (gens.map fun g => permOf3 g) F₂ := hF₂ ▸ hP₂
  have hlo₂' : f + 1 + gens.length ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + PermOf3ListW.alloc gens.length d := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have K₂ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ nN → y₂.regs q = y₁.regs q :=
    fun q hq h₁ => by
      rw [hout₂ q (natBank_ne _ (by omega))]
      have n₁ : q ≠ poPl := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
      have n₂ : q ≠ poBeta := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
      have n₃ : q ≠ poFr := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
      subst hx₂; wram_simp [h₁, n₁, n₂, n₃]
  have y₂pg : y₂.regs pg = pG := by rw [K₂ pg (by simp) (by simp), y₁pg]
  have y₂one : y₂.regs one = 1 := by rw [K₂ one (by simp) (by simp), y₁one]
  have y₂nN : y₂.regs nN = 3 ^ d + k := by
    rw [hout₂ nN (natBank_ne _ (by simp))]; subst hx₂; wram_simp
  have hrdN : y₂.mem pG = gens.length := by rw [hm₂ _ (by omega), hSlen]
  have hfF₂ : Fits w (F₂ + (gens.length + 1)) := hfit.of_le (by omega)
  have hfn1 : Fits w (gens.length + 1) := hfit.of_le (by omega)
  -- the combined permutations
  wram_exec [hres₂', hF₂, y₂pg, hrdN, y₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have hx₃i : x₃.regs i = 0 := by subst hx₃; wram_simp
  have hI₃ : CInv C w x₃ gens α F₂ (SumPermW.alloc (3 ^ d) k) (x₃.regs i) x₃ := by
    rw [hx₃i]
    refine ⟨fun q _ _ _ _ _ => rfl, by subst hx₃; wram_simp; omega, by subst hx₃; wram_simp; omega,
      by subst hx₃; wram_simp, fun l _ hl0 => absurd hl0 (Nat.not_lt_zero _), fun a _ => rfl⟩
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by
    have hne : a ≠ F₂ := by omega
    subst hx₃; wram_simp [hne]
  have hP3₃ : PermListAt w x₃.mem f (gens.map fun g => permOf3 g) F₂ := hP₂'.mono_mem em₃
  have hA₃ : PermListAt w x₃.mem pA (gens.map α) F₂ :=
    ((hA.mono_mem fun a ha => by rw [em₃ a (by omega), hm₂ a ha]).mono (by omega))
  have x₃n : x₃.regs n = gens.length := by subst hx₃; wram_simp
  obtain ⟨y₄, hy₄, hI₄, -⟩ := ExecWithin.loop_count (index := i) (limit := n)
    (N := gens.length) (body := combBody C) (T := SumPermW.time (3 ^ d) k + 15)
    (CInv C w x₃ gens α F₂ (SumPermW.alloc (3 ^ d) k))
    (fun y hy => by rw [hy.1 n (by simp) (by simp) (by simp) (by simp) (by simp), x₃n])
    (fun y hy hlt => comb_step C (x := x₃) (by subst hx₃; wram_simp [hres₂'])
      (by subst hx₃; wram_simp; rw [K₂ pa (by simp) (by simp),
        K₁ pa (by simp) (by simp) (by simp) (by simp) (by simp), hpA])
      (by subst hx₃; wram_simp [hF₂]) (by subst hx₃; wram_simp [y₂one]) hP3₃ hA₃
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hx₃i]; exact Nat.zero_le _) hI₃
  rw [hx₃i, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨hr₄, hF0₄, hF₄, hk₄, hent₄, hmem₄⟩ := hI₄
  obtain ⟨F₄, hF₄e⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄e] at hF0₄ hF₄ hent₄
  have y₄kk : y₄.regs kk = k := by
    rw [hr₄ kk (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₃; wram_simp
    rw [K₂ kk (by simp) (by simp), y₁kk]
  have y₄one : y₄.regs one = 1 := by
    rw [hr₄ one (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₃; wram_simp [y₂one]
  have hfF₄ : Fits w (F₄ + k) := hfit.of_le (by omega)
  -- the points
  wram_exec [hF₄e, y₄kk]
  refine WP.name fun x₅ hx₅ => ?_
  have hx₅i : x₅.regs i = 0 := by subst hx₅; wram_simp
  have x₅p3 : x₅.regs p3 = 3 ^ d := by
    subst hx₅; wram_simp
    rw [hr₄ p3 (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₃; wram_simp
    rw [K₂ p3 (by simp) (by simp), hp3₁]
  obtain ⟨y₆, hy₆, ⟨hr₆, hc₆, hmem₆⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := kk)
    (N := k) (body := ptsBody C) (T := 4) (TInv C x₅ d F₄)
    (fun y hy => by
      rw [hy.1 kk (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp [y₄kk])
    (fun y hy hlt => pts_step C (x := x₅) x₅p3 (by subst hx₅; wram_simp)
      (by subst hx₅; wram_simp [y₄one]) (hfit.of_le (by omega)) y hy hlt)
    (by rw [hx₅i]; exact Nat.zero_le _)
    (by rw [hx₅i]; exact ⟨fun q _ _ _ _ => rfl, fun c hc => absurd hc (Nat.not_lt_zero _),
      fun a _ => rfl⟩)
  rw [hx₅i, Nat.sub_zero] at hy₆
  refine WP.of_execWithin hy₆ ?_
  -- the frozen registers so far
  have K₆ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ frontier → q ≠ i → q ≠ t → q ≠ u →
      q ≠ PT → q ≠ nN → q ≠ P3 → q ≠ n → q ≠ CP → q ≠ p3 → q ≠ one → q ≠ two → q ≠ three →
      y₆.regs q = x.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ => by
    rw [hr₆ q hq a₂ a₃ a₄]; subst hx₅; wram_simp [a₁, a₂, a₅]
    rw [hr₄ q hq a₁ a₂ a₃ a₄]; subst hx₃; wram_simp [a₁, a₂, a₃, a₇, a₈, a₉]
    rw [K₂ q hq a₆, K₁ q a₁₀ a₂ a₁₁ a₁₂ a₁₃]
  have y₆pg : y₆.regs pg = pG := by
    rw [K₆ pg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpG]
  have y₆CP : y₆.regs CP = F₂ := by
    rw [hr₆ CP (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp
    rw [hr₄ CP (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₃; wram_simp [hF₂]
  have y₆nN : y₆.regs nN = 3 ^ d + k := by
    rw [hr₆ nN (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp
    rw [hr₄ nN (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₃; wram_simp [y₂nN]
  have y₆PT : y₆.regs PT = F₄ := by
    rw [hr₆ PT (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp
  have y₆kk : y₆.regs kk = k := by
    rw [hr₆ kk (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp [y₄kk]
  have y₆fr : y₆.regs frontier = F₄ + k := by
    rw [hr₆ frontier (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp
  have y₆one : y₆.regs one = 1 := by
    rw [hr₆ one (by simp) (by simp) (by simp) (by simp)]; subst hx₅; wram_simp [y₄one]
  have y₆dd : y₆.regs dd = d := by
    rw [K₆ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hdd]
  have y₆beta : y₆.regs beta = radix w := by
    rw [K₆ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have y₆half : y₆.regs half = w / 2 := by
    rw [K₆ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have em₅ : ∀ a < F₄, x₅.mem a = y₄.mem a := fun a _ => by subst hx₅; rfl
  have hm₆ : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅ a ha]
  -- the inputs of the chain
  have hSc : PermListAt w y₆.mem F₂ (gens.map (combinedPermFun α)) (F₄ + k) := by
    refine ⟨by rw [List.length_map]; omega, by rw [hm₆ F₂ (by omega), hk₄, List.length_map],
      fun l hl => ?_⟩
    rw [List.length_map] at hl
    obtain ⟨h₁, h₂⟩ := hent₄ l hl hl
    rw [List.getElem_map, hm₆ _ (by omega)]
    exact (h₂.mono_mem hm₆).mono (by omega)
  have hW : WordsAt y₆.mem F₄ ((kerPts d k).map Fin.val) (F₄ + k) := by
    refine ⟨by rw [length_kerPts_map], fun a ha => ?_⟩
    rw [length_kerPts_map] at ha
    rw [hc₆ a ha, kerPts_getD d k a ha]
  have hS₆ : GLListAt w y₆.mem pG gens (F₄ + k) := by
    refine (hS.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₆ a (by omega), hmem₄ a (by omega), em₃ a (by omega), hm₂ a ha]
  -- the generators of the pointwise stabilizer (one oracle call per pruning step)
  wram_exec [y₆pg, y₆CP, y₆nN, y₆PT, y₆kk, y₆dd, y₆beta, y₆half, y₆fr]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
  wram_call (ChainRepsW.front_exec C hw (x₇.comap (natBank (bankCR C)))
    (N := 3 ^ d + k) (d := d) (L := L) (b := b) (f := F₄ + k) (P := F₄) (S := gens)
    (fa := combinedPermFun α) (pts' := kerPts d k)
    (by show x₇.regs crFr = F₄ + k; subst hx₇; wram_simp)
    (by show x₇.regs crNn = 3 ^ d + k; subst hx₇; wram_simp)
    (by show x₇.regs crDd = d; subst hx₇; wram_simp)
    (by show x₇.regs crBeta = radix w; subst hx₇; wram_simp)
    (by show x₇.regs crHalf = w / 2; subst hx₇; wram_simp)
    (by show GLListAt w x₇.mem (x₇.regs crPS) gens _; rw [em₇]; subst hx₇; wram_simp; exact hS₆)
    (by show PermListAt w x₇.mem (x₇.regs crPSc) _ _; rw [em₇]; subst hx₇; wram_simp; exact hSc)
    (by show x₇.regs crPts = F₄; subst hx₇; wram_simp)
    (by show x₇.regs crNp = (kerPts d k).length; rw [hpl]; subst hx₇; wram_simp)
    (by show WordsAt x₇.mem _ _ _; rw [em₇]; exact hW) hb hL
    (by rw [hpl]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₈ ⟨hpost, hout₈⟩
  have hG₈ := hpost.gens
  have hresH₈ := hpost.resH_ge
  have hlo₈ := hpost.lo
  have hhi₈ := hpost.hi
  have hm₈ := hpost.mem_lt
  rw [hpl] at hhi₈
  obtain ⟨R, hR⟩ : ∃ r, y₈.regs crResH = r := ⟨_, rfl⟩
  obtain ⟨F₈, hF₈⟩ : ∃ F, y₈.regs crFr = F := ⟨_, rfl⟩
  have hG₈' : TupleTransporterW.GLPairListAt w y₈.mem R SG F₈ := hR ▸ hF₈ ▸ hG₈
  have hresH₈' : F₄ + k ≤ R := hR ▸ hresH₈
  have hlo₈' : F₄ + k ≤ F₈ := hF₈ ▸ hlo₈
  have hhi₈' : F₈ ≤ F₄ + k + ChainRepsW.frontAlloc C (3 ^ d + k) d L b gens.length k :=
    hF₈ ▸ hhi₈
  have hm₈' : ∀ a < F₄ + k, y₈.mem a = y₆.mem a := fun a ha =>
    (hm₈ a ha).trans (congrFun em₇ a)
  have K₈ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → y₈.regs q = x₇.regs q := fun q hq =>
    hout₈ q (natBank_ne _ (by unfold OrderW.bk; omega))
  have y₈one : y₈.regs one = 1 := by
    rw [K₈ one (by simp)]; subst hx₇; wram_simp [y₆one]
  have hRs : y₈.mem R = s := hG₈'.2.1
  have hRf := hG₈'.1
  have hfF₈ : Fits w (F₈ + (s + 1)) := hfit.of_le (by omega)
  have hfs1 : Fits w (s + 1) := hfit.of_le (by omega)
  -- the matrices of the generators
  wram_exec [hR, hF₈, hRs, y₈one]
  refine WP.name fun x₉ hx₉ => ?_
  have hx₉i : x₉.regs i = 0 := by subst hx₉; wram_simp
  have em₉ : ∀ a < F₈, x₉.mem a = y₈.mem a := fun a ha => by
    have hne : a ≠ F₈ := by omega
    subst hx₉; wram_simp [hne]
  have hRv : ∀ l < s, x₉.mem (R + 1 + l) < F₈ := fun l hl => by
    rw [em₉ _ (by omega)]
    have := (hG₈'.2.2 l hl).1
    omega
  obtain ⟨y₁₀, hy₁₀, ⟨hr₁₀, hc₁₀, hmem₁₀⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := np2) (N := s) (body := glBody C) (T := 8) (GInv C x₉ R F₈)
    (fun y hy => by
      rw [hy.1 np2 (by simp) (by simp) (by simp) (by simp)]; subst hx₉; wram_simp [hRs])
    (fun y hy hlt => gl_step C (x := x₉) (s := s) (by subst hx₉; wram_simp)
      (by subst hx₉; wram_simp) (by subst hx₉; wram_simp [y₈one]) (by omega) hRv
      (hfit.of_le (by omega)) y hy hlt)
    (by rw [hx₉i]; exact Nat.zero_le _)
    (by rw [hx₉i]; exact ⟨fun q _ _ _ _ => rfl, fun l hl => absurd hl (Nat.not_lt_zero _),
      fun a _ => rfl⟩)
  rw [hx₉i, Nat.sub_zero] at hy₁₀
  refine WP.of_execWithin hy₁₀ ?_
  have hGL : GLListAt w y₁₀.mem F₈ SG (F₈ + 1 + s) := by
    refine ⟨le_refl _, ?_, fun l hl => ?_⟩
    · rw [hmem₁₀ F₈ (by omega)]; subst hx₉; wram_simp [hRs]; exact hs
    · rw [hc₁₀ l hl]
      have hp := (hG₈'.2.2 l hl).2.1
      have e₁ : x₉.mem (R + 1 + l) = y₈.mem (R + 1 + l) := em₉ _ (by omega)
      rw [e₁]
      have hpl' := (hG₈'.2.2 l hl).1
      have e₂ : x₉.mem (y₈.mem (R + 1 + l)) = y₈.mem (y₈.mem (R + 1 + l)) := em₉ _ (by omega)
      rw [e₂]
      refine (hp.mono_mem fun a ha => ?_).mono (by omega)
      rw [hmem₁₀ a (by omega), em₉ a ha]
  have hSGL : ∀ h ∈ SG, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L := fun h hh i j =>
    hL h (stabGensAt_mem O gens (combinedPermFun α) (kerPts d k) h hh) i j
  -- the regs after the matrices
  have K₁₀ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ i → q ≠ t → q ≠ u →
      y₁₀.regs q = x₉.regs q := hr₁₀
  have y₁₀GL : y₁₀.regs GLl = F₈ := by
    rw [K₁₀ GLl (by simp) (by simp) (by simp) (by simp)]; subst hx₉; wram_simp
  have y₁₀fr : y₁₀.regs frontier = F₈ + (s + 1) := by
    rw [K₁₀ frontier (by simp) (by simp) (by simp) (by simp)]; subst hx₉; wram_simp
  have K₉ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → q ≠ i → q ≠ t → q ≠ u → q ≠ PR →
      q ≠ frontier → q ≠ np2 → q ≠ GLl → y₁₀.regs q = y₆.regs q :=
    fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ => by
      rw [K₁₀ q hq a₁ a₂ a₃]; subst hx₉; wram_simp [a₁, a₂, a₄, a₅, a₆, a₇]
      rw [K₈ q hq]; subst hx₇
      have n₁ : q ≠ crPS := Fin.ne_of_val_ne (by show q.val ≠ 0; omega)
      have n₂ : q ≠ crPSc := Fin.ne_of_val_ne (by show q.val ≠ 1; omega)
      have n₃ : q ≠ crNn := Fin.ne_of_val_ne (by show q.val ≠ 2; omega)
      have n₄ : q ≠ crPts := Fin.ne_of_val_ne (by show q.val ≠ 3; omega)
      have n₅ : q ≠ crNp := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
      have n₆ : q ≠ crDd := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
      have n₇ : q ≠ crBeta := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
      have n₈ : q ≠ crHalf := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n₉ : q ≠ crFr := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      wram_simp [n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉]
  have y₁₀beta : y₁₀.regs beta = radix w := by
    rw [K₉ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), y₆beta]
  have y₁₀half : y₁₀.regs half = w / 2 := by
    rw [K₉ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), y₆half]
  -- pruning
  wram_exec [y₁₀GL, y₁₀beta, y₁₀half, y₁₀fr]
  refine WP.name fun x₁₁ hx₁₁ => ?_
  have em₁₁ : x₁₁.mem = y₁₀.mem := by subst hx₁₁; rfl
  wram_call (MatPruneW.exec C hw (x₁₁.comap (natBank (k := C.r + 72) (n := C.r + 249) (by omega)))
    (S := SG) (f := F₈ + (s + 1)) (L := L)
    (by show x₁₁.regs mpBeta = radix w; subst hx₁₁; wram_simp)
    (by show x₁₁.regs mpHalf = w / 2; subst hx₁₁; wram_simp)
    (by show x₁₁.regs mpFr = _; subst hx₁₁; wram_simp)
    (by show GLListAt w x₁₁.mem (x₁₁.regs mpPl) SG _; rw [em₁₁]; subst hx₁₁; wram_simp
        exact hGL.mono (by omega))
    hSGL (hfit.of_le (by rw [← hs]; omega)))
    renamed (natBank_injective _) with y₁₂ ⟨⟨hres₁₂, hK₁₂, hlo₁₂, hhi₁₂, hmem₁₂, -, -, -⟩, hout₁₂⟩
  have hres₁₂' : y₁₂.regs mpRes = F₈ + (s + 1) := hres₁₂
  obtain ⟨F₁₂, hF₁₂⟩ : ∃ F, y₁₂.regs mpFr = F := ⟨_, rfl⟩
  have hK₁₂' : GLListAt w y₁₂.mem (F₈ + (s + 1)) (kerGensF O gens α) F₁₂ := hF₁₂ ▸ hK₁₂
  have hlo₁₂' : F₈ + (s + 1) + 1 + s ≤ F₁₂ := hF₁₂ ▸ hlo₁₂
  have hhi₁₂' : F₁₂ ≤ F₈ + (s + 1) + MatPruneW.alloc C s d := hF₁₂ ▸ hhi₁₂
  have hm₁₂ : ∀ a < F₈ + (s + 1), y₁₂.mem a = y₁₀.mem a := fun a ha => by
    rw [hmem₁₂ a ha, em₁₁]
  have K₁₂ : ∀ q : Fin (C.r + 249), C.r + 226 ≤ q.val → y₁₂.regs q = x₁₁.regs q := fun q hq =>
    hout₁₂ q (natBank_ne _ (by omega))
  have hfront : frontTime C (3 ^ d + k) d L b gens.length k = PStabW.time C (3 ^ d + k)
      gens.length k + GLPairsOfW.time gens.length d b + SLPEvalGLW.time d L
      (PStabW.wordBound (3 ^ d + k) gens.length k) + GatherW.time ((3 ^ d + k) * (3 ^ d + k)) +
      GLOneW.time d + 60 := rfl
  have hc1 : gens.length * (SumPermW.time (3 ^ d) k + 15 + 2) =
      gens.length * (SumPermW.time (3 ^ d) k + 17) := by ring
  have hc2 : k * (4 + 2) = 6 * k := by ring
  have hc3 : s * (8 + 2) = 10 * s := by ring
  have e₁ : MatPruneW.time C SG.length d L = MatPruneW.time C s d L := rfl
  have e₂ : PStabW.time C (3 ^ d + k) gens.length (kerPts d k).length =
      PStabW.time C (3 ^ d + k) gens.length k := by rw [hpl]
  have e₃ : PStabW.wordBound (3 ^ d + k) gens.length (kerPts d k).length =
      PStabW.wordBound (3 ^ d + k) gens.length k := by rw [hpl]
  have e₄ : SLPEvalGLW.time d L (PStabW.wordBound (3 ^ d + k) gens.length (kerPts d k).length) =
      SLPEvalGLW.time d L (PStabW.wordBound (3 ^ d + k) gens.length k) := by rw [hpl]
  have hall : ∀ a < f, y₁₂.mem a = x.mem a := fun a ha => by
    rw [hm₁₂ a (by omega), hmem₁₀ a (by omega), em₉ a (by omega), hm₈' a (by omega),
      hm₆ a (by omega), hmem₄ a (by omega), em₃ a (by omega), hm₂ a ha]
  wram_exec [hres₁₂', hF₁₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact hK₁₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; exact hall a ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [K₁₂ pg (by simp)]; subst hx₁₁; wram_simp
    rw [K₉ pg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₆pg]
  · wram_simp; rw [K₁₂ pa (by simp)]; subst hx₁₁; wram_simp
    rw [K₉ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      K₆ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpA]
  · wram_simp; rw [K₁₂ kk (by simp)]; subst hx₁₁; wram_simp
    rw [K₉ kk (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₆kk]
  · wram_simp; rw [K₁₂ dd (by simp)]; subst hx₁₁; wram_simp
    rw [K₉ dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₆dd]
  · wram_simp; rw [K₁₂ beta (by simp)]; subst hx₁₁; wram_simp [y₁₀beta]
  · wram_simp; rw [K₁₂ half (by simp)]; subst hx₁₁; wram_simp [y₁₀half]

/-- **The generators of the kernel on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (C.r + 249) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {d k : ℕ} {gens : List (GL (Fin d) ℤ)}
    {α : GL (Fin d) ℤ → Equiv.Perm (Fin k)} {f L b : ℕ}
    (hf : x.regs (gr frontier) = f) (hkk : x.regs (gr kk) = k) (hdd : x.regs (gr dd) = d)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hS : GLListAt w x.mem (x.regs (gr pg)) gens f)
    (hA : PermListAt w x.mem (x.regs (gr pa)) (gens.map α) f)
    (hb : ∀ g ∈ gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ b)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (f + alloc C d k gens.length L b
      (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C d k gens.length L b
        (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length) ∧
      f ≤ y.regs (gr res) ∧
      GLListAt w y.mem (y.regs (gr res)) (kerGensF O gens α) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C d k gens.length L b
        (RadicalRemoval.stabGensAt O gens (combinedPermFun α) (kerPts d k)).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pg) = x.regs (gr pg) ∧
      y.regs (gr pa) = x.regs (gr pa) ∧ y.regs (gr kk) = k ∧ y.regs (gr dd) = d ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hkk hdd hbeta hhalf hS hA hb hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end KerGensW

end SingleExponentialLIP.WordRAM.HalvingToolsW
