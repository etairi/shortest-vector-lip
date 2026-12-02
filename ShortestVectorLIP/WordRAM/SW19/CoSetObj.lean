import ShortestVectorLIP.WordRAM.SW19.CoHyperObj2

/-!
# [SW19, Lemma 15] on the word RAM: the relabeled CL_Set instance `(L, A, C)^π` (M9, W5)

The canonical forms of CL_Set serialize `relabelObj π (setEmb x)` (the keys of the bundles in the
cases `1 < s < t` and "some `A_{i,1}` differ") and `relabelObj π (reqObj r)` (the transitive case).
This file writes the first, following `HyperEmbW` of `WordRAM/SW19/CoHyperObj2.lean` (CL_Hyper,
stage W4), whose routines `HyperRelCosetW` and `HyperRelVSetW` it reuses. It proves no numbered
statement of [SW19] or of the paper.

* `CoSet.setPairRel π p`, `CoSet.relabelObj_setEmb`: `(L, A, C)^π = (L.map pair^π, A^π, C^π)` with
  `pair^π (Δρ, Θτ) = ((Δρ)^π, (Θτ)^π)`.
* `CoSet.SetEmbW` (`24 + 36` registers; `HyperRelCosetW` and `HyperRelVSetW` share the bank
  `24 + j`): from an instance `x = [→L, →A, →C]` (`SetInstAt`) and `π` (`PermAt`): for every pair
  the two relabeled cosets and the 4-cell tuple, chained; the set node of the pairs (the chain
  reversed into its pointer cells); the relabeled `A` and `C`; the outer tuple. `time N t g`,
  `alloc N t g` for `t = |L|` and `g` the total number of generators of the cosets of `L`
  (`setGens`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- A relabeled pair `((Δρ)^π, (Θτ)^π)`. -/
def setPairRel (π : Equiv.Perm (Fin N)) (p : LCoset N × LCoset N) : HFObj N :=
  .tuple [(hyperRelCoset π p.1).obj, (hyperRelCoset π p.2).obj]

theorem relabelObj_setPair (π : Equiv.Perm (Fin N)) (p : LCoset N × LCoset N) :
    CanonTransporter.relabelObj π (setPair p) = setPairRel π p := by
  rw [setPair, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map]
  rfl

/-- **The relabeled CL_Set instance** `(L, A, C)^π`. -/
theorem relabelObj_setEmb (π : Equiv.Perm (Fin N)) (x : SetInst N) :
    CanonTransporter.relabelObj π (setEmb x) =
      .tuple [.set (x.L.map (setPairRel π)), CanonTransporter.relabelObj π (vsetObj x.A),
        CanonTransporter.relabelObj π (vsetObj x.C)] := by
  rw [setEmb, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, List.map_cons,
    List.map_cons, List.map_cons, List.map_nil, CanonTransporter.relabelObj,
    CanonTransporter.relabelList_eq_map, List.map_map]
  congr 3

/-- The total number of generators of the cosets of a CL_Set list. -/
def setGens (L : List (LCoset N × LCoset N)) : ℕ :=
  (L.map fun p => p.1.2.length + p.2.2.length).sum

theorem length_fst_le_setGens {L : List (LCoset N × LCoset N)} {k : ℕ} (hk : k < L.length) :
    L[k].1.2.length ≤ setGens L := by
  unfold setGens
  have h : L[k].1.2.length + L[k].2.2.length ∈ L.map fun p => p.1.2.length + p.2.2.length :=
    List.mem_map.2 ⟨L[k], List.getElem_mem hk, rfl⟩
  have := List.le_sum_of_mem h
  omega

theorem length_snd_le_setGens {L : List (LCoset N × LCoset N)} {k : ℕ} (hk : k < L.length) :
    L[k].2.2.length ≤ setGens L := by
  unfold setGens
  have h : L[k].1.2.length + L[k].2.2.length ∈ L.map fun p => p.1.2.length + p.2.2.length :=
    List.mem_map.2 ⟨L[k], List.getElem_mem hk, rfl⟩
  have := List.le_sum_of_mem h
  omega

end LevelF

/-! ### `SetEmbW` -/

namespace SetEmbW

/-- Input: the instance record `[→L, →A, →C]` (preserved). -/
abbrev px : Fin 60 := 0
/-- Input: `π` (preserved). -/
abbrev pp : Fin 60 := 1
/-- Constant one. -/
abbrev one : Fin 60 := 2
/-- Constant two. -/
abbrev two : Fin 60 := 3
/-- Constant three. -/
abbrev three : Fin 60 := 4
/-- `→L`. -/
abbrev pL : Fin 60 := 5
/-- `→A`. -/
abbrev pA : Fin 60 := 6
/-- `|L|`. -/
abbrev tL : Fin 60 := 7
/-- The frontier. -/
abbrev frontier : Fin 60 := 8
/-- Output: the outer tuple. -/
abbrev res : Fin 60 := 9
/-- The pair index. -/
abbrev kk : Fin 60 := 10
/-- The chain of the pair tuples. -/
abbrev chain : Fin 60 := 11
/-- The first coset of the pair (then its relabeling). -/
abbrev c : Fin 60 := 12
/-- The second coset of the pair (then its relabeling). -/
abbrev s : Fin 60 := 13
/-- Scratch. -/
abbrev t : Fin 60 := 14
/-- The pair tuple. -/
abbrev u : Fin 60 := 15
/-- The chain node. -/
abbrev nd : Fin 60 := 16
/-- The set node of the pairs. -/
abbrev sk : Fin 60 := 17
/-- The pointer cursor (going down). -/
abbrev dst : Fin 60 := 18
/-- The chain cursor. -/
abbrev cur : Fin 60 := 19
/-- The reversal index. -/
abbrev ii : Fin 60 := 20
/-- The relabeled focus. -/
abbrev sa : Fin 60 := 21
/-- The relabeled parameter `C`. -/
abbrev sc : Fin 60 := 22
/-- `→C`. -/
abbrev pC : Fin 60 := 23

/-- The bank of `HyperRelCosetW`: register `j` is register `24 + j`. -/
def bkC (j : Fin 36) : Fin 60 := ⟨24 + j.val, by have := j.2; omega⟩
/-- The bank of `HyperRelVSetW`: register `j` is register `24 + j`. -/
def bkV (j : Fin 20) : Fin 60 := ⟨24 + j.val, by have := j.2; omega⟩

theorem bkC_injective : bkC.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkC] at this; exact Fin.ext (by omega)

theorem bkV_injective : bkV.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bkV] at this; exact Fin.ext (by omega)

theorem bkC_ne (j : Fin 36) (r : Fin 60) (hr : r.val < 24) : bkC j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkC] at this; omega

theorem bkV_ne (j : Fin 20) (r : Fin 60) (hr : r.val < 24) : bkV j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bkV] at this; omega

/-- Bank register `HyperRelCosetW.pc`. -/
abbrev rPc : Fin 60 := bkC HyperRelCosetW.pc
/-- Bank register `HyperRelCosetW.pp`. -/
abbrev rPp : Fin 60 := bkC HyperRelCosetW.pp
/-- Bank register `HyperRelCosetW.frontier`. -/
abbrev rFr : Fin 60 := bkC HyperRelCosetW.frontier
/-- Bank register `HyperRelCosetW.res`. -/
abbrev rRes : Fin 60 := bkC HyperRelCosetW.res
/-- Bank register `HyperRelVSetW.pA`. -/
abbrev vPA : Fin 60 := bkV HyperRelVSetW.pA
/-- Bank register `HyperRelVSetW.pp`. -/
abbrev vPp : Fin 60 := bkV HyperRelVSetW.pp
/-- Bank register `HyperRelVSetW.frontier`. -/
abbrev vFr : Fin 60 := bkV HyperRelVSetW.frontier
/-- Bank register `HyperRelVSetW.res`. -/
abbrev vRes : Fin 60 := bkV HyperRelVSetW.res

/-- `HyperRelCosetW` in its bank. -/
def cosetCode : Code .standard 60 := HyperRelCosetW.program.rename bkC
/-- `HyperRelVSetW` in its bank. -/
def vsetCode : Code .standard 60 := HyperRelVSetW.program.rename bkV

/-- One pair: its two relabeled cosets, the tuple, the chain node. -/
def body1 : Code .standard 60 := ram[
  t ← pL + one; t ← t + kk; t ← t + kk; c ← *t; t ← t + one; s ← *t;
  rPc ← c; rPp ← pp; rFr ← frontier; ⟪cosetCode⟫; c ← rRes; frontier ← rFr;
  rPc ← s; rPp ← pp; rFr ← frontier; ⟪cosetCode⟫; s ← rRes; frontier ← rFr;
  u ← frontier; *u ← two; t ← u + one; *t ← two; t ← t + one; *t ← c; t ← t + one; *t ← s;
  nd ← t + one; *nd ← u; t ← nd + one; *t ← chain; chain ← nd; frontier ← t + one;
  kk ← kk + one ]

/-- All pairs. -/
def loop1 : Code .standard 60 := .loop (.lt kk tL) body1

/-- One pointer of the set node, from the chain (written going down). -/
def body2 : Code .standard 60 := ram[
  t ← *cur; *dst ← t; dst ← dst - one; t ← cur + one; cur ← *t; ii ← ii + one ]

/-- All pointers. -/
def loop2 : Code .standard 60 := .loop (.lt ii tL) body2

/-- **The relabeled CL_Set instance** `(L, A, C)^π`. -/
def program : Code .standard 60 := ram[
  one ← #1; two ← #2; three ← #3; pL ← *px; t ← px + one; pA ← *t; t ← t + one; pC ← *t;
  tL ← *pL; chain ← #0; kk ← #0; ⟪loop1⟫;
  sk ← frontier; *sk ← three; t ← sk + one; *t ← tL; dst ← t + tL; cur ← chain; ii ← #0;
  ⟪loop2⟫; t ← sk + two; frontier ← t + tL;
  vPA ← pA; vPp ← pp; vFr ← frontier; ⟪vsetCode⟫; sa ← vRes; frontier ← vFr;
  vPA ← pC; vPp ← pp; vFr ← frontier; ⟪vsetCode⟫; sc ← vRes; frontier ← vFr;
  res ← frontier; *res ← two; t ← res + one; *t ← three; t ← t + one; *t ← sk; t ← t + one;
  *t ← sa; t ← t + one; *t ← sc; frontier ← t + one ]

/-- The instruction bound of one pair (degree `N`, at most `g` generators per coset). -/
def edgeTime (N g : ℕ) : ℕ := HyperRelCosetW.time N g + HyperRelCosetW.time N g + 40

/-- The cells of one pair. -/
def edgeAlloc (N g : ℕ) : ℕ := HyperRelCosetW.alloc N g + HyperRelCosetW.alloc N g + 6

/-- The instruction bound for degree `N`, `t` pairs and `g` generators in all. -/
def time (N t g : ℕ) : ℕ :=
  t * (edgeTime N g + 2) + t * 8 + HyperRelVSetW.time N + HyperRelVSetW.time N + 80

/-- The cells used above the frontier. -/
def alloc (N t g : ℕ) : ℕ := t * edgeAlloc N g + t + HyperRelVSetW.alloc N + HyperRelVSetW.alloc N + 10

theorem time_mono {N N' t t' g g' : ℕ} (hN : N ≤ N') (ht : t ≤ t') (hg : g ≤ g') :
    time N t g ≤ time N' t' g' := by
  unfold time edgeTime HyperRelVSetW.time
  have h₁ := HyperRelCosetW.time_mono hN hg
  have h₂ : t * (HyperRelCosetW.time N g + HyperRelCosetW.time N g + 40 + 2) ≤
      t' * (HyperRelCosetW.time N' g' + HyperRelCosetW.time N' g' + 40 + 2) :=
    Nat.mul_le_mul ht (by omega)
  have h₃ : t * 8 ≤ t' * 8 := Nat.mul_le_mul_right _ ht
  omega

theorem alloc_mono {N N' t t' g g' : ℕ} (hN : N ≤ N') (ht : t ≤ t') (hg : g ≤ g') :
    alloc N t g ≤ alloc N' t' g' := by
  unfold alloc edgeAlloc HyperRelVSetW.alloc
  have h₁ := HyperRelCosetW.alloc_mono hN hg
  have h₂ : t * (HyperRelCosetW.alloc N g + HyperRelCosetW.alloc N g + 6) ≤
      t' * (HyperRelCosetW.alloc N' g' + HyperRelCosetW.alloc N' g' + 6) :=
    Nat.mul_le_mul ht (by omega)
  omega

/-- The invariant of the pair loop after `j` pairs. -/
def EInv (w f E Qx Q QL QA QC : ℕ) {N : ℕ} (L : List (LCoset N × LCoset N))
    (π : Equiv.Perm (Fin N)) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 60) : Prop :=
  y.regs px = Qx ∧ y.regs pp = Q ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
    y.regs pL = QL ∧ y.regs pA = QA ∧ y.regs pC = QC ∧ y.regs tL = L.length ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + j * E ∧
    HyperObjChainAt w y.mem (y.regs chain) ((L.take j).map (setPairRel π)).reverse
      (y.regs frontier) ∧
    ∀ a < f, y.mem a = m₀ a

set_option maxHeartbeats 6400000 in
/-- **One pair.** -/
theorem edge_step {w N f E T Qx Q QL QA QC : ℕ} {L : List (LCoset N × LCoset N)}
    {π : Equiv.Perm (Fin N)} {m₀ : ℕ → ℕ}
    (hL : SetListAt w m₀ QL L f) (hπ : PermAt w m₀ Q π f)
    (hE : ∀ k (hk : k < L.length),
      HyperRelCosetW.alloc N L[k].1.2.length + HyperRelCosetW.alloc N L[k].2.2.length + 6 ≤ E)
    (hT : ∀ k (hk : k < L.length),
      HyperRelCosetW.time N L[k].1.2.length + HyperRelCosetW.time N L[k].2.2.length + 40 ≤ T)
    (hfit : Fits w (f + L.length * E))
    (y : Data 60) (hy : EInv w f E Qx Q QL QA QC L π m₀ (y.regs kk) y)
    (hlt : y.regs kk < L.length) :
    ∃ z, ExecWithin w body1 y z T ∧ EInv w f E Qx Q QL QA QC L π m₀ (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ypx, ypp, yone, ytwo, ythree, ypL, ypA, ypC, ytL, ylo, yhi, ych, ylow⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y.regs chain = v := ⟨_, rfl⟩
  rw [hF] at ylo yhi ych
  rw [hCh] at ych
  have hLf := hL.1
  obtain ⟨hc1, hc2⟩ := hL.2.2 j hlt
  obtain ⟨C0, hC0⟩ : ∃ v, m₀ (QL + 1 + 2 * j) = v := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ v, m₀ (QL + 2 + 2 * j) = v := ⟨_, rfl⟩
  rw [hC0] at hc1
  rw [hS0] at hc2
  have hrc : y.mem (QL + 1 + j + j) = C0 := by
    rw [ylow _ (by omega), ← hC0]; congr 1; omega
  have hrs : y.mem (QL + 1 + j + j + 1) = S0 := by
    rw [ylow _ (by omega), ← hS0]; congr 1; omega
  have hEj := hE j hlt
  have hTj := hT j hlt
  have hjE : (j + 1) * E = j * E + E := by ring
  have hjK : (j + 1) * E ≤ L.length * E := Nat.mul_le_mul_right _ (by omega)
  have f1 : Fits w (QL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (QL + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (QL + 1 + j + j) := hfit.of_le (by omega)
  have f4 : Fits w (QL + 1 + j + j + 1) := hfit.of_le (by omega)
  unfold body1
  wram_exec [ypL, yone, hj, hrc, hrs, ypp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (HyperRelCosetW.exec (z₁.comap bkC) (N := N) (f := F) (C := L[j].1) (π := π)
      (by show z₁.regs rFr = F; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs rPc) L[j].1 F
          have e : z₁.regs rPc = C0 := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hc1.mono_mem ylow).mono (by omega))
      (by show PermAt w z₁.mem (z₁.regs rPp) π F
          have e : z₁.regs rPp = Q := by subst hz₁; wram_simp
          rw [e, em₁]; exact (hπ.mono_mem ylow).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkC_injective with u₁ ⟨⟨hC₁, hres₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin 60, r.val < 24 → u₁.regs r = z₁.regs r :=
    fun r hr => hframe₁ r fun l => bkC_ne l r hr
  have hC₁' : LCosetAt w u₁.mem (u₁.regs rRes) (hyperRelCoset π L[j].1) (u₁.regs rFr) := hC₁
  have hres₁' : F ≤ u₁.regs rRes := hres₁
  have hfr₁' : u₁.regs rFr ≤ F + HyperRelCosetW.alloc N L[j].1.2.length := hfr₁
  have u₁low : ∀ a < F, u₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  obtain ⟨R1, hR1⟩ : ∃ v, u₁.regs rRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs rFr = v := ⟨_, rfl⟩
  rw [hR1, hF₁] at hC₁'
  rw [hR1] at hres₁'
  rw [hF₁] at hfr₁'
  have hR1f := hC₁'.1
  have u₁s : u₁.regs s = S0 := by rw [k₁ s (by decide)]; subst hz₁; wram_simp
  have u₁pp : u₁.regs pp = Q := by rw [k₁ pp (by decide)]; subst hz₁; wram_simp [ypp]
  wram_exec [hR1, hF₁, u₁s, u₁pp]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HyperRelCosetW.exec (z₂.comap bkC) (N := N) (f := F₁) (C := L[j].2) (π := π)
      (by show z₂.regs rFr = F₁; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs rPc) L[j].2 F₁
          have e : z₂.regs rPc = S0 := by subst hz₂; wram_simp
          rw [e, em₂]
          exact (hc2.mono_mem fun a ha => by rw [u₁low a (by omega), ylow a ha]).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs rPp) π F₁
          have e : z₂.regs rPp = Q := by subst hz₂; wram_simp
          rw [e, em₂]
          exact (hπ.mono_mem fun a ha => by rw [u₁low a (by omega), ylow a ha]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkC_injective with u₂ ⟨⟨hC₂, hres₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin 60, r.val < 24 → u₂.regs r = z₂.regs r :=
    fun r hr => hframe₂ r fun l => bkC_ne l r hr
  have hC₂' : LCosetAt w u₂.mem (u₂.regs rRes) (hyperRelCoset π L[j].2) (u₂.regs rFr) := hC₂
  have hres₂' : F₁ ≤ u₂.regs rRes := hres₂
  have hfr₂' : u₂.regs rFr ≤ F₁ + HyperRelCosetW.alloc N L[j].2.2.length := hfr₂
  have u₂low : ∀ a < F₁, u₂.mem a = u₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  obtain ⟨R2, hR2⟩ : ∃ v, u₂.regs rRes = v := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ v, u₂.regs rFr = v := ⟨_, rfl⟩
  rw [hR2, hU] at hC₂'
  rw [hR2] at hres₂'
  rw [hU] at hfr₂'
  have hUlo : R2 < U := by have := hC₂'.1; omega
  have u₂c : u₂.regs c = R1 := by rw [k₂ c (by decide)]; subst hz₂; wram_simp
  have u₂two : u₂.regs two = 2 := by
    rw [k₂ two (by decide)]; subst hz₂; wram_simp; rw [k₁ two (by decide)]; subst hz₁
    wram_simp [ytwo]
  have u₂one : u₂.regs one = 1 := by
    rw [k₂ one (by decide)]; subst hz₂; wram_simp; rw [k₁ one (by decide)]; subst hz₁
    wram_simp [yone]
  have u₂chain : u₂.regs chain = Ch := by
    rw [k₂ chain (by decide)]; subst hz₂; wram_simp; rw [k₁ chain (by decide)]; subst hz₁
    wram_simp [hCh]
  have u₂kk : u₂.regs kk = j := by
    rw [k₂ kk (by decide)]; subst hz₂; wram_simp; rw [k₁ kk (by decide)]; subst hz₁
    wram_simp [hj]
  have hkeep : ∀ r : Fin 60, r.val < 8 ∨ r = pC → u₂.regs r = y.regs r := by
    intro r hr
    have n1 : r ≠ c := fun e => by subst e; revert hr; decide
    have n2 : r ≠ frontier := fun e => by subst e; revert hr; decide
    have n3 : r ≠ s := fun e => by subst e; revert hr; decide
    have n4 : r ≠ t := fun e => by subst e; revert hr; decide
    have hr24 : r.val < 24 := by
      rcases hr with hr | rfl
      · omega
      · decide
    rw [k₂ r hr24]
    subst hz₂
    wram_simp [n1, n2, n3, n4]
    rw [k₁ r hr24]
    subst hz₁
    wram_simp [n1, n2, n3, n4]
  have hlist : ((L.take (j + 1)).map (setPairRel π)).reverse =
      setPairRel π L[j] :: ((L.take j).map (setPairRel π)).reverse := by
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hlowU : ∀ a < F, u₂.mem a = y.mem a := fun a ha => by
    rw [u₂low a (by omega), u₁low a ha]
  have f5 : Fits w (U + 1) := hfit.of_le (by omega)
  have f6 : Fits w (U + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (U + 1 + 1 + 1) := hfit.of_le (by omega)
  have f8 : Fits w (U + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f9 : Fits w (U + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f10 : Fits w (U + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f11 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hU, u₂two, u₂one, u₂c, hR2, u₂chain, u₂kk]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp; rw [hkeep px (by decide), ypx]
  · wram_simp; rw [hkeep pp (by decide), ypp]
  · wram_simp; rw [hkeep one (by decide), yone]
  · wram_simp; rw [hkeep two (by decide), ytwo]
  · wram_simp; rw [hkeep three (by decide), ythree]
  · wram_simp; rw [hkeep pL (by decide), ypL]
  · wram_simp; rw [hkeep pA (by decide), ypA]
  · wram_simp; rw [hkeep pC (Or.inr rfl), ypC]
  · wram_simp; rw [hkeep tL (by decide), ytL]
  · wram_simp; omega
  · wram_simp; omega
  · rw [hlist]
    refine ⟨by wram_simp; omega, ?_, ?_⟩
    · wram_simp
      refine HFObjAt.tuple _ ?_ ?_ ?_ ?_
      · simp only [List.length_cons, List.length_nil]; omega
      · simp only [Function.update_apply]; split_ifs <;> omega
      · simp only [Function.update_apply, List.length_cons, List.length_nil]; split_ifs <;> omega
      · intro i hi
        have hCu₂ : LCosetAt w u₂.mem R1 (hyperRelCoset π L[j].1) F₁ := hC₁'.mono_mem u₂low
        rcases i with _ | _ | i
        · wram_simp
          sw19co_upd
          rw [hyperUpd_eq _ (by omega)]
          show HFObjAt w _ _ (hyperRelCoset π L[j].1).obj _
          refine hyperHFObjAt_mono (HFObjAt.mono_mem (lcosetAt_iff_hfObjAt.1 hCu₂) ?_) ?_
          · intro a ha; sw19co_upd
          · omega
        · wram_simp
          sw19co_upd
          rw [hyperUpd_eq _ (by omega)]
          show HFObjAt w _ _ (hyperRelCoset π L[j].2).obj _
          refine hyperHFObjAt_mono (HFObjAt.mono_mem (lcosetAt_iff_hfObjAt.1 hC₂') ?_) ?_
          · intro a ha; sw19co_upd
          · omega
        · simp at hi
    · wram_simp
      refine ((ych.mono_mem fun a ha => ?_).mono (by omega))
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlowU a ha]
  · intro a ha
    wram_simp
    rw [hlowU a (by omega), ylow a ha]

/-- The invariant of the reversal after `jj` pointers (written going down from `F₀ + Nc`). -/
def RInv (x₀ : Data 60) (F₀ Ch Nc : ℕ) (m₀ : ℕ → ℕ) (jj : ℕ) (y : Data 60) : Prop :=
  y.regs dst = F₀ + Nc - jj ∧ y.regs cur = chainCell m₀ Ch jj ∧
    (∀ j' < jj, y.mem (F₀ + Nc - j') = m₀ (chainCell m₀ Ch j')) ∧
    (∀ c, (c ≤ F₀ + Nc - jj ∨ F₀ + Nc < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin 60, r ≠ t → r ≠ dst → r ≠ cur → r ≠ ii → y.regs r = x₀.regs r

/-- One pointer of the reversal. -/
theorem rev_step {w : ℕ} {x₀ : Data 60} {F₀ Ch Nc N : ℕ} {m₀ : ℕ → ℕ} {l : List (HFObj N)}
    (hch : HyperObjChainAt w m₀ Ch l F₀) (hNc : l.length = Nc) (hone : x₀.regs one = 1)
    (hfit : Fits w (F₀ + Nc + 1)) (y : Data 60) (hy : RInv x₀ F₀ Ch Nc m₀ (y.regs ii) y)
    (hlt : y.regs ii < Nc) :
    ∃ z, ExecWithin w body2 y z 6 ∧ RInv x₀ F₀ Ch Nc m₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ydst, ycur, ywr, yfr, yregs⟩ := hy
  have hcell := HyperObjChainAt.cell hch j (by omega)
  have yone : y.regs one = 1 := by
    rw [yregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r1 : y.mem (chainCell m₀ Ch j) = m₀ (chainCell m₀ Ch j) := yfr _ (Or.inl (by omega))
  have f1 : Fits w (F₀ + Nc - j) := hfit.of_le (by omega)
  have f2 : Fits w (chainCell m₀ Ch j + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body2
  wram_exec [ycur, r1, ydst, yone, hj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    omega
  · wram_simp
    rw [yfr _ (Or.inl (by omega))]
    rfl
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · wram_simp
      exact ywr j' hj'
    · wram_simp
  · intro c hc
    wram_simp
    exact yfr c (by omega)
  · intro r h₁ h₂ h₃ h₄
    wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 8000000 in
/-- **The relabeled CL_Set instance on the word RAM.** With an instance `x = (L, A, C)` at `px`
(`SetInstAt`) and `π` at `pp` (`PermAt`), of degree `N`, below the frontier `f`, and
`f + alloc N |L| (setGens L)` fitting a word, the program writes `relabelObj π (setEmb x)`
(`HFObjAt`) at the address in `res` (at least `f`), within `time N |L| (setGens L)` instructions;
the frontier ends in `[f, f + alloc …]`, memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 60) {N f : ℕ} {xi : SetInst N} {π : Equiv.Perm (Fin N)}
    (hf : x.regs frontier = f) (hx : SetInstAt w x.mem (x.regs px) xi f)
    (hπ : PermAt w x.mem (x.regs pp) π f)
    (hfit : Fits w (f + alloc N xi.L.length (setGens xi.L))) :
    ∃ y, ExecWithin w program x y (time N xi.L.length (setGens xi.L)) ∧
      HFObjAt w y.mem (y.regs res) (CanonTransporter.relabelObj π (setEmb xi))
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N xi.L.length (setGens xi.L) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs px = x.regs px ∧ y.regs pp = x.regs pp := by
  obtain ⟨Qx, hQx⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pp = v := ⟨_, rfl⟩
  rw [hQx] at hx ⊢
  rw [hQ] at hπ ⊢
  obtain ⟨hxf, hL, hA, hC⟩ := hx
  obtain ⟨QL, hQL⟩ : ∃ v, x.mem Qx = v := ⟨_, rfl⟩
  obtain ⟨QA, hQA⟩ : ∃ v, x.mem (Qx + 1) = v := ⟨_, rfl⟩
  obtain ⟨QC, hQC⟩ : ∃ v, x.mem (Qx + 1 + 1) = v := ⟨_, rfl⟩
  rw [hQL] at hL
  rw [hQA] at hA
  rw [show Qx + 2 = Qx + 1 + 1 by omega, hQC] at hC
  have hLf := hL.1
  have hLlen : x.mem QL = xi.L.length := hL.2.1
  obtain ⟨tt, htt⟩ : ∃ v, xi.L.length = v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ v, setGens xi.L = v := ⟨_, rfl⟩
  have hal : alloc N tt g =
      tt * edgeAlloc N g + tt + HyperRelVSetW.alloc N + HyperRelVSetW.alloc N + 10 := rfl
  have htm : time N tt g =
      tt * (edgeTime N g + 2) + tt * 8 + HyperRelVSetW.time N + HyperRelVSetW.time N + 80 := rfl
  rw [htt, hg] at hfit ⊢
  rw [htt] at hLlen hLf
  have f1 : Fits w (Qx + 1) := hfit.of_le (by omega)
  have f1' : Fits w (Qx + 1 + 1) := hfit.of_le (by omega)
  have f2 : Fits w 3 := hfit.of_le (by omega)
  unfold program
  wram_exec [hQx, hQL, hQA, hQC, hLlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hE : ∀ k (hk : k < xi.L.length),
      HyperRelCosetW.alloc N xi.L[k].1.2.length + HyperRelCosetW.alloc N xi.L[k].2.2.length + 6 ≤
        edgeAlloc N g :=
    fun k hk => by
      have := HyperRelCosetW.alloc_mono (N := N) le_rfl (hg ▸ length_fst_le_setGens hk)
      have := HyperRelCosetW.alloc_mono (N := N) le_rfl (hg ▸ length_snd_le_setGens hk)
      unfold edgeAlloc; omega
  have hT : ∀ k (hk : k < xi.L.length),
      HyperRelCosetW.time N xi.L[k].1.2.length + HyperRelCosetW.time N xi.L[k].2.2.length + 40 ≤
        edgeTime N g :=
    fun k hk => by
      have := HyperRelCosetW.time_mono (N := N) le_rfl (hg ▸ length_fst_le_setGens hk)
      have := HyperRelCosetW.time_mono (N := N) le_rfl (hg ▸ length_snd_le_setGens hk)
      unfold edgeTime; omega
  have hI₁ : EInv w f (edgeAlloc N g) Qx Q QL QA QC xi.L π x.mem (y₁.regs kk) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hQx], by wram_simp [hQ], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hQx, hQL], by wram_simp [hQx, hQA], by wram_simp [hQx, hQC],
      by wram_simp [hQL, hLlen, htt], by wram_simp [hf]; omega, by wram_simp [hf]; omega, ?_,
      fun a _ => rfl⟩
    simp only [List.take_zero, List.map_nil, List.reverse_nil]
    trivial
  obtain ⟨y₂, hy₂, ⟨y₂px, y₂pp, y₂one, y₂two, y₂three, -, y₂pA, y₂pC, y₂tL, y₂lo, y₂hi, y₂ch,
      y₂low⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := tL) (body := body1) (N := tt)
      (T := edgeTime N g) (EInv w f (edgeAlloc N g) Qx Q QL QA QC xi.L π x.mem)
      (fun z hz => hz.2.2.2.2.2.2.2.2.1.trans htt)
      (fun z hz hlt => edge_step hL hπ hE hT (hfit.of_le (by rw [htt]; omega)) z hz
        (by rw [htt]; exact hlt)) (by omega) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  rw [← htt, List.take_length] at y₂ch
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y₂.regs chain = v := ⟨_, rfl⟩
  rw [hF₁] at y₂lo y₂hi y₂ch
  rw [hCh] at y₂ch
  rw [htt] at y₂tL
  have f3 : Fits w (F₁ + 1 + tt + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hF₁, y₂three, y₂one, y₂tL, hCh]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃i : y₃.regs ii = 0 := by subst hy₃; wram_simp
  have hm₃ : ∀ c, c ≠ F₁ → c ≠ F₁ + 1 → y₃.mem c = y₂.mem c := by
    intro c h₁ h₂; subst hy₃; wram_simp
  have hm₃a : y₃.mem F₁ = 3 := by subst hy₃; wram_simp
  have hm₃b : y₃.mem (F₁ + 1) = tt := by subst hy₃; wram_simp
  have hch₃ : HyperObjChainAt w y₃.mem Ch ((xi.L.map (setPairRel π)).reverse) F₁ :=
    y₂ch.mono_mem fun a ha => hm₃ a (by omega) (by omega)
  have hlenl : ((xi.L.map (setPairRel π)).reverse).length = tt := by simp [htt]
  have hI₂ : RInv y₃ (F₁ + 1) Ch tt y₃.mem (y₃.regs ii) y₃ := by
    rw [hy₃i]
    refine ⟨?_, ?_, fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl,
      fun r _ _ _ _ => rfl⟩
    · subst hy₃; wram_simp [y₂tL]
    · subst hy₃; wram_simp [hCh]; rfl
  have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [y₂one]
  obtain ⟨y₄, hy₄, ⟨-, -, hwr, hfr4, hregs4⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := tL) (body := body2) (N := tt) (T := 6)
      (RInv y₃ (F₁ + 1) Ch tt y₃.mem)
      (fun z hz => by
        rw [hz.2.2.2.2 tL (by decide) (by decide) (by decide) (by decide)]
        subst hy₃; wram_simp [y₂tL])
      (rev_step (hch₃.mono (by omega)) hlenl y₃one (hfit.of_le (by omega))) (by omega) hI₂
  rw [hy₃i, Nat.sub_zero] at hy₄
  have y₄sk : y₄.regs sk = F₁ := by
    rw [hregs4 sk (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
  have y₄two : y₄.regs two = 2 := by
    rw [hregs4 two (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂two]
  have y₄three : y₄.regs three = 3 := by
    rw [hregs4 three (by decide) (by decide) (by decide) (by decide)]; subst hy₃
    wram_simp [y₂three]
  have y₄tL : y₄.regs tL = tt := by
    rw [hregs4 tL (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂tL]
  have y₄pA : y₄.regs pA = QA := by
    rw [hregs4 pA (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂pA]
  have y₄pC : y₄.regs pC = QC := by
    rw [hregs4 pC (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂pC]
  have y₄pp : y₄.regs pp = Q := by
    rw [hregs4 pp (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂pp]
  have y₄px : y₄.regs px = Qx := by
    rw [hregs4 px (by decide) (by decide) (by decide) (by decide)]; subst hy₃; wram_simp [y₂px]
  have y₄one : y₄.regs one = 1 := by
    rw [hregs4 one (by decide) (by decide) (by decide) (by decide), y₃one]
  have hlow₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [hfr4 c (Or.inl (by omega)), hm₃ c (by omega) (by omega), y₂low c hc]
  have f4 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have f5 : Fits w (F₁ + 2 + tt) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₄ ?_
  wram_exec [y₄sk, y₄two, y₄tL, y₄pA, y₄pp]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = y₄.mem := by subst hz₅; rfl
  wram_call (HyperRelVSetW.exec (z₅.comap bkV) (N := N) (f := F₁ + 2 + tt) (A := xi.A) (π := π)
      (by show z₅.regs vFr = F₁ + 2 + tt; subst hz₅; wram_simp)
      (by show VSetAt w z₅.mem (z₅.regs vPA) xi.A (F₁ + 2 + tt)
          have e : z₅.regs vPA = QA := by subst hz₅; wram_simp
          rw [e, em₅]; exact (hA.mono_mem hlow₄).mono (by omega))
      (by show PermAt w z₅.mem (z₅.regs vPp) π (F₁ + 2 + tt)
          have e : z₅.regs vPp = Q := by subst hz₅; wram_simp
          rw [e, em₅]; exact (hπ.mono_mem hlow₄).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkV_injective with u₅ ⟨⟨hV₅, hres₅, hfr₅, hmem₅, -, -⟩, hframe₅⟩
  have k₅ : ∀ r : Fin 60, r.val < 24 → u₅.regs r = z₅.regs r :=
    fun r hr => hframe₅ r fun l => bkV_ne l r hr
  have hV₅' : HFObjAt w u₅.mem (u₅.regs vRes) (CanonTransporter.relabelObj π (vsetObj xi.A))
      (u₅.regs vFr) := hV₅
  have hres₅' : F₁ + 2 + tt ≤ u₅.regs vRes := hres₅
  have hfr₅' : u₅.regs vFr ≤ F₁ + 2 + tt + HyperRelVSetW.alloc N := hfr₅
  have u₅low : ∀ c < F₁ + 2 + tt, u₅.mem c = y₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  obtain ⟨SA, hSA⟩ : ∃ v, u₅.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₅.regs vFr = v := ⟨_, rfl⟩
  rw [hSA, hF₃] at hV₅'
  rw [hSA] at hres₅'
  rw [hF₃] at hfr₅'
  have hSAlo : SA < F₃ := by
    rw [relabelObj_vsetObj] at hV₅'
    cases hV₅'
    omega
  have u₅pC : u₅.regs pC = QC := by rw [k₅ pC (by decide)]; subst hz₅; wram_simp [y₄pC]
  have u₅pp : u₅.regs pp = Q := by rw [k₅ pp (by decide)]; subst hz₅; wram_simp [y₄pp]
  wram_exec [hF₃, hSA, u₅pC, u₅pp]
  refine WP.name fun z₆ hz₆ => ?_
  have em₆ : z₆.mem = u₅.mem := by subst hz₆; rfl
  have hlow₅ : ∀ c < f, u₅.mem c = x.mem c := fun c hc => by
    rw [u₅low c (by omega), hlow₄ c hc]
  wram_call (HyperRelVSetW.exec (z₆.comap bkV) (N := N) (f := F₃) (A := xi.C) (π := π)
      (by show z₆.regs vFr = F₃; subst hz₆; wram_simp)
      (by show VSetAt w z₆.mem (z₆.regs vPA) xi.C F₃
          have e : z₆.regs vPA = QC := by subst hz₆; wram_simp
          rw [e, em₆]; exact (hC.mono_mem hlow₅).mono (by omega))
      (by show PermAt w z₆.mem (z₆.regs vPp) π F₃
          have e : z₆.regs vPp = Q := by subst hz₆; wram_simp
          rw [e, em₆]; exact (hπ.mono_mem hlow₅).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bkV_injective with u₆ ⟨⟨hV₆, hres₆, hfr₆, hmem₆, -, -⟩, hframe₆⟩
  have k₆ : ∀ r : Fin 60, r.val < 24 → u₆.regs r = z₆.regs r :=
    fun r hr => hframe₆ r fun l => bkV_ne l r hr
  have hV₆' : HFObjAt w u₆.mem (u₆.regs vRes) (CanonTransporter.relabelObj π (vsetObj xi.C))
      (u₆.regs vFr) := hV₆
  have hres₆' : F₃ ≤ u₆.regs vRes := hres₆
  have hfr₆' : u₆.regs vFr ≤ F₃ + HyperRelVSetW.alloc N := hfr₆
  have u₆low : ∀ c < F₃, u₆.mem c = u₅.mem c := fun c hc => by rw [hmem₆ c hc, em₆]
  obtain ⟨SC, hSC⟩ : ∃ v, u₆.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, u₆.regs vFr = v := ⟨_, rfl⟩
  rw [hSC, hF₄] at hV₆'
  rw [hSC] at hres₆'
  rw [hF₄] at hfr₆'
  have hSClo : SC < F₄ := by
    rw [relabelObj_vsetObj] at hV₆'
    cases hV₆'
    omega
  have u₆two : u₆.regs two = 2 := by
    rw [k₆ two (by decide)]; subst hz₆; wram_simp; rw [k₅ two (by decide)]; subst hz₅
    wram_simp [y₄two]
  have u₆three : u₆.regs three = 3 := by
    rw [k₆ three (by decide)]; subst hz₆; wram_simp; rw [k₅ three (by decide)]; subst hz₅
    wram_simp [y₄three]
  have u₆one : u₆.regs one = 1 := by
    rw [k₆ one (by decide)]; subst hz₆; wram_simp; rw [k₅ one (by decide)]; subst hz₅
    wram_simp [y₄one]
  have u₆sk : u₆.regs sk = F₁ := by
    rw [k₆ sk (by decide)]; subst hz₆; wram_simp; rw [k₅ sk (by decide)]; subst hz₅
    wram_simp [y₄sk]
  have u₆sa : u₆.regs sa = SA := by
    rw [k₆ sa (by decide)]; subst hz₆; wram_simp
  have u₆px : u₆.regs px = Qx := by
    rw [k₆ px (by decide)]; subst hz₆; wram_simp; rw [k₅ px (by decide)]; subst hz₅
    wram_simp [y₄px]
  have u₆pp : u₆.regs pp = Q := by
    rw [k₆ pp (by decide)]; subst hz₆; wram_simp [u₅pp]
  have u₆low' : ∀ c < F₁ + 2 + tt, u₆.mem c = y₄.mem c := fun c hc => by
    rw [u₆low c (by omega), u₅low c hc]
  have f6 : Fits w (F₄ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have f8 : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
  have f9 : Fits w (F₄ + 1 + 1 + 1) := hfit.of_le (by omega)
  have f10 : Fits w (F₄ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₄, u₆two, u₆three, u₆one, u₆sk, u₆sa, hSC]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [u₆px], by wram_simp [u₆pp]⟩
  · wram_simp
    rw [relabelObj_setEmb]
    refine HFObjAt.tuple _ ?_ ?_ ?_ ?_
    · simp only [List.length_cons, List.length_nil]; omega
    · simp only [Function.update_apply]; split_ifs <;> omega
    · simp only [Function.update_apply, List.length_cons, List.length_nil]; split_ifs <;> omega
    · intro i hi
      rcases i with _ | _ | _ | i
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ F₁ (.set (xi.L.map (setPairRel π))) _
        refine HFObjAt.set _ ?_ ?_ ?_ ?_
        · simp only [List.length_map]; omega
        · sw19co_upd
          rw [u₆low' _ (by omega), hfr4 _ (Or.inl (by omega)), hm₃a]
        · sw19co_upd
          rw [u₆low' _ (by omega), hfr4 _ (Or.inl (by omega)), hm₃b, List.length_map, htt]
        · intro i hi
          rw [List.length_map, htt] at hi
          have hw := hwr (tt - 1 - i) (by omega)
          rw [show F₁ + 1 + tt - (tt - 1 - i) = F₁ + 2 + i by omega] at hw
          obtain ⟨-, hc2⟩ := HyperObjChainAt.cell hch₃ (tt - 1 - i) (by rw [hlenl]; omega)
          have hrev : ((xi.L.map (setPairRel π)).reverse)[tt - 1 - i]'(by rw [hlenl]; omega) =
              (xi.L.map (setPairRel π))[i]'(by simp [htt]; omega) := by
            rw [List.getElem_reverse]
            congr 1
            simp only [List.length_map, htt]
            omega
          rw [hrev] at hc2
          sw19co_upd
          rw [u₆low' _ (by omega), hw]
          refine hyperHFObjAt_mono (HFObjAt.mono_mem hc2 ?_) ?_
          · intro a ha
            sw19co_upd
            rw [u₆low' a (by omega), hfr4 a (Or.inl (by omega))]
          · omega
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ SA (CanonTransporter.relabelObj π (vsetObj xi.A)) _
        refine hyperHFObjAt_mono (HFObjAt.mono_mem hV₅' ?_) ?_
        · intro a ha; sw19co_upd; rw [u₆low a (by omega)]
        · omega
      · rw [hyperUpd_eq _ (by omega)]
        show HFObjAt w _ SC (CanonTransporter.relabelObj π (vsetObj xi.C)) _
        refine hyperHFObjAt_mono (HFObjAt.mono_mem hV₆' ?_) ?_
        · intro a ha; sw19co_upd
        · omega
      · exfalso
        simp only [List.length_cons, List.length_nil] at hi
        omega
  · wram_simp
    rw [u₆low c (by omega), u₅low c (by omega), hlow₄ c hc]

/-- `SetEmbW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 60 → Fin r') (hg : g.Injective) (x : Data r')
    {N f : ℕ} {xi : SetInst N} {π : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hx : SetInstAt w x.mem (x.regs (g px)) xi f) (hπ : PermAt w x.mem (x.regs (g pp)) π f)
    (hfit : Fits w (f + alloc N xi.L.length (setGens xi.L))) :
    ∃ y, ExecWithin w (program.rename g) x y (time N xi.L.length (setGens xi.L)) ∧
      HFObjAt w y.mem (y.regs (g res)) (CanonTransporter.relabelObj π (setEmb xi))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc N xi.L.length (setGens xi.L) ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g pp) = x.regs (g pp) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hx hπ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SetEmbW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
