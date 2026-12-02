import ShortestVectorLIP.WordRAM.SW19.ToolLiftRep

/-!
# [SW19] on the word RAM: the canonical half `half` (M9, W1)

`Algorithm.SW19.half D A = ((vertexList ρ(A)).take (|A| / 2)).toFinset`, the `⌊|A|/2⌋` smallest
labels of `ρ(A)` for `D = (ρ, S)` ([SW19]'s minimal half `A₁^Can`). This file refines it on the
word RAM. It proves no numbered statement of [SW19] or of the paper.

`HalfW` (30 registers; `FinsetActW` of `WordRAM/Linear/HalvingTools2.lean` in the bank `18 + j`):
count `|A|` (`h = |A| / 2`), compute the image `ρ(A)` (`FinsetActW`, as `Finset.image`), then scan
the labels in increasing order, keeping the first `h` labels of `ρ(A)`. The invariant of the scan
is about prefixes of `vertexList ρ(A)` (`LiftRepF.preIn`): after `i` labels the written flags are
those of `(preIn ρ(A) i).take h` (`mem_take_preIn_succ`). `time N = 30 N + FinsetActW.time N + 40`,
`alloc N = 2 N + 2`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

/-! ### Level F: prefixes of `vertexList` -/

namespace LiftRepF

variable {N : ℕ}

/-- The vertices below `k` are below `k`. -/
theorem lt_of_mem_preIn {S : Finset (Fin N)} {k : ℕ} {v : Fin N} (hv : v ∈ preIn S k) :
    (v : ℕ) < k := by
  have hmem := (List.mem_filter.1 hv).1
  obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hmem
  rw [List.getElem_finRange] at e
  have e' := congrArg Fin.val e
  simp only [Fin.val_cast] at e'
  omega

/-- All vertices of `S`: `preIn S N = vertexList S`. -/
theorem preIn_self (S : Finset (Fin N)) : preIn S N = vertexList S := by
  rw [preIn, take_finRange_self]
  rfl

/-- **One more label in the kept prefix**: `u` is among the first `h` vertices of `S` below `k + 1`
iff it is among the first `h` below `k`, or it is `k ∈ S` and fewer than `h` vertices of `S` are
below `k`. -/
theorem mem_take_preIn_succ (S : Finset (Fin N)) (h : ℕ) {k : ℕ} (hk : k < N) (u : Fin N) :
    u ∈ (preIn S (k + 1)).take h ↔
      u ∈ (preIn S k).take h ∨ (u = ⟨k, hk⟩ ∧ (⟨k, hk⟩ : Fin N) ∈ S ∧ (preIn S k).length < h) := by
  rw [preIn_succ S hk]
  by_cases hkS : (⟨k, hk⟩ : Fin N) ∈ S
  · rw [ite_eq_left hkS, List.take_append, List.mem_append]
    constructor
    · rintro (h₁ | h₂)
      · exact Or.inl h₁
      · right
        have hpos : 0 < h - (preIn S k).length := by
          by_contra hz
          rw [show h - (preIn S k).length = 0 by omega, List.take_zero] at h₂
          exact absurd h₂ List.not_mem_nil
        rw [List.take_of_length_le (by simp; omega), List.mem_singleton] at h₂
        exact ⟨h₂, hkS, by omega⟩
    · rintro (h₁ | ⟨rfl, -, h₃⟩)
      · exact Or.inl h₁
      · right
        rw [List.take_of_length_le (by simp; omega)]
        exact List.mem_singleton_self _
  · rw [ite_eq_right hkS, List.append_nil]
    constructor
    · exact Or.inl
    · rintro (h₁ | ⟨-, h₂, -⟩)
      · exact h₁
      · exact absurd h₂ hkS

/-- The vertex `k` is not among the vertices below `k`. -/
theorem not_mem_take_preIn (S : Finset (Fin N)) (h : ℕ) {k : ℕ} (hk : k < N) :
    (⟨k, hk⟩ : Fin N) ∉ (preIn S k).take h := fun hm =>
  absurd (lt_of_mem_preIn (List.mem_of_mem_take hm)) (lt_irrefl k)

/-- The length of the kept prefix. -/
theorem length_take_preIn_succ (S : Finset (Fin N)) (h : ℕ) {k : ℕ} (hk : k < N) :
    ((preIn S (k + 1)).take h).length =
      if (⟨k, hk⟩ : Fin N) ∈ S ∧ (preIn S k).length < h then ((preIn S k).take h).length + 1
      else ((preIn S k).take h).length := by
  rw [List.length_take, List.length_take, preIn_succ S hk]
  by_cases hkS : (⟨k, hk⟩ : Fin N) ∈ S
  · rw [ite_eq_left hkS, List.length_append, List.length_singleton]
    by_cases hl : (preIn S k).length < h
    · rw [ite_eq_left ⟨hkS, hl⟩]; omega
    · rw [ite_eq_right (fun h' => hl h'.2)]; omega
  · rw [ite_eq_right hkS, List.append_nil, ite_eq_right (fun h' => hkS h'.1)]

end LiftRepF

/-! ### `HalfW` -/

namespace HalfW

open LiftRepF

/-- Input: the address of `D` (`LCosetAt`; preserved). -/
abbrev pD : Fin 30 := 0
/-- Input: the address of `A` (`VSetAt`; preserved). -/
abbrev pA : Fin 30 := 1
/-- The frontier. -/
abbrev frontier : Fin 30 := 2
/-- Output: the address of `half D A` (`VSetAt`). -/
abbrev res : Fin 30 := 3
/-- The degree `N`. -/
abbrev n : Fin 30 := 4
/-- Constant one. -/
abbrev one : Fin 30 := 5
/-- The vertex index. -/
abbrev i : Fin 30 := 6
/-- `|A|`. -/
abbrev cnt : Fin 30 := 7
/-- `|A| / 2`. -/
abbrev h : Fin 30 := 8
/-- The number of kept labels so far. -/
abbrev c : Fin 30 := 9
/-- `pA + 1`. -/
abbrev sa : Fin 30 := 10
/-- The address of the flags of `ρ(A)`. -/
abbrev sb : Fin 30 := 11
/-- `res + 1`. -/
abbrev dst : Fin 30 := 12
/-- A flag. -/
abbrev tt : Fin 30 := 13
/-- Address scratch. -/
abbrev ad : Fin 30 := 14
/-- Constant zero. -/
abbrev zero : Fin 30 := 15
/-- The address of `ρ(A)`. -/
abbrev ap : Fin 30 := 16
/-- Scratch. -/
abbrev t : Fin 30 := 17

/-- The bank of `FinsetActW`: register `j` is register `18 + j`. -/
def fbank (j : Fin 12) : Fin 30 := ⟨18 + j.val, by have := j.2; omega⟩

/-- Bank register `FinsetActW.pg`. -/
abbrev fPg : Fin 30 := fbank HalvingToolsW.FinsetActW.pg
/-- Bank register `FinsetActW.ps`. -/
abbrev fPs : Fin 30 := fbank HalvingToolsW.FinsetActW.ps
/-- Bank register `FinsetActW.frontier`. -/
abbrev fFr : Fin 30 := fbank HalvingToolsW.FinsetActW.frontier
/-- Bank register `FinsetActW.res`. -/
abbrev fRes : Fin 30 := fbank HalvingToolsW.FinsetActW.res

/-- `FinsetActW` in its bank. -/
def actCode : Code .standard 30 := HalvingToolsW.FinsetActW.program.rename fbank

theorem fbank_injective : fbank.Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [fbank] at this
  exact Fin.ext (by omega)

theorem fbank_ne (j : Fin 12) (r : Fin 30) (hr : r.val < 18) : fbank j ≠ r := by
  intro e
  have := congrArg Fin.val e
  simp only [fbank] at this
  omega

/-- Count the flags of `A`. -/
def countBody : Code .standard 30 := ram[ tt ← sa + i; tt ← *tt; cnt ← cnt + tt; i ← i + one ]

/-- All flags of `A`. -/
def countLoop : Code .standard 30 := .loop (.lt i n) countBody

/-- The label `i`: kept iff it lies in `ρ(A)` and fewer than `h` labels are kept. -/
def scanBody : Code .standard 30 := ram[
  tt ← sb + i; tt ← *tt; ad ← dst + i;
  if tt = one then [ if c < h then [ *ad ← one; c ← c + one ] else [ *ad ← zero ] ]
  else [ *ad ← zero ];
  i ← i + one ]

/-- All labels. -/
def scanLoop : Code .standard 30 := .loop (.lt i n) scanBody

/-- **`half D A`**: count `|A|`, the image `ρ(A)`, then the first `|A| / 2` labels of `ρ(A)`. -/
def program : Code .standard 30 := ram[
  one ← #1; zero ← #0; n ← *pA; sa ← pA + one; cnt ← #0; i ← #0; ⟪countLoop⟫;
  t ← #2; h ← cnt / t; t ← pD + one; t ← *t;
  fPg ← t; fPs ← pA; fFr ← frontier; ⟪actCode⟫; ap ← fRes; frontier ← fFr;
  sb ← ap + one; res ← frontier; *res ← n; dst ← res + one; c ← #0; i ← #0; ⟪scanLoop⟫;
  t ← dst + n; frontier ← t ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 30 * N + HalvingToolsW.FinsetActW.time N + 40

/-- The cells allocated for degree `N`. -/
def alloc (N : ℕ) : ℕ := 2 * N + 2

/-- The invariant of the count after `k` vertices. -/
def CInv (P0 N : ℕ) (A : Finset (Fin N)) (m₀ : ℕ → ℕ) (x : Data 30) (k : ℕ) (y : Data 30) :
    Prop :=
  y.regs sa = P0 + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs cnt = (preIn A k).length ∧
    y.mem = m₀ ∧ ∀ r : Fin 30, r ≠ tt → r ≠ cnt → r ≠ i → y.regs r = x.regs r

theorem count_step {w P0 N f : ℕ} {A : Finset (Fin N)} {m₀ : ℕ → ℕ} {x : Data 30}
    (hA : VSetAt w m₀ P0 A f) (hfit : Fits w f) (y : Data 30) (hy : CInv P0 N A m₀ x (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w countBody y z 4 ∧ CInv P0 N A m₀ x (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ysa, yn, yone, ycnt, ym, yregs⟩ := hy
  have hAf := hA.1
  have hflag : y.mem (P0 + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ A then 1 else 0 := by
    rw [ym]; exact hA.2.2 ⟨k, hlt⟩
  have hlen := length_preIn_le A k
  have f1 : Fits w (P0 + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w ((preIn A k).length + 1) := hfit.of_le (by omega)
  have hpre := preIn_succ A hlt
  unfold countBody
  by_cases hkA : (⟨k, hlt⟩ : Fin N) ∈ A
  · rw [ite_eq_left hkA] at hflag hpre
    wram_exec [ysa, hk, hflag, ycnt, yone]
    refine ⟨⟨by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp; rw [hpre, List.length_append, List.length_singleton], by wram_simp [ym],
      fun r h₁ h₂ h₃ => by wram_simp; exact yregs r h₁ h₂ h₃⟩, by wram_simp⟩
  · rw [ite_eq_right hkA] at hflag hpre
    wram_exec [ysa, hk, hflag, ycnt, yone]
    refine ⟨⟨by wram_simp [ysa], by wram_simp [yn], by wram_simp [yone],
      by wram_simp; rw [hpre, List.append_nil], by wram_simp [ym],
      fun r h₁ h₂ h₃ => by wram_simp; exact yregs r h₁ h₂ h₃⟩, by wram_simp⟩

/-- The invariant of the scan after `k` labels, from the memory `m₀` at its start (`S = ρ(A)`,
the flags of `S` at `Q + 1`, the output at `F`). -/
def SInv (Q N F H : ℕ) (S : Finset (Fin N)) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 30) : Prop :=
  y.regs sb = Q + 1 ∧ y.regs dst = F + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs h = H ∧ y.regs c = ((preIn S k).take H).length ∧
    (∀ u, u < k → ∀ (hN : u < N), y.mem (F + 1 + u) =
      if (⟨u, hN⟩ : Fin N) ∈ (preIn S k).take H then 1 else 0) ∧
    ∀ a, ¬(F + 1 ≤ a ∧ a < F + 1 + k) → y.mem a = m₀ a

theorem scan_step {w Q N F H : ℕ} {S : Finset (Fin N)} {m₀ : ℕ → ℕ} (hS : VSetAt w m₀ Q S F)
    (hfit : Fits w (F + 1 + N)) (hH : H ≤ N) (y : Data 30) (hy : SInv Q N F H S m₀ (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w scanBody y z 12 ∧ SInv Q N F H S m₀ (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨ysb, ydst, yn, yone, yzero, yh, yc, hdone, hrest⟩ := hy
  have hSf := hS.1
  have hflag : y.mem (Q + 1 + k) = if (⟨k, hlt⟩ : Fin N) ∈ S then 1 else 0 := by
    rw [hrest _ (by omega)]; exact hS.2.2 ⟨k, hlt⟩
  have hl1 := length_preIn_le S k
  have hlenk : ((preIn S k).take H).length ≤ H := by rw [List.length_take]; omega
  have f1 : Fits w (Q + 1 + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + k) := hfit.of_le (by omega)
  have f4 : Fits w (((preIn S k).take H).length + 1) := hfit.of_le (by omega)
  have hclt : ((preIn S k).take H).length < H ↔ (preIn S k).length < H := by
    rw [List.length_take]; omega
  have hmem := mem_take_preIn_succ S H hlt
  have hnot := not_mem_take_preIn S H hlt
  have hlen := length_take_preIn_succ S H hlt
  -- the flag written for `k`, and the cells below `k`
  have hold : ∀ u, u < k → ∀ (hN : u < N),
      ((⟨u, hN⟩ : Fin N) ∈ (preIn S (k + 1)).take H ↔ (⟨u, hN⟩ : Fin N) ∈ (preIn S k).take H) := by
    intro u hu hN
    rw [hmem]
    constructor
    · rintro (h₁ | ⟨h₂, -, -⟩)
      · exact h₁
      · exact absurd (congrArg Fin.val h₂) (by simp; omega)
    · exact Or.inl
  unfold scanBody
  by_cases hkS : (⟨k, hlt⟩ : Fin N) ∈ S
  · rw [ite_eq_left hkS] at hflag
    by_cases hc : ((preIn S k).take H).length < H
    · have hkept : (⟨k, hlt⟩ : Fin N) ∈ (preIn S (k + 1)).take H :=
        (hmem ⟨k, hlt⟩).2 (Or.inr ⟨rfl, hkS, hclt.1 hc⟩)
      rw [ite_eq_left ⟨hkS, hclt.1 hc⟩] at hlen
      wram_exec [ysb, hk, hflag, ydst, yone, yc, yh, hc]
      refine ⟨⟨by wram_simp [ysb], by wram_simp [ydst], by wram_simp [yn], by wram_simp [yone],
        by wram_simp [yzero], by wram_simp [yh], by wram_simp; rw [hlen], fun u hu hN => ?_,
        fun a ha => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
        · wram_simp
          rw [hdone u hu hN]
          by_cases hm : (⟨u, hN⟩ : Fin N) ∈ (preIn S k).take H
          · rw [ite_eq_left hm, ite_eq_left ((hold u hu hN).2 hm)]
          · rw [ite_eq_right hm, ite_eq_right (fun h' => hm ((hold u hu hN).1 h'))]
        · wram_simp
          rw [ite_eq_left hkept]
      · wram_simp
        exact hrest a (by omega)
    · have hnk : (⟨k, hlt⟩ : Fin N) ∉ (preIn S (k + 1)).take H := by
        intro h'
        rcases (hmem ⟨k, hlt⟩).1 h' with h₁ | ⟨-, -, h₃⟩
        · exact hnot h₁
        · exact hc (hclt.2 h₃)
      rw [ite_eq_right (fun h' => hc (hclt.2 h'.2))] at hlen
      wram_exec [ysb, hk, hflag, ydst, yone, yc, yh, hc, yzero]
      refine ⟨⟨by wram_simp [ysb], by wram_simp [ydst], by wram_simp [yn], by wram_simp [yone],
        by wram_simp [yzero], by wram_simp [yh], by wram_simp; rw [hlen, yc],
        fun u hu hN => ?_, fun a ha => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
        · wram_simp
          rw [hdone u hu hN]
          by_cases hm : (⟨u, hN⟩ : Fin N) ∈ (preIn S k).take H
          · rw [ite_eq_left hm, ite_eq_left ((hold u hu hN).2 hm)]
          · rw [ite_eq_right hm, ite_eq_right (fun h' => hm ((hold u hu hN).1 h'))]
        · wram_simp
          rw [ite_eq_right hnk]
      · wram_simp
        exact hrest a (by omega)
  · rw [ite_eq_right hkS] at hflag
    have hnk : (⟨k, hlt⟩ : Fin N) ∉ (preIn S (k + 1)).take H := by
      intro h'
      rcases (hmem ⟨k, hlt⟩).1 h' with h₁ | ⟨-, h₂, -⟩
      · exact hnot h₁
      · exact hkS h₂
    rw [ite_eq_right (fun h' => hkS h'.1)] at hlen
    wram_exec [ysb, hk, hflag, ydst, yone, yzero]
    refine ⟨⟨by wram_simp [ysb], by wram_simp [ydst], by wram_simp [yn], by wram_simp [yone],
      by wram_simp [yzero], by wram_simp [yh], by wram_simp; rw [hlen, yc],
      fun u hu hN => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · wram_simp
        rw [hdone u hu hN]
        by_cases hm : (⟨u, hN⟩ : Fin N) ∈ (preIn S k).take H
        · rw [ite_eq_left hm, ite_eq_left ((hold u hu hN).2 hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h' => hm ((hold u hu hN).1 h'))]
      · wram_simp
        rw [ite_eq_right hnk]
    · wram_simp
      exact hrest a (by omega)

set_option maxHeartbeats 1000000 in
/-- **The canonical half on the word RAM** (refines `half`). With a labeling coset `D` at `pD`
(`LCosetAt`) and a set of vertices `A` at `pA` (`VSetAt`), of degree `N`, below the frontier `f`,
and `f + alloc N` fitting a word, the program writes `half D A` (`VSetAt`) at the address in `res`
(at least `f`), within `time N` instructions. The frontier ends at `f + alloc N`; memory below `f`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 30) {N f : ℕ} {D : LCoset N} {A : Finset (Fin N)}
    (hf : x.regs frontier = f) (hD : LCosetAt w x.mem (x.regs pD) D f)
    (hA : VSetAt w x.mem (x.regs pA) A f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ f ≤ y.regs res ∧
      VSetAt w y.mem (y.regs res) (half D A) (y.regs frontier) ∧
      y.regs frontier = f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pD = x.regs pD ∧ y.regs pA = x.regs pA := by
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pD = p := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa] at hA
  obtain ⟨hDf, -, hDρ, -⟩ := hD
  have hal : alloc N = 2 * N + 2 := rfl
  have hFA : HalvingToolsW.FinsetActW.alloc N = N + 1 := rfl
  have hAf := hA.1
  have hAN := hA.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have fPa : Fits w (Pa + 1) := hfit.of_le (by omega)
  have fPd : Fits w (Pd + 1) := hfit.of_le (by omega)
  have hfitf : Fits w f := hfit.of_le (by omega)
  -- the count
  unfold program
  wram_exec [hPa, hAN]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hC₁ : CInv Pa N A x.mem y₁ (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    refine ⟨by wram_simp [hPa], by wram_simp, by wram_simp, by wram_simp; simp [preIn_zero],
      rfl, fun r _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂sa, y₂n, y₂one, y₂cnt, y₂m, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := countBody) (N := N) (T := 4)
      (CInv Pa N A x.mem y₁) (fun z hz => hz.2.1) (count_step hA hfitf) (by omega) hC₁
  rw [hy₁i, Nat.sub_zero] at hy₂
  rw [length_preIn_self] at y₂cnt
  have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
  have y₂f : y₂.regs frontier = f := by
    rw [y₂regs _ (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  have y₂pD : y₂.regs pD = Pd := by
    rw [y₂regs _ (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hPd]
  have y₂pA : y₂.regs pA = Pa := by
    rw [y₂regs _ (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hPa]
  have y₂zero : y₂.regs zero = 0 := by
    rw [y₂regs _ (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have fc : Fits w A.card := hfit.of_le (by omega)
  have rD : y₂.mem (Pd + 1) = x.mem (Pd + 1) := by rw [y₂m]
  -- the image `ρ(A)`
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂cnt, y₂pD, rD, y₂pA, y₂f, y₂one]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = x.mem := by subst hz₃; rw [← y₂m]; rfl
  wram_call (HalvingToolsW.FinsetActW.exec (z₃.comap fbank) (σ := D.1) (s := A) (f := f)
      (by show z₃.regs fFr = f; subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs fPg) D.1 f; rw [em₃]; subst hz₃; wram_simp; exact hDρ)
      (by show HalvingToolsW.FinsetAt z₃.mem (z₃.regs fPs) A f; rw [em₃]; subst hz₃; wram_simp;
          exact hA)
      (hfit.of_le (by rw [hal, hFA]; omega)))
    renamed fbank_injective with u₃ ⟨⟨hres₃, himg₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin 30, r.val < 18 → u₃.regs r = z₃.regs r :=
    fun r hr => hframe₃ r fun j => fbank_ne j r hr
  rw [← map_toEmbedding_eq_image] at himg₃
  rw [hfr₃, hFA] at himg₃
  have hS₃ : VSetAt w u₃.mem f (A.map D.1.toEmbedding) (f + (N + 1)) := himg₃
  have u₃n : u₃.regs n = N := by rw [k₃ n (by decide)]; subst hz₃; wram_simp [y₂n]
  have u₃one : u₃.regs one = 1 := by rw [k₃ one (by decide)]; subst hz₃; wram_simp [y₂one]
  have u₃zero : u₃.regs zero = 0 := by rw [k₃ zero (by decide)]; subst hz₃; wram_simp [y₂zero]
  have u₃h : u₃.regs h = A.card / 2 := by rw [k₃ h (by decide)]; subst hz₃; wram_simp
  have u₃pD : u₃.regs pD = Pd := by rw [k₃ pD (by decide)]; subst hz₃; wram_simp [y₂pD]
  have u₃pA : u₃.regs pA = Pa := by rw [k₃ pA (by decide)]; subst hz₃; wram_simp [y₂pA]
  have fF1 : Fits w (f + (N + 1) + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (f + 1) := hfit.of_le (by omega)
  -- the scan
  wram_exec [hres₃, hfr₃, hFA, u₃n, u₃one]
  refine WP.name fun y₄ hy₄ => ?_
  have hy₄i : y₄.regs i = 0 := by subst hy₄; wram_simp
  have hS₄ : VSetAt w y₄.mem f (A.map D.1.toEmbedding) (f + (N + 1)) := by
    refine hS₃.frame fun a ha₁ ha₂ => ?_
    subst hy₄
    wram_simp [show a ≠ f + (N + 1) by omega]
  have hI₄ : SInv f N (f + (N + 1)) (A.card / 2) (A.map D.1.toEmbedding) y₄.mem (y₄.regs i) y₄ := by
    rw [hy₄i]
    subst hy₄
    refine ⟨by wram_simp, by wram_simp, by wram_simp [u₃n], by wram_simp [u₃one],
      by wram_simp [u₃zero], by wram_simp [u₃h], by wram_simp; simp [preIn_zero],
      fun u hu => absurd hu (Nat.not_lt_zero _), fun a _ => rfl⟩
  have hH : A.card / 2 ≤ N := by omega
  obtain ⟨y₅, hy₅, ⟨-, y₅dst, y₅n, -, -, -, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := scanBody) (N := N) (T := 12)
      (SInv f N (f + (N + 1)) (A.card / 2) (A.map D.1.toEmbedding) y₄.mem) (fun z hz => hz.2.2.1)
      (scan_step hS₄ (hfit.of_le (by omega)) hH) (by omega) hI₄
  rw [hy₄i, Nat.sub_zero] at hy₅
  have y₅res : y₅.regs res = f + (N + 1) := by
    rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp
  have y₅pD : y₅.regs pD = Pd := by rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp [u₃pD]
  have y₅pA : y₅.regs pA = Pa := by rw [hy₅.regs_eq (by decide)]; subst hy₄; wram_simp [u₃pA]
  have hm₄ : ∀ a, a ≠ f + (N + 1) → y₄.mem a = u₃.mem a := by
    intro a ha; subst hy₄; wram_simp [ha]
  have hm₄f : y₄.mem (f + (N + 1)) = N := by subst hy₄; wram_simp [u₃n]
  have f5 : Fits w (f + (N + 1) + 1 + N) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₅ ?_
  wram_exec [y₅dst, y₅n]
  refine ⟨by unfold time; omega, by wram_simp [y₅res]; omega, ?_, by wram_simp; rw [hal]; omega,
    fun a ha => ?_, by wram_simp [y₅pD]; exact hPd.symm, by wram_simp [y₅pA]; exact hPa.symm⟩
  · wram_simp
    rw [y₅res]
    refine ⟨by omega, by rw [hrest _ (by omega), hm₄f], fun u => ?_⟩
    rw [hdone u u.2 u.2, preIn_self, half]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (List.mem_toFinset.2 (by simpa using h₁)) h₂
    · exact absurd (by simpa using List.mem_toFinset.1 h₂) h₁
    · rfl
  · wram_simp
    rw [hrest a (by omega), hm₄ a (by omega), hmem₃ a ha, em₃]

/-- `HalfW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 30 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {D : LCoset N} {A : Finset (Fin N)} (hf : x.regs (g frontier) = f)
    (hD : LCosetAt w x.mem (x.regs (g pD)) D f) (hA : VSetAt w x.mem (x.regs (g pA)) A f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ f ≤ y.regs (g res) ∧
      VSetAt w y.mem (y.regs (g res)) (half D A) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pD) = x.regs (g pD) ∧ y.regs (g pA) = x.regs (g pA) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hD hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

theorem time_mono {N N' : ℕ} (hN : N ≤ N') : time N ≤ time N' := by
  unfold time HalvingToolsW.FinsetActW.time
  omega

theorem alloc_mono {N N' : ℕ} (hN : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

end HalfW

end ShortestVectorLIP.WordRAM.SW19W
