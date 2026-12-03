import ShortestVectorLIP.WordRAM.KL90.ActionW2

/-!
# [KL90] stage W4 on the word RAM: sets of points as points of an action

Steps 4 and 6 of Luks's simplicity test (`Algorithm/KL90/PNSRound.lean`) run TEST_ACTION on orbits
of sets: the directed cycles `O_z` as sets of edges, `Finset (Fin k × Fin k)`, and the unordered pairs
`{x, y}`, `Finset (Fin k)`, with the pointwise action (`open Pointwise`) and equality. This file gives
the memory representations (characteristic vectors) and the word-RAM codes of the action and of
equality, as PairStabilizer's `PtRep`, `ActCode`, `EqvCode`. No result of the paper is proved here.

## Representations

* `finsetRep`: a set `s : Finset (Fin N)` at `p` is the cell `p` holding `N` and the cells
  `p + 1 + i` holding `[i ∈ s]` (`1` or `0`).

## Programs

* `VecEqW` (12 registers): equality of two word vectors of length `len`.
* `finsetEqCode : EqvCode finsetRep unitCtxRep (fun _ => eqRel)`.
* `FinsetActW` (12 registers): the image `g • s` by the scatter `out[g i] = in[i]`;
  `finsetActCode : ActCode finsetRep (fun g s => g • s)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW
open scoped Pointwise

/-! ### Level F -/

/-- Membership in the image of a set under a permutation. -/
theorem mem_perm_smul_finset_iff {N : ℕ} (g : Equiv.Perm (Fin N)) (s : Finset (Fin N))
    (t : Fin N) : t ∈ g • s ↔ g.symm t ∈ s := by
  conv_lhs => rw [show t = g • (g.symm t) by simp [Equiv.Perm.smul_def]]
  exact Finset.smul_mem_smul_finset_iff g

/-! ### Representation -/

/-- **Sets of points**: the cell `p` holds `N`, the cell `p + 1 + i` holds `[i ∈ s]`. -/
def finsetRep : PtRep (fun N => Finset (Fin N)) where
  At {N} _ m p s f := p + 1 + N ≤ f ∧ m p = N ∧ ∀ i : Fin N, m (p + 1 + i) = if i ∈ s then 1 else 0
  mono_mem {N} _ _ _ _ _ _ h hm := ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1,
    fun i => by rw [hm _ (by have := h.1; have := i.2; omega)]; exact h.2.2 i⟩
  mono h hf := ⟨h.1.trans hf, h.2⟩
  size _ := 0

/-! ### Equality of word vectors -/

namespace VecEqW

/-- Input: the first vector. -/
abbrev pa : Fin 12 := 0
/-- Input: the second vector. -/
abbrev pb : Fin 12 := 1
/-- Input: the length. -/
abbrev len : Fin 12 := 2
/-- Output: `1` iff the vectors are equal. -/
abbrev flag : Fin 12 := 3
/-- Loop index. -/
abbrev i : Fin 12 := 4
/-- Scratch. -/
abbrev u : Fin 12 := 5
/-- Scratch. -/
abbrev v : Fin 12 := 6
/-- Address scratch. -/
abbrev ad : Fin 12 := 7
/-- Constant one. -/
abbrev one : Fin 12 := 8
/-- Constant zero. -/
abbrev zero : Fin 12 := 9

/-- Compare the entries `i`. -/
def body : Code .standard 12 := ram[
  ad ← pa + one; ad ← ad + i; u ← *ad; ad ← pb + one; ad ← ad + i; v ← *ad;
  if u = v then [ u ← u ] else [ flag ← zero ]; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i len) body

/-- **Equality of two vectors** (cells `pa + 1 + i`, `pb + 1 + i`, `i < len`). -/
def program : Code .standard 12 := ram[ one ← #1; zero ← #0; flag ← #1; i ← #0; ⟪loop⟫ ]

/-- The instruction bound for length `L`. -/
def time (L : ℕ) : ℕ := L * 13 + 6

private def Inv (A B L : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs pa = A ∧ y.regs pb = B ∧ y.regs len = L ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.mem = m ∧ y.regs flag = if ∀ k < j, m (A + 1 + k) = m (B + 1 + k) then 1 else 0

private theorem body_step {w A B L : ℕ} {m : ℕ → ℕ} (hfA : Fits w (A + 1 + L))
    (hfB : Fits w (B + 1 + L))
    (y : Data 12) (hy : Inv A B L m (y.regs i) y) (hlt : y.regs i < L) :
    ∃ z, ExecWithin w body y z 11 ∧ Inv A B L m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hA, hB, hL, h1, h0, hm, hfl⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hfl hlt ⊢
  have f1 : Fits w (A + 1) := hfA.of_le (by omega)
  have f2 : Fits w (A + 1 + j) := hfA.of_le (by omega)
  have f3 : Fits w (B + 1) := hfB.of_le (by omega)
  have f4 : Fits w (B + 1 + j) := hfB.of_le (by omega)
  have f5 : Fits w (j + 1) := hfA.of_le (by omega)
  have hiff : (∀ k < j + 1, m (A + 1 + k) = m (B + 1 + k)) ↔
      (∀ k < j, m (A + 1 + k) = m (B + 1 + k)) ∧ m (A + 1 + j) = m (B + 1 + j) :=
    Nat.forall_lt_succ_right
  unfold body
  wram_exec [hA, hB, h1, h0, hm, hj]
  · refine ⟨⟨by wram_simp [hA], by wram_simp [hB], by wram_simp [hL], by wram_simp [h1],
      by wram_simp [h0], by wram_simp [hm], ?_⟩, by wram_simp⟩
    wram_simp [hfl]
    by_cases hall : ∀ k < j, m (A + 1 + k) = m (B + 1 + k)
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, hc⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · refine ⟨⟨by wram_simp [hA], by wram_simp [hB], by wram_simp [hL], by wram_simp [h1],
      by wram_simp [h0], by wram_simp [hm], ?_⟩, by wram_simp⟩
    wram_simp [h0]
    rw [ite_eq_right fun h => hc (hiff.1 h).2]

/-- **Equality of two vectors.** -/
theorem exec {w : ℕ} (x : Data 12) {A B L : ℕ} (hA : x.regs pa = A) (hB : x.regs pb = B)
    (hL : x.regs len = L) (hfA : Fits w (A + 1 + L)) (hfB : Fits w (B + 1 + L)) :
    ∃ y, ExecWithin w program x y (time L) ∧
      y.regs flag = (if ∀ k < L, x.mem (A + 1 + k) = x.mem (B + 1 + k) then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pa = A ∧ y.regs pb = B ∧ y.regs len = L := by
  have h1 : Fits w 1 := hfA.of_le (by omega)
  unfold program time
  wram_exec []
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv A B L x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    refine ⟨by wram_simp [hA], by wram_simp [hB], by wram_simp [hL], by wram_simp,
      by wram_simp, rfl, ?_⟩
    wram_simp
    rw [ite_eq_left fun k hk => absurd hk (Nat.not_lt_zero k)]
  obtain ⟨z, hz, ⟨hzA, hzB, hzL, -, -, hzm, hzfl⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := len) (body := body)
      (Inv A B L x.mem) (fun y hy => hy.2.2.1) (body_step hfA hfB) (by omega) hP
  rw [hyi] at hz
  exact WP.of_execWithin hz ⟨by omega, hzfl, hzm, hzA, hzB, hzL⟩

/-- **Equality of two vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {A B L : ℕ}
    (hA : x.regs (g pa) = A) (hB : x.regs (g pb) = B) (hL : x.regs (g len) = L)
    (hfA : Fits w (A + 1 + L)) (hfB : Fits w (B + 1 + L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L) ∧
      y.regs (g flag) = (if ∀ k < L, x.mem (A + 1 + k) = x.mem (B + 1 + k) then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs (g pa) = A ∧ y.regs (g pb) = B ∧ y.regs (g len) = L ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hA hB hL hfA hfB)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end VecEqW

/-! ### Equality of sets -/

namespace FinsetEqCW

/-- The registers of `VecEqW` in the code: `pa, pb, len` at `pa', pb', nn` of the code. -/
def fb (j : Fin 12) : Fin 17 := if j.val = 2 then 13 else ⟨j.val, by have := j.2; omega⟩

theorem fb_injective : fb.Injective := by
  intro a b e
  unfold fb at e
  split_ifs at e with h1 h2 h2
  · exact Fin.ext (by omega)
  · have := congrArg Fin.val e; simp at this; have := b.2; omega
  · have := congrArg Fin.val e; simp at this; have := a.2; omega
  · exact Fin.ext (by simpa using congrArg Fin.val e)

theorem fb_ne (j : Fin 12) (q : Fin 17) (hq : 12 ≤ q.val) (hq' : q.val ≠ 13) : fb j ≠ q := by
  intro e
  unfold fb at e
  split_ifs at e
  · subst e; simp at hq'
  · have := congrArg Fin.val e; simp at this; have := j.2; omega

end FinsetEqCW

/-- **Equality of sets** (`KL90.eqRel`, by `VecEqW`) as an `EqvCode`. -/
def finsetEqCode : EqvCode finsetRep unitCtxRep (fun _ => KL90.eqRel) where
  r := 17
  code := VecEqW.program.rename FinsetEqCW.fb
  pc := 12
  pa := FinsetEqCW.fb VecEqW.pa
  pb := FinsetEqCW.fb VecEqW.pb
  nn := 13
  beta := 14
  half := 15
  frontier := 16
  flag := FinsetEqCW.fb VecEqW.flag
  roles_nodup := by decide
  time N _ _ := VecEqW.time N
  exec {w} x {N f c a b} _ _ _ hnn hf _ ha hb hfit := by
    obtain ⟨y, hy, hflag, hmem, hpa, hpb, hlen, hframe⟩ :=
      VecEqW.exec_rename FinsetEqCW.fb FinsetEqCW.fb_injective x rfl rfl
        (show x.regs (FinsetEqCW.fb VecEqW.len) = N from hnn)
        (hfit.of_le (by have := ha.1; omega)) (hfit.of_le (by have := hb.1; omega))
    have hfr : y.regs (16 : Fin 17) = f := by
      rw [hframe _ fun j => FinsetEqCW.fb_ne j _ (by decide) (by decide)]; exact hf
    refine ⟨y, hy, ?_, by rw [hfr], by rw [hfr]; omega, fun a' _ => by rw [hmem],
      fun r hr => ?_⟩
    · show y.regs (FinsetEqCW.fb VecEqW.flag) = (KL90.eqRel a b).toNat
      rw [hflag]
      have hiff : (∀ k < N, x.mem (x.regs (FinsetEqCW.fb VecEqW.pa) + 1 + k) =
          x.mem (x.regs (FinsetEqCW.fb VecEqW.pb) + 1 + k)) ↔ a = b := by
        constructor
        · intro h
          ext t
          have e := h t t.2
          rw [ha.2.2 t, hb.2.2 t] at e
          by_cases h1 : t ∈ a <;> by_cases h2 : t ∈ b <;> simp_all
        · rintro rfl k hk
          rw [ha.2.2 ⟨k, hk⟩, hb.2.2 ⟨k, hk⟩]
      by_cases hab : a = b
      · rw [ite_eq_left (hiff.2 hab)]; simp [KL90.eqRel, hab]
      · rw [ite_eq_right (fun h => hab (hiff.1 h))]; simp [KL90.eqRel, hab]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hframe _ fun j => FinsetEqCW.fb_ne j _ (by decide) (by decide)
      · exact hpa
      · exact hpb
      · exact hlen.trans hnn.symm
      · exact hframe _ fun j => FinsetEqCW.fb_ne j _ (by decide) (by decide)
      · exact hframe _ fun j => FinsetEqCW.fb_ne j _ (by decide) (by decide)

/-! ### The action on sets -/

namespace FinsetActW

/-- Input: the permutation `g` (`PermAt`). -/
abbrev pg : Fin 12 := 0
/-- Input: the set `s`. -/
abbrev px : Fin 12 := 1
/-- Input: the degree `N`. -/
abbrev nn : Fin 12 := 2
/-- `radix w` (unused). -/
abbrev beta : Fin 12 := 3
/-- `w / 2` (unused). -/
abbrev half : Fin 12 := 4
/-- The frontier. -/
abbrev frontier : Fin 12 := 5
/-- Output: the set `g • s`. -/
abbrev res : Fin 12 := 6
/-- Loop index. -/
abbrev i : Fin 12 := 7
/-- The image `g i`. -/
abbrev t : Fin 12 := 8
/-- Address scratch. -/
abbrev ad : Fin 12 := 9
/-- Constant one. -/
abbrev one : Fin 12 := 10
/-- The entry `[i ∈ s]`. -/
abbrev u : Fin 12 := 11

/-- `out[g i] = in[i]`. -/
def body : Code .standard 12 := ram[
  ad ← px + one; ad ← ad + i; u ← *ad; t ← pg + one; t ← t + i; t ← *t;
  ad ← res + one; ad ← ad + t; *ad ← u; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i nn) body

/-- **The image of a set** at the frontier: the header `N`, the scatter, the frontier after the
`N + 1` cells. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; *res ← nn; i ← #0; ⟪loop⟫; ad ← res + one; frontier ← ad + nn ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := N * 12 + 8

private def Inv {N : ℕ} (g : Equiv.Perm (Fin N)) (PG PX f : ℕ) (m : ℕ → ℕ) (j : ℕ)
    (y : Data 12) : Prop :=
  y.regs pg = PG ∧ y.regs px = PX ∧ y.regs nn = N ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs frontier = f ∧ (∀ a < f, y.mem a = m a) ∧ y.mem f = N ∧
    ∀ k : Fin N, k.val < j → y.mem (f + 1 + g k) = m (PX + 1 + k)

private theorem body_step {w N PG PX f : ℕ} {g : Equiv.Perm (Fin N)} {m : ℕ → ℕ}
    (hg : PermAt w m PG g f) (hpx : PX + 1 + N ≤ f) (hfit : Fits w (f + 1 + N)) (y : Data 12)
    (hy : Inv g PG PX f m (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv g PG PX f m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hPG, hPX, hN, hres, h1, hfr, hlow, hhd, hk⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hk hlt ⊢
  have hgf := hg.1
  have hgj : y.mem (PG + 1 + j) = (g ⟨j, hlt⟩ : ℕ) := by
    rw [hlow _ (by omega)]; exact hg.2.2 ⟨j, hlt⟩
  have hsj : y.mem (PX + 1 + j) = m (PX + 1 + j) := hlow _ (by omega)
  have hgv := (g ⟨j, hlt⟩).2
  have f1 : Fits w (PX + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PX + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (PG + 1) := hfit.of_le (by omega)
  have f4 : Fits w (PG + 1 + j) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1) := hfit.of_le (by omega)
  have f6 : Fits w (f + 1 + (g ⟨j, hlt⟩ : ℕ)) := hfit.of_le (by omega)
  have f7 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hPG, hPX, h1, hres, hj, hgj, hsj]
  refine ⟨⟨by wram_simp [hPG], by wram_simp [hPX], by wram_simp [hN], by wram_simp [hres],
    by wram_simp [h1], by wram_simp [hfr], fun a ha => ?_, ?_, fun k hkj => ?_⟩, by wram_simp⟩
  · wram_simp; exact hlow a ha
  · wram_simp; exact hhd
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | hkj
    · have hne : (g k : ℕ) ≠ g ⟨j, hlt⟩ := fun e =>
        absurd (congrArg Fin.val (g.injective (Fin.ext e))) (by simp; omega)
      have hne' : f + 1 + (g k : ℕ) ≠ f + 1 + (g ⟨j, hlt⟩ : ℕ) := by omega
      wram_simp [hne']
      exact hk k hkj
    · have hk' : k = ⟨j, hlt⟩ := Fin.ext hkj
      subst hk'
      wram_simp

/-- **The image of a set.** -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {g : Equiv.Perm (Fin N)} {s : Finset (Fin N)}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hg : PermAt w x.mem (x.regs pg) g f)
    (hs : finsetRep.At w x.mem (x.regs px) s f) (hfit : Fits w (f + 1 + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      finsetRep.At w y.mem f (g • s) (y.regs frontier) ∧ y.regs frontier = f + 1 + N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg ∧ y.regs px = x.regs px ∧
      y.regs nn = N ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨hsf, -, hse⟩ := hs
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hn]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv g (x.regs pg) (x.regs px) f x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hn], by wram_simp [hf], by wram_simp,
      by wram_simp [hf], fun a ha => ?_, by wram_simp [hf, hn], fun k hk => absurd hk (by omega)⟩
    wram_simp [hf]
  obtain ⟨z, hz, ⟨hzg, hzx, hzn, hzr, hz1, hzf, hzlow, hzhd, hzk⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := nn) (body := body)
      (Inv g (x.regs pg) (x.regs px) f x.mem) (fun y hy => hy.2.2.1)
      (body_step hg (by omega) hfit) (by omega) hP
  have hzb : z.regs beta = y.regs beta := hz.regs_eq (by decide)
  have hzh : z.regs half = y.regs half := hz.regs_eq (by decide)
  rw [hyi] at hz
  refine WP.of_execWithin hz ?_
  wram_exec [hzr, hz1, hzn]
  refine ⟨by wram_simp [hzr], ⟨by wram_simp; omega, by wram_simp [hzhd], fun t => ?_⟩,
    by wram_simp, fun a ha => by wram_simp; exact hzlow a ha, by wram_simp [hzg],
    by wram_simp [hzx], by wram_simp [hzn], ?_, ?_⟩
  · wram_simp
    have e := hzk (g.symm t) (g.symm t).2
    rw [Equiv.apply_symm_apply] at e
    rw [e, hse (g.symm t)]
    by_cases ht : g.symm t ∈ s
    · rw [ite_eq_left ht, ite_eq_left ((mem_perm_smul_finset_iff g s t).2 ht)]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht ((mem_perm_smul_finset_iff g s t).1 h))]
  · wram_simp [hzb]; subst hy; wram_simp
  · wram_simp [hzh]; subst hy; wram_simp

end FinsetActW

/-- **The action on sets** (`g • s`) as an `ActCode`. -/
def finsetActCode : ActCode finsetRep (fun g s => g • s) where
  r := 12
  code := FinsetActW.program
  pg := FinsetActW.pg
  px := FinsetActW.px
  nn := FinsetActW.nn
  beta := FinsetActW.beta
  half := FinsetActW.half
  frontier := FinsetActW.frontier
  res := FinsetActW.res
  roles_nodup := by decide
  time N _ := FinsetActW.time N
  size_act _ _ := rfl
  exec {w} x {N f g s} _ _ _ hnn hf hg hs hfit := by
    obtain ⟨y, hy, hres, hout, hfr, hmem, hpg, hpx, hn, hb, hh⟩ :=
      FinsetActW.exec x hf hnn hg hs (hfit.of_le (by unfold FinsetActW.time; omega))
    refine ⟨y, hy, by show finsetRep.At w y.mem (y.regs FinsetActW.res) (g • s) _; rw [hres]
                      exact hout, by omega, by unfold FinsetActW.time at *; omega,
      hmem, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpg
    · exact hpx
    · exact hn.trans hnn.symm
    · exact hb
    · exact hh

end ShortestVectorLIP.WordRAM.KL90W
