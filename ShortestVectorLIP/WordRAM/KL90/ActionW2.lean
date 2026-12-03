import ShortestVectorLIP.WordRAM.KL90.ActionW
import ShortestVectorLIP.WordRAM.KL90.PartitionW

/-!
# [KL90] toolkit on the word RAM (stage W1): points, actions and tests of the orbit enumeration

The orbit enumeration `ActOrbitFW` (`WordRAM/KL90/ActionW.lean`) is generic in a layout of points
(`PtRep`), an action program (`ActCode`) and a test program (`EqvCode`) of
`WordRAM/Groups/PairStabilizer.lean`. This file provides them for the instances of
`Algorithm/KL90/Action.lean`, and the conversion of an orbit list to its list of points. No result
of the paper is proved here.

## Layouts (all of size `0`)

* `finRep` (points of `Fin N`: a pointer to one cell holding the value), `finPairRep` (pairs: two
  cells `[a, b]`), `permRep` (permutations, `PermAt`); contexts: `unitCtxRep` (no context),
  `funRep` (labels, `FunAt`); `PairStabW.permListRep` (generator lists) is reused.
* `PtsAt R w m q pts f`: a list of points (cell `q` = length, cell `q + 1 + k` a pointer to
  `pts[k]`); for `permRep` it is `PermListAt` (`ptsAt_permRep_iff`).

## Programs

* `PtsOfW` (12 registers): the points of an orbit list (`ActListAt`) as a `PtsAt` list
  (`L.map Prod.fst`, pointers shared); `time n = 9 n + 12`, `alloc n = n + 1`.
* Actions: `finActCode` (`g x`), `finPairActCode` (`(g a, g b)`), `elemActCode` (`g * h`, by
  `PermMul`).
* Tests: `finEqCode`, `finPairEqCode`, `permEqCode` (equality, `KL90.eqRel`; `PermEq` for
  permutations), `labEqCode` (`KL90.labRel lab`), `cosetEqCode C` (`KL90.cosetRel O H`: one
  membership test `a⁻¹ b ∈ ⟨H⟩` by `PairSetEqvW.congrHalf`, for a membership code `C`;
  `time N |H| _ = congrTime C N |H| + 6`).

With `act g x = g • x` for the actions above (`Perm.smul_def`, `Prod.smul_mk`, `smul_eq_mul`),
`ActOrbitFW` with these codes computes `actOrbitCap` (`ActionW.lean`) of the instances
`pointOrbit`, the pair orbits, `classPts`, `cosetPts` and `elementsList` of
`Algorithm/KL90/Action.lean`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Layouts -/

/-- **Points of `Fin N`**: a pointer to one cell holding the value. -/
def finRep : PtRep (fun N => Fin N) where
  At _ m p x f := p < f ∧ m p = (x : ℕ)
  mono_mem h hm := ⟨h.1, by rw [hm _ h.1]; exact h.2⟩
  mono h hf := ⟨lt_of_lt_of_le h.1 hf, h.2⟩
  size _ := 0

/-- **Pairs of points**: a pointer to two cells `[a, b]`. -/
def finPairRep : PtRep (fun N => Fin N × Fin N) where
  At _ m p x f := p + 2 ≤ f ∧ m p = (x.1 : ℕ) ∧ m (p + 1) = (x.2 : ℕ)
  mono_mem h hm := ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1,
    by rw [hm _ (by have := h.1; omega)]; exact h.2.2⟩
  mono h hf := ⟨h.1.trans hf, h.2⟩
  size _ := 0

/-- **Permutations** (`PermAt`). -/
def permRep : PtRep (fun N => Equiv.Perm (Fin N)) where
  At w m p x f := PermAt w m p x f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf
  size _ := 0

/-- **The empty context.** -/
def unitCtxRep : PtRep (fun _ => Unit) where
  At _ _ _ _ _ := True
  mono_mem _ _ := trivial
  mono _ _ := trivial
  size _ := 0

/-- **Labels as a context** (`FunAt`). -/
def funRep : PtRep (fun N => Fin N → Fin N) where
  At _ m p lab f := FunAt m p lab f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf
  size _ := 0

/-- **A list of points**: the cell `q` holds the length and the cell `q + 1 + k` a pointer to the
point `pts[k]`, all below `f`. -/
def PtsAt {X : ℕ → Type} (R : PtRep X) (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (pts : List (X N))
    (f : ℕ) : Prop :=
  q + 1 + pts.length ≤ f ∧ m q = pts.length ∧
    ∀ k (hk : k < pts.length), R.At w m (m (q + 1 + k)) pts[k] f

section PtsAtFrame

variable {X : ℕ → Type} {R : PtRep X} {w : ℕ} {m m' : ℕ → ℕ} {q N : ℕ} {pts : List (X N)}
  {f : ℕ}

/-- **Frame.** A list of points below `f` stays valid when memory below `f` is unchanged. -/
theorem PtsAt.mono_mem (h : PtsAt R w m q pts f) (hm : ∀ a < f, m' a = m a) :
    PtsAt R w m' q pts f := by
  obtain ⟨hq, hlen, hk⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk' => ?_⟩
  rw [hm _ (by omega)]
  exact R.mono_mem (hk k hk') hm

/-- Raising the bound keeps a list of points valid. -/
theorem PtsAt.mono (h : PtsAt R w m q pts f) {f' : ℕ} (hf : f ≤ f') : PtsAt R w m q pts f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => R.mono (h.2.2 k hk) hf⟩

end PtsAtFrame

/-- A list of permutations as points is a `PermListAt`. -/
theorem ptsAt_permRep_iff {w : ℕ} {m : ℕ → ℕ} {q N : ℕ} {l : List (Equiv.Perm (Fin N))} {f : ℕ} :
    PtsAt permRep w m q l f ↔ PermListAt w m q l f := Iff.rfl

/-! ### `PtsOfW`: the points of an orbit list -/

namespace PtsOfW

/-- Input: the orbit list (`ActListAt`; preserved). -/
abbrev pL : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- Output: the list of points (`PtsAt`). -/
abbrev res : Fin 12 := 2
/-- The length. -/
abbrev len : Fin 12 := 3
/-- Loop index. -/
abbrev kk : Fin 12 := 4
/-- The address of the point pointer of entry `kk`. -/
abbrev src : Fin 12 := 5
/-- Scratch. -/
abbrev t : Fin 12 := 6
/-- Scratch. -/
abbrev u : Fin 12 := 7
/-- Constant one. -/
abbrev one : Fin 12 := 8
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 12 := 9

/-- Copy the point pointer of entry `kk`. -/
def body : Code .standard 12 := ram[
  t ← *src; u ← dst + kk; *u ← t; src ← src + one; src ← src + one; src ← src + one; kk ← kk + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt kk len) body

/-- The length, then the pointers. -/
def program : Code .standard 12 := ram[
  one ← #1; len ← *pL; res ← frontier; *res ← len; dst ← res + one;
  src ← pL + one; kk ← #0; ⟪loop⟫; frontier ← dst + len ]

/-- The instruction bound for `n` entries. -/
def time (n : ℕ) : ℕ := 9 * n + 12

/-- The cells written. -/
def alloc (n : ℕ) : ℕ := n + 1

private def Inv (q f n : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs src = q + 1 + 3 * j ∧ y.regs dst = f + 1 ∧ y.regs len = n ∧ y.regs one = 1 ∧
    y.regs pL = q ∧ y.regs res = f ∧
    (∀ k < j, y.mem (f + 1 + k) = m (q + 1 + 3 * k)) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m f n a

private theorem body_step {w q f n : ℕ} {m : ℕ → ℕ} (hq : q + 1 + 3 * n ≤ f)
    (hfit : Fits w (f + (n + 1))) (y : Data 12) (hy : Inv q f n m (y.regs kk) y)
    (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w body y z 7 ∧ Inv q f n m (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hys, hyd, hyl, hyo, hyp, hyr, hdone, hrest⟩ := hy
  have hread : y.mem (q + 1 + 3 * y.regs kk) = m (q + 1 + 3 * y.regs kk) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
  have h1 : Fits w (f + 1 + y.regs kk) := hfit.of_le (by omega)
  have h2 : Fits w (q + 1 + 3 * y.regs kk + 1) := hfit.of_le (by omega)
  have h2' : Fits w (q + 1 + 3 * y.regs kk + 1 + 1) := hfit.of_le (by omega)
  have h2'' : Fits w (q + 1 + 3 * y.regs kk + 1 + 1 + 1) := hfit.of_le (by omega)
  have h3 : Fits w (y.regs kk + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ :=
    prefix_write_step (e := fun k => m (q + 1 + 3 * k)) hdone hrest rfl
  unfold body
  wram_exec [hys, hyd, hyo, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys]; omega, by wram_simp [hyd], by wram_simp [hyl], by wram_simp [hyo],
    by wram_simp [hyp], by wram_simp [hyr], hc', hr'⟩

/-- **The points of an orbit list.** With an orbit list `L` (`ActListAt`, generators `S`) at `pL`
below the frontier `f`, the program writes the list of its points `L.map Prod.fst` (`PtsAt`, the
points shared) at `f`, leaves `f` in `res`, and ends with the frontier `f + |L| + 1`, within
`9 |L| + 12` instructions. Memory below `f` and `pL` are unchanged. -/
theorem exec {X : ℕ → Type} {R : PtRep X} {w : ℕ} (x : Data 12) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {L : List (X N × SLP)} (hf : x.regs frontier = f)
    (hL : ActListAt R w x.mem (x.regs pL) S L f) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs res = f ∧
      PtsAt R w y.mem f (L.map Prod.fst) (y.regs frontier) ∧
      y.regs frontier = f + alloc L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pL = x.regs pL := by
  unfold alloc at hfit ⊢
  obtain ⟨hq, hlen, hent⟩ := hL
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w (f + 1) := hfit.of_le (by omega)
  have h3 : Fits w (x.regs pL + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hlen]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pL) f L.length x.mem (y.regs kk) y := by
    rw [hyk]
    subst hy
    unfold Inv
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hlen], by wram_simp,
      by wram_simp, by wram_simp [hf], fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzd, hzl, -, hzp, hzr, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body)
      (Inv (x.regs pL) f L.length x.mem) (fun y hy => hy.2.2.1)
      (body_step (by omega) hfit) (by omega) hP
  rw [hyk] at hz
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzl]
  refine ⟨by wram_simp [hzr], ⟨by wram_simp; simp only [List.length_map]; omega, ?_,
    fun k hk => ?_⟩, by wram_simp; omega, fun a ha => ?_, by wram_simp [hzp]⟩
  · wram_simp
    rw [hrest f (by omega), Function.update_self, List.length_map]
  · rw [List.length_map] at hk
    wram_simp
    rw [hdone k hk, List.getElem_map]
    exact R.mono (R.mono_mem (hent k hk).1 fun a ha => by
      rw [hrest a (by omega), Function.update_of_ne (by omega)]) (by omega)
  · wram_simp
    rw [hrest a (by omega), Function.update_of_ne (by omega)]

/-- `PtsOfW.exec` on injectively renamed registers. -/
theorem exec_rename {X : ℕ → Type} {R : PtRep X} {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective)
    (x : Data r) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {L : List (X N × SLP)}
    (hf : x.regs (g frontier) = f) (hL : ActListAt R w x.mem (x.regs (g pL)) S L f)
    (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g res) = f ∧
      PtsAt R w y.mem f (L.map Prod.fst) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pL) = x.regs (g pL) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PtsOfW

/-! ### Points of `Fin N`: the action and the tests -/

namespace FinActW

/-- Input: the permutation. -/
abbrev pg : Fin 9 := 0
/-- Input: the point. -/
abbrev px : Fin 9 := 1
/-- The degree (unused). -/
abbrev nn : Fin 9 := 2
/-- `radix w` (unused). -/
abbrev beta : Fin 9 := 3
/-- `w / 2` (unused). -/
abbrev half : Fin 9 := 4
/-- The frontier. -/
abbrev frontier : Fin 9 := 5
/-- Output: the image point. -/
abbrev res : Fin 9 := 6
/-- Scratch. -/
abbrev t : Fin 9 := 7
/-- Constant one. -/
abbrev u : Fin 9 := 8

/-- The cell `g x` at the frontier. -/
def program : Code .standard 9 := ram[
  u ← #1; res ← frontier; t ← *px; t ← pg + t; t ← t + u; t ← *t; *res ← t; frontier ← res + u ]

end FinActW

/-- **The action on points** (`g x`) as an `ActCode`. -/
def finActCode : ActCode finRep (fun g x => g x) where
  r := 9
  code := FinActW.program
  pg := FinActW.pg
  px := FinActW.px
  nn := FinActW.nn
  beta := FinActW.beta
  half := FinActW.half
  frontier := FinActW.frontier
  res := FinActW.res
  roles_nodup := by decide
  time _ _ := 10
  size_act _ _ := rfl
  exec {w} x {N f g p} _ _ _ _ hf hg hp hfit := by
    obtain ⟨hpf, hpv⟩ := hp
    have hpN := p.2
    have hgf := hg.1
    have hread : x.mem (x.regs FinActW.pg + ↑p + 1) = ↑(g p) := by
      rw [show x.regs FinActW.pg + ↑p + 1 = x.regs FinActW.pg + 1 + ↑p by omega]
      exact hg.2.2 p
    have h1 : Fits w 1 := hfit.of_le (by omega)
    have h2 : Fits w (x.regs FinActW.pg + ↑p) := hfit.of_le (by omega)
    have h3 : Fits w (x.regs FinActW.pg + ↑p + 1) := hfit.of_le (by omega)
    have h4 : Fits w (f + 1) := hfit.of_le (by omega)
    unfold CitedRun FinActW.program
    wram_exec [hf, hpv, hread]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, fun a ha => ?_, ?_⟩
    · wram_simp; omega
    · wram_simp
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> wram_simp

namespace FinEqW

/-- Input: the context (unused). -/
abbrev pc : Fin 10 := 0
/-- Input: the first point. -/
abbrev pa : Fin 10 := 1
/-- Input: the second point. -/
abbrev pb : Fin 10 := 2
/-- The degree (unused). -/
abbrev nn : Fin 10 := 3
/-- `radix w` (unused). -/
abbrev beta : Fin 10 := 4
/-- `w / 2` (unused). -/
abbrev half : Fin 10 := 5
/-- The frontier (unchanged). -/
abbrev frontier : Fin 10 := 6
/-- Output: the flag. -/
abbrev flag : Fin 10 := 7
/-- Scratch. -/
abbrev t : Fin 10 := 8
/-- Scratch. -/
abbrev u : Fin 10 := 9

/-- Compare the two cells. -/
def program : Code .standard 10 := ram[
  t ← *pa; u ← *pb; if t = u then [ flag ← #1 ] else [ flag ← #0 ] ]

end FinEqW

/-- **Equality of points** (`KL90.eqRel`) as an `EqvCode`. -/
def finEqCode : EqvCode finRep unitCtxRep (fun _ => KL90.eqRel) where
  r := 10
  code := FinEqW.program
  pc := FinEqW.pc
  pa := FinEqW.pa
  pb := FinEqW.pb
  nn := FinEqW.nn
  beta := FinEqW.beta
  half := FinEqW.half
  frontier := FinEqW.frontier
  flag := FinEqW.flag
  roles_nodup := by decide
  time _ _ _ := 5
  exec {w} x {N f c a b} _ _ _ _ hf _ ha hb hfit := by
    obtain ⟨-, hav⟩ := ha
    obtain ⟨-, hbv⟩ := hb
    have h0 : Fits w 0 := hfit.of_le (by omega)
    have h1 : Fits w 1 := hfit.of_le (by omega)
    unfold CitedRun FinEqW.program
    by_cases hab : a = b
    · subst hab
      wram_exec [hav, hbv]
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl, ?_⟩
      · wram_simp
        simp [KL90.eqRel]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp
    · have hne : ¬((a : ℕ) = b) := fun h => hab (Fin.ext h)
      wram_exec [hav, hbv, hne]
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl, ?_⟩
      · wram_simp
        simp [KL90.eqRel, hab]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

namespace LabEqW

/-- Input: the labels (`FunAt`). -/
abbrev pc : Fin 11 := 0
/-- Input: the first point. -/
abbrev pa : Fin 11 := 1
/-- Input: the second point. -/
abbrev pb : Fin 11 := 2
/-- The degree (unused). -/
abbrev nn : Fin 11 := 3
/-- `radix w` (unused). -/
abbrev beta : Fin 11 := 4
/-- `w / 2` (unused). -/
abbrev half : Fin 11 := 5
/-- The frontier (unchanged). -/
abbrev frontier : Fin 11 := 6
/-- Output: the flag. -/
abbrev flag : Fin 11 := 7
/-- The label of the first point. -/
abbrev t : Fin 11 := 8
/-- The label of the second point. -/
abbrev u : Fin 11 := 9
/-- Constant one. -/
abbrev one : Fin 11 := 10

/-- Compare the labels of the two points. -/
def program : Code .standard 11 := ram[
  one ← #1; t ← *pa; t ← pc + t; t ← t + one; t ← *t; u ← *pb; u ← pc + u; u ← u + one; u ← *u;
  if t = u then [ flag ← #1 ] else [ flag ← #0 ] ]

end LabEqW

/-- **Same class of labels** (`KL90.labRel lab`) as an `EqvCode`, the labels as context. -/
def labEqCode : EqvCode finRep funRep (fun lab => KL90.labRel lab) where
  r := 11
  code := LabEqW.program
  pc := LabEqW.pc
  pa := LabEqW.pa
  pb := LabEqW.pb
  nn := LabEqW.nn
  beta := LabEqW.beta
  half := LabEqW.half
  frontier := LabEqW.frontier
  flag := LabEqW.flag
  roles_nodup := by decide
  time _ _ _ := 12
  exec {w} x {N f lab a b} _ _ _ _ hf hc ha hb hfit := by
    obtain ⟨-, hav⟩ := ha
    obtain ⟨-, hbv⟩ := hb
    obtain ⟨hcf, -, hcl⟩ := hc
    have haN := a.2
    have hbN := b.2
    have hra : x.mem (x.regs LabEqW.pc + ↑a + 1) = ↑(lab a) := by
      rw [show x.regs LabEqW.pc + ↑a + 1 = x.regs LabEqW.pc + 1 + ↑a by omega]; exact hcl a
    have hrb : x.mem (x.regs LabEqW.pc + ↑b + 1) = ↑(lab b) := by
      rw [show x.regs LabEqW.pc + ↑b + 1 = x.regs LabEqW.pc + 1 + ↑b by omega]; exact hcl b
    have h0 : Fits w 0 := hfit.of_le (by omega)
    have h1 : Fits w 1 := hfit.of_le (by omega)
    have h2 : Fits w (x.regs LabEqW.pc + ↑a) := hfit.of_le (by omega)
    have h3 : Fits w (x.regs LabEqW.pc + ↑a + 1) := hfit.of_le (by omega)
    have h4 : Fits w (x.regs LabEqW.pc + ↑b) := hfit.of_le (by omega)
    have h5 : Fits w (x.regs LabEqW.pc + ↑b + 1) := hfit.of_le (by omega)
    unfold CitedRun LabEqW.program
    by_cases hab : lab a = lab b
    · have he : ((lab a : ℕ) = lab b) := congrArg Fin.val hab
      wram_exec [hav, hbv, hra, hrb, he]
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl, ?_⟩
      · wram_simp
        simp [KL90.labRel, hab]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp
    · have hne : ¬((lab a : ℕ) = lab b) := fun h => hab (Fin.ext h)
      wram_exec [hav, hbv, hra, hrb, hne]
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl, ?_⟩
      · wram_simp
        simp [KL90.labRel, hab]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-! ### Permutations: left multiplication and equality -/

namespace ElemActW

/-- The registers of `PermMul`: register `j` is register `j`. -/
def fb (j : Fin 12) : Fin 15 := Fin.castAdd 3 j

theorem fb_injective : fb.Injective := Fin.castAdd_injective 12 3

theorem fb_ne (j : Fin 12) (r : Fin 15) (hr : 12 ≤ r.val) : fb j ≠ r := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb, Fin.val_castAdd] at h₁
  omega

end ElemActW

/-- **Left multiplication** (`g * h`, by `PermMul`) as an `ActCode`. -/
def elemActCode : ActCode permRep (fun g h => g * h) where
  r := 15
  code := PermMul.program.rename ElemActW.fb
  pg := ElemActW.fb PermMul.pa
  px := ElemActW.fb PermMul.pb
  nn := 12
  beta := 13
  half := 14
  frontier := ElemActW.fb PermMul.frontier
  res := ElemActW.fb PermMul.res
  roles_nodup := by decide
  time N _ := PermMul.time N
  size_act _ _ := rfl
  exec {w} x {N f g p} _ _ _ _ hf hg hp hfit := by
    obtain ⟨y, hy, hres, hout, hfr, hmem, hpa, hpb, hframe⟩ :=
      PermMul.exec_rename ElemActW.fb ElemActW.fb_injective x (σ := g) (τ := p) hf hg hp
        (hfit.of_le (by unfold PermMul.alloc PermMul.time; omega))
    refine ⟨y, hy, ?_, by have := hout.1; omega,
      by unfold PermMul.alloc at hfr; unfold PermMul.time; omega, hmem, fun r hr => ?_⟩
    · show PermAt w y.mem (y.regs (ElemActW.fb PermMul.res)) (g * p)
        (y.regs (ElemActW.fb PermMul.frontier))
      rw [hres]
      exact hout
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hframe _ fun j => ElemActW.fb_ne j _ (by decide)
      · exact hframe _ fun j => ElemActW.fb_ne j _ (by decide)
      · exact hframe _ fun j => ElemActW.fb_ne j _ (by decide)

namespace PermEqCW

/-- The registers of `PermEq`: register `j` is register `j`. -/
def fb (j : Fin 12) : Fin 17 := Fin.castAdd 5 j

theorem fb_injective : fb.Injective := Fin.castAdd_injective 12 5

theorem fb_ne (j : Fin 12) (r : Fin 17) (hr : 12 ≤ r.val) : fb j ≠ r := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb, Fin.val_castAdd] at h₁
  omega

end PermEqCW

/-- **Equality of permutations** (`KL90.eqRel`, by `PermEq`) as an `EqvCode`. -/
def permEqCode : EqvCode permRep unitCtxRep (fun _ => KL90.eqRel) where
  r := 17
  code := PermEq.program.rename PermEqCW.fb
  pc := 12
  pa := PermEqCW.fb PermEq.pa
  pb := PermEqCW.fb PermEq.pb
  nn := 13
  beta := 14
  half := 15
  frontier := 16
  flag := PermEqCW.fb PermEq.flag
  roles_nodup := by decide
  time N _ _ := PermEq.time N
  exec {w} x {N f c a b} _ _ _ _ hf _ ha hb hfit := by
    obtain ⟨y, hy, hflag, hmem, hpa, hpb, hframe⟩ :=
      PermEq.exec_rename PermEqCW.fb PermEqCW.fb_injective x (σ := a) (τ := b) (f := f) ha hb
        (hfit.of_le (by omega))
    have hfr : y.regs (16 : Fin 17) = f := by
      rw [hframe _ fun j => PermEqCW.fb_ne j _ (by decide)]; exact hf
    refine ⟨y, hy, ?_, by rw [hfr], by rw [hfr]; omega, fun a' _ => by rw [hmem],
      fun r hr => ?_⟩
    · show y.regs (PermEqCW.fb PermEq.flag) = (KL90.eqRel a b).toNat
      rw [hflag]
      by_cases hab : a = b
      · rw [ite_eq_left hab]; simp [KL90.eqRel, hab]
      · rw [ite_eq_right hab]; simp [KL90.eqRel, hab]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hframe _ fun j => PermEqCW.fb_ne j _ (by decide)
      · exact hpa
      · exact hpb
      · exact hframe _ fun j => PermEqCW.fb_ne j _ (by decide)
      · exact hframe _ fun j => PermEqCW.fb_ne j _ (by decide)
      · exact hframe _ fun j => PermEqCW.fb_ne j _ (by decide)

/-! ### Pairs of points -/

namespace FinPairActW

/-- Input: the permutation. -/
abbrev pg : Fin 11 := 0
/-- Input: the pair. -/
abbrev px : Fin 11 := 1
/-- The degree (unused). -/
abbrev nn : Fin 11 := 2
/-- `radix w` (unused). -/
abbrev beta : Fin 11 := 3
/-- `w / 2` (unused). -/
abbrev half : Fin 11 := 4
/-- The frontier. -/
abbrev frontier : Fin 11 := 5
/-- Output: the image pair. -/
abbrev res : Fin 11 := 6
/-- The image of the first point. -/
abbrev t : Fin 11 := 7
/-- The image of the second point. -/
abbrev u : Fin 11 := 8
/-- Constant one. -/
abbrev one : Fin 11 := 9
/-- Address scratch. -/
abbrev ad : Fin 11 := 10

/-- The cells `[g a, g b]` at the frontier (all reads before the writes). -/
def program : Code .standard 11 := ram[
  one ← #1; res ← frontier; t ← *px; t ← pg + t; t ← t + one; t ← *t; ad ← px + one; u ← *ad;
  u ← pg + u; u ← u + one; u ← *u; *res ← t; ad ← res + one; *ad ← u; frontier ← ad + one ]

end FinPairActW

/-- **The action on pairs of points** (`(g a, g b)`) as an `ActCode`. -/
def finPairActCode : ActCode finPairRep (fun g x => (g x.1, g x.2)) where
  r := 11
  code := FinPairActW.program
  pg := FinPairActW.pg
  px := FinPairActW.px
  nn := FinPairActW.nn
  beta := FinPairActW.beta
  half := FinPairActW.half
  frontier := FinPairActW.frontier
  res := FinPairActW.res
  roles_nodup := by decide
  time _ _ := 16
  size_act _ _ := rfl
  exec {w} x {N f g p} _ _ _ _ hf hg hp hfit := by
    obtain ⟨hpf, hp1, hp2⟩ := hp
    have hpN1 := p.1.2
    have hpN2 := p.2.2
    have hgf := hg.1
    have hr1 : x.mem (x.regs FinPairActW.pg + ↑p.1 + 1) = ↑(g p.1) := by
      rw [show x.regs FinPairActW.pg + ↑p.1 + 1 = x.regs FinPairActW.pg + 1 + ↑p.1 by omega]
      exact hg.2.2 p.1
    have hr2 : x.mem (x.regs FinPairActW.pg + ↑p.2 + 1) = ↑(g p.2) := by
      rw [show x.regs FinPairActW.pg + ↑p.2 + 1 = x.regs FinPairActW.pg + 1 + ↑p.2 by omega]
      exact hg.2.2 p.2
    have h1 : Fits w 1 := hfit.of_le (by omega)
    have h2 : Fits w (x.regs FinPairActW.pg + ↑p.1) := hfit.of_le (by omega)
    have h3 : Fits w (x.regs FinPairActW.pg + ↑p.1 + 1) := hfit.of_le (by omega)
    have h4 : Fits w (x.regs FinPairActW.pg + ↑p.2) := hfit.of_le (by omega)
    have h5 : Fits w (x.regs FinPairActW.pg + ↑p.2 + 1) := hfit.of_le (by omega)
    have h6 : Fits w (x.regs FinPairActW.px + 1) := hfit.of_le (by omega)
    have h7 : Fits w (f + 1) := hfit.of_le (by omega)
    have h8 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
    unfold CitedRun FinPairActW.program
    wram_exec [hf, hp1, hp2, hr1, hr2]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun a ha => ?_, ?_⟩
    · wram_simp; omega
    · wram_simp
    · wram_simp
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> wram_simp

namespace FinPairEqW

/-- Input: the context (unused). -/
abbrev pc : Fin 14 := 0
/-- Input: the first pair. -/
abbrev pa : Fin 14 := 1
/-- Input: the second pair. -/
abbrev pb : Fin 14 := 2
/-- The degree (unused). -/
abbrev nn : Fin 14 := 3
/-- `radix w` (unused). -/
abbrev beta : Fin 14 := 4
/-- `w / 2` (unused). -/
abbrev half : Fin 14 := 5
/-- The frontier (unchanged). -/
abbrev frontier : Fin 14 := 6
/-- Output: the flag. -/
abbrev flag : Fin 14 := 7
/-- First cell of the first pair. -/
abbrev t : Fin 14 := 8
/-- First cell of the second pair. -/
abbrev u : Fin 14 := 9
/-- Constant one. -/
abbrev one : Fin 14 := 10
/-- Address scratch. -/
abbrev ad : Fin 14 := 11
/-- Second cell of the first pair. -/
abbrev t2 : Fin 14 := 12
/-- Second cell of the second pair. -/
abbrev u2 : Fin 14 := 13

/-- Compare the first cells, then the second cells. -/
def program : Code .standard 14 := ram[
  one ← #1; flag ← #0; t ← *pa; u ← *pb; ad ← pa + one; t2 ← *ad; ad ← pb + one; u2 ← *ad;
  if t = u then [ if t2 = u2 then [ flag ← #1 ] else [ flag ← flag ] ] else [ flag ← flag ] ]

end FinPairEqW

/-- **Equality of pairs** (`KL90.eqRel`) as an `EqvCode`. -/
def finPairEqCode : EqvCode finPairRep unitCtxRep (fun _ => KL90.eqRel) where
  r := 14
  code := FinPairEqW.program
  pc := FinPairEqW.pc
  pa := FinPairEqW.pa
  pb := FinPairEqW.pb
  nn := FinPairEqW.nn
  beta := FinPairEqW.beta
  half := FinPairEqW.half
  frontier := FinPairEqW.frontier
  flag := FinPairEqW.flag
  roles_nodup := by decide
  time _ _ _ := 12
  exec {w} x {N f c a b} _ _ _ _ hf _ ha hb hfit := by
    obtain ⟨haf, ha1, ha2⟩ := ha
    obtain ⟨hbf, hb1, hb2⟩ := hb
    have h0 : Fits w 0 := hfit.of_le (by omega)
    have h1 : Fits w 1 := hfit.of_le (by omega)
    have h2 : Fits w (x.regs FinPairEqW.pa + 1) := hfit.of_le (by omega)
    have h3 : Fits w (x.regs FinPairEqW.pb + 1) := hfit.of_le (by omega)
    have hkeep : ∀ (y : Data 14), (∀ i : Fin 14, i ≠ FinPairEqW.flag → i ≠ FinPairEqW.t →
        i ≠ FinPairEqW.u → i ≠ FinPairEqW.one → i ≠ FinPairEqW.ad → i ≠ FinPairEqW.t2 →
        i ≠ FinPairEqW.u2 → y.regs i = x.regs i) →
        ∀ i ∈ [FinPairEqW.pc, FinPairEqW.pa, FinPairEqW.pb, FinPairEqW.nn, FinPairEqW.beta,
          FinPairEqW.half], y.regs i = x.regs i := by
      intro y hy i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hy _ (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    unfold CitedRun FinPairEqW.program
    by_cases e1 : a.1 = b.1
    · have e1' : ((a.1 : ℕ) = b.1) := congrArg Fin.val e1
      by_cases e2 : a.2 = b.2
      · have e2' : ((a.2 : ℕ) = b.2) := congrArg Fin.val e2
        wram_exec [ha1, hb1, ha2, hb2, e1', e2']
        refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl,
          hkeep _ fun i _ _ _ _ _ _ _ => by wram_simp⟩
        wram_simp
        simp [KL90.eqRel, Prod.ext_iff, e1, e2]
      · have e2' : ¬((a.2 : ℕ) = b.2) := fun h => e2 (Fin.ext h)
        wram_exec [ha1, hb1, ha2, hb2, e1', e2']
        refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl,
          hkeep _ fun i _ _ _ _ _ _ _ => by wram_simp⟩
        wram_simp
        simp [KL90.eqRel, Prod.ext_iff, e2]
    · have e1' : ¬((a.1 : ℕ) = b.1) := fun h => e1 (Fin.ext h)
      wram_exec [ha1, hb1, ha2, hb2, e1']
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun _ _ => rfl,
        hkeep _ fun i _ _ _ _ _ _ _ => by wram_simp⟩
      wram_simp
      simp [KL90.eqRel, Prod.ext_iff, e1]

/-! ### Cosets: the test `a⁻¹ b ∈ ⟨H⟩` -/

namespace CosetEqW

variable {M : ℕ}

/-- Input: the generators of `H` (`PairSetEqvW.pc`). -/
abbrev pc : Fin (44 + M) := ⟨0, by omega⟩
/-- Input: the first coset representative (`PairSetEqvW.pa`). -/
abbrev pa : Fin (44 + M) := ⟨1, by omega⟩
/-- Input: the second coset representative (`PairSetEqvW.pb`). -/
abbrev pb : Fin (44 + M) := ⟨2, by omega⟩
/-- The degree (unused; `PairSetEqvW.nn`). -/
abbrev nn : Fin (44 + M) := ⟨3, by omega⟩
/-- `radix w` (`PairSetEqvW.beta`). -/
abbrev beta : Fin (44 + M) := ⟨4, by omega⟩
/-- `w / 2` (`PairSetEqvW.half`). -/
abbrev half : Fin (44 + M) := ⟨5, by omega⟩
/-- The frontier (restored; `PairSetEqvW.frontier`). -/
abbrev frontier : Fin (44 + M) := ⟨6, by omega⟩
/-- Output: the flag (`PairSetEqvW.flag`). -/
abbrev flag : Fin (44 + M) := ⟨7, by omega⟩
/-- The flag of the membership test (`PairSetEqvW.t`). -/
abbrev t : Fin (44 + M) := ⟨17, by omega⟩
/-- The saved frontier (`PairSetEqvW.F0`). -/
abbrev F0 : Fin (44 + M) := ⟨20, by omega⟩
/-- The first permutation of the test (`PairSetEqvW.u`). -/
abbrev u : Fin (44 + M) := ⟨26, by omega⟩
/-- The second permutation of the test (`PairSetEqvW.v`). -/
abbrev v : Fin (44 + M) := ⟨27, by omega⟩

variable {O : MembershipOracle}

/-- One membership test `a⁻¹ b ∈ ⟨H⟩` (`PairSetEqvW.congrHalf`), the frontier restored. -/
def program (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  F0 ← frontier; u ← pa; v ← pb; ⟪PairSetEqvW.congrHalf C⟫; flag ← t; frontier ← F0 ]

end CosetEqW

/-- **Same left coset of `⟨H⟩`** (`KL90.cosetRel O H`, one membership test) as an `EqvCode`, the
generators of `H` as context, for a membership code `C` of `O`. -/
def cosetEqCode {O : MembershipOracle} (C : MembershipCode O) :
    EqvCode permRep permListRep (fun H => KL90.cosetRel O H) where
  r := 44 + C.r
  code := CosetEqW.program C
  pc := CosetEqW.pc
  pa := CosetEqW.pa
  pb := CosetEqW.pb
  nn := CosetEqW.nn
  beta := CosetEqW.beta
  half := CosetEqW.half
  frontier := CosetEqW.frontier
  flag := CosetEqW.flag
  roles_nodup := by simp [Fin.ext_iff]
  time N cs _ := PairSetEqvW.congrTime C N cs + 6
  exec {w} x {N f H a b} hw hbeta hhalf _ hf hc ha hb hfit := by
    unfold CitedRun CosetEqW.program
    wram_exec [hf]
    refine WP.name fun y₁ hy₁ => ?_
    have hfit' : Fits w (f + 2 * (N + 1) + citedPolyBound C.c (N + H.length)) :=
      hfit.of_le (by
        show _ ≤ f + (PairSetEqvW.congrTime C N H.length + 6)
        unfold PairSetEqvW.congrTime PermInv.time PermMul.time; omega)
    obtain ⟨z, hz, hzt, hzm, hzr⟩ := PairSetEqvW.congrHalf_exec C hw y₁ (N := N) (F₀ := f)
      (gR := H) (σ := a) (τ := b)
      (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp [hbeta])
      (by subst hy₁; wram_simp [hhalf]) (by subst hy₁; wram_simp; exact hc)
      (by subst hy₁; wram_simp; exact ha) (by subst hy₁; wram_simp; exact hb) hfit'
    refine WP.of_execWithin hz ?_
    have hzF : z.regs CosetEqW.F0 = f := by
      rw [hzr CosetEqW.F0 (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]
      subst hy₁; wram_simp [hf]
    have hzt' : z.regs CosetEqW.t = (O.run H (a⁻¹ * b)).isSome.toNat := hzt
    have hsz : permListRep.size H = H.length := rfl
    wram_exec [hzt', hzF]
    refine ⟨by simp only [hsz]; omega, ?_, by wram_simp; omega, by wram_simp [hsz]; omega,
      fun c hc => by wram_simp; rw [hzm c hc]; subst hy₁; rfl, ?_⟩
    · wram_simp
      rfl
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · wram_simp
        rw [hzr _ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]
        subst hy₁; wram_simp

end ShortestVectorLIP.WordRAM.KL90W
