import ShortestVectorLIP.WordRAM.SW19.CoSetTrans

/-!
# [SW19, Lemma 15] on the word RAM: the first request of the transitive case of CL_Set (M9, W5)

`CoSet.TransStartW` (40 registers; `MergeNilW` in the bank `20 + j`) writes the outcome record of
`collectStep (ys.map (setMk N · D)) (.trans N x D ys) (setTransFin O x D) 0 []`, the end of the first
transition of CL_Set in the transitive case (`setCoStart`), once the class instances `ys` are stored:
for `ys = []` the answer `merge O [] = (1, [])` (`MergeNilW`); otherwise the request
`[4, N, →ys[0], →Δρ]` (cells `0, 1, 3` copied from the request record), the frame
`[4, 3, →r, →ys, 0, 0, 0, 0]` of `trans N x D ys 0 []` and the call record. It mirrors `BranchStartW`
(`WordRAM/SW19/CoApiBranch.lean`). `time N = MergeNilW.time N + 60`, `alloc N = N + 21`. It proves no
numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

namespace TransStartW

/-- Input: the request record (kept). -/
abbrev pq : Fin 40 := 0
/-- Input: the class instances (kept). -/
abbrev pys : Fin 40 := 1
/-- Input: the degree `N` (kept). -/
abbrev dg : Fin 40 := 2
/-- The frontier. -/
abbrev frontier : Fin 40 := 3
/-- Output: the outcome record. -/
abbrev res : Fin 40 := 4
/-- The number of classes. -/
abbrev len : Fin 40 := 5
/-- Constant zero. -/
abbrev zero : Fin 40 := 6
/-- Constant one. -/
abbrev one : Fin 40 := 7
/-- The first class instance. -/
abbrev c0 : Fin 40 := 8
/-- The request record. -/
abbrev rq : Fin 40 := 9
/-- The frame. -/
abbrev fr : Fin 40 := 10
/-- Address scratch. -/
abbrev t : Fin 40 := 11
/-- Value scratch. -/
abbrev u : Fin 40 := 12
/-- Address scratch. -/
abbrev s : Fin 40 := 13
/-- The procedure. -/
abbrev ctg : Fin 40 := 14
/-- The kind of the state. -/
abbrev ckd : Fin 40 := 15
/-- The node of `(1, [])`. -/
abbrev node : Fin 40 := 16

/-- The bank of `MergeNilW`: register `j` is register `20 + j`. -/
def ebank (j : Fin 20) : Fin 40 := ⟨20 + j.val, by have := j.2; omega⟩

/-- Bank register `MergeNilW.nn`. -/
abbrev eN : Fin 40 := ebank MergeNilW.nn
/-- Bank register `MergeNilW.frontier`. -/
abbrev eFr : Fin 40 := ebank MergeNilW.frontier
/-- Bank register `MergeNilW.res`. -/
abbrev eRes : Fin 40 := ebank MergeNilW.res

/-- `MergeNilW` in its bank. -/
def nilCode : Code .standard 40 := MergeNilW.program.rename ebank

theorem ebank_injective : ebank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [ebank] at this
  exact Fin.ext (by omega)

theorem ebank_ne (j : Fin 20) (i : Fin 40) (hi : i.val < 20) : ebank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [ebank] at this
  omega

/-- **The first request of the transitive case.** -/
def program : Code .standard 40 := ram[
  zero ← #0; one ← #1; len ← *pys;
  if len = zero then [
    eN ← dg; eFr ← frontier; ⟪nilCode⟫; node ← eRes; frontier ← eFr;
    res ← frontier; *res ← one; t ← res + one; *t ← node; t ← t + one; frontier ← t ]
  else [
    t ← pys + one; c0 ← *t;
    rq ← frontier; u ← *pq; *rq ← u;
    t ← rq + one; s ← pq + one; u ← *s; *t ← u;
    t ← t + one; *t ← c0;
    t ← t + one; s ← s + one; s ← s + one; u ← *s; *t ← u;
    fr ← t + one; ctg ← #4; *fr ← ctg;
    t ← fr + one; ckd ← #3; *t ← ckd;
    t ← t + one; *t ← pq;
    t ← t + one; *t ← pys;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    t ← t + one; *t ← zero;
    res ← t + one; *res ← zero;
    t ← res + one; *t ← rq;
    t ← t + one; *t ← fr;
    t ← t + one; frontier ← t ] ]

/-- The instruction bound for the degree `N`. -/
def time (N : ℕ) : ℕ := MergeNilW.time N + 60

/-- The cells used above the frontier for the degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 21

theorem time_mono {N N' : ℕ} (h : N ≤ N') : time N ≤ time N' := by
  unfold time MergeNilW.time PermOne.time
  omega

theorem alloc_mono {N N' : ℕ} (h : N ≤ N') : alloc N ≤ alloc N' := by
  unfold alloc
  omega

variable {O : MembershipOracle}

set_option maxHeartbeats 4000000 in
/-- **The first request of the transitive case on the word RAM.** With the request
`r = .set N x D` at `pq` (`CoReqAt`), the class instances `ys` at `pys` (`SetInstListAt`) and `N` in
`dg`, all below the frontier `f`, and `f + alloc N` fitting a word, the program writes the outcome
record of `collectStep (ys.map (setMk N · D)) (.trans N x D ys) (setTransFin O x D) 0 []` at the
address in `res`, within `time N` instructions; the frontier ends in `[f, f + alloc N]`, memory below
`f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 40) {f N : ℕ} {xs : SetInst N} {D : LCoset N}
    {ys : List (SetInst N)} (hf : x.regs frontier = f) (hdg : x.regs dg = N)
    (hq : CoReqAt w x.mem (x.regs pq) (.set N xs D) f)
    (hys : SetInstListAt w x.mem (x.regs pys) ys f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res)
        (collectStep (ys.map fun y => setMk N y D) (.trans N xs D ys) (setTransFin O xs D) 0 [])
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq ∧ y.regs pys = x.regs pys ∧ y.regs dg = x.regs dg := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ p, x.regs pys = p := ⟨_, rfl⟩
  rw [hP] at hq
  rw [hB] at hys
  have hPf := hq.lt
  have hBf := hys.1
  have hlen := hys.2.1
  have hal : alloc N = N + 21 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fB : Fits w (B + 1) := hfit.of_le (by omega)
  have fP : Fits w (P + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  cases ys with
  | nil =>
    have hlen0 : x.mem B = 0 := hlen
    have hcs : collectStep (([] : List (SetInst N)).map fun y => setMk N y D) (.trans N xs D [])
        (setTransFin O xs D) 0 [] = .done ⟨N, ((1, []) : LCoset N)⟩ := rfl
    rw [hcs]
    wram_exec [hB, hlen0, hdg, hf]
    refine WP.name fun z₁ hz₁ => ?_
    wram_call (MergeNilW.exec (z₁.comap ebank) (N := N) (f := f)
        (by show z₁.regs eFr = f; subst hz₁; wram_simp [hf])
        (by show z₁.regs eN = N; subst hz₁; wram_simp [hdg])
        (hfit.of_le (by unfold MergeNilW.alloc; omega)))
      renamed ebank_injective with u₁ ⟨⟨hres₁, hout₁, hfr₁, hmem₁, -⟩, hframe₁⟩
    have k₁ : ∀ i : Fin 40, i.val < 20 → u₁.regs i = z₁.regs i :=
      fun i hi => hframe₁ i fun j => ebank_ne j i hi
    have u₁pq : u₁.regs pq = P := by rw [k₁ pq (by decide)]; subst hz₁; wram_simp [hP]
    have u₁pys : u₁.regs pys = B := by rw [k₁ pys (by decide)]; subst hz₁; wram_simp [hB]
    have u₁dg : u₁.regs dg = N := by rw [k₁ dg (by decide)]; subst hz₁; wram_simp [hdg]
    have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
    have hout₁' : LCosetAt w u₁.mem (u₁.regs eRes) ((1, []) : LCoset N) (u₁.regs eFr) := hout₁
    have hfr₁' : u₁.regs eFr = f + MergeNilW.alloc N := hfr₁
    have hres₁' : f ≤ u₁.regs eRes := hres₁
    have hres₁'' : u₁.regs eRes < u₁.regs eFr := by have := hout₁'.1; omega
    have hNA : MergeNilW.alloc N = N + 5 := rfl
    have f2 : Fits w (f + MergeNilW.alloc N + 1) := hfit.of_le (by omega)
    have f3 : Fits w (f + MergeNilW.alloc N + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hfr₁', u₁one]
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => ?_, by wram_simp [u₁pq]; exact hP.symm, by wram_simp [u₁pys]; exact hB.symm,
      by wram_simp [u₁dg]; exact hdg.symm⟩
    · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
      wram_simp
      show LCosetAt w _ _ ((1, []) : LCoset N) _
      refine (hout₁'.mono_mem fun c hc => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · wram_simp
      rw [hmem₁ c hc]
      subst hz₁
      rfl
  | cons y₀ ys' =>
    have hlenc : x.mem B = ys'.length + 1 := by rw [hlen]; rfl
    have hc0 : SetInstAt w x.mem (x.mem (B + 1)) y₀ f := by
      have := hys.2.2 0 (by simp)
      simpa using this
    obtain ⟨C0, hC0⟩ : ∃ p, x.mem (B + 1) = p := ⟨_, rfl⟩
    rw [hC0] at hc0
    have hQ0 : x.mem P = 4 := hq.tag
    have hQ1 : x.mem (P + 1) = N := hq.size
    have hD : LCosetAt w x.mem (x.mem (P + 3)) D f := hq.coset
    obtain ⟨D1, hD1⟩ : ∃ v, x.mem (P + 1 + 1 + 1) = v := ⟨_, rfl⟩
    rw [show P + 3 = P + 1 + 1 + 1 by omega, hD1] at hD
    have hne : ¬ys'.length + 1 = 0 := by omega
    have fF : Fits w (f + 15) := hfit.of_le (by omega)
    have f4 : Fits w 4 := hfit.of_le (by omega)
    have hcs : collectStep ((y₀ :: ys').map fun y => setMk N y D) (.trans N xs D (y₀ :: ys'))
        (setTransFin O xs D) 0 [] = .call (.set N y₀ D) (.trans N xs D (y₀ :: ys') 0 []) := rfl
    rw [hcs]
    wram_exec [hB, hlenc, hne, hC0, hP, hf, hQ0, hQ1, hD1]
    have hqy : ∀ m' : ℕ → ℕ, (∀ a < f, m' a = x.mem a) →
        CoReqAt w m' P (.set N xs D) (f + 15) := fun m' hm => (hq.mono_mem hm).mono (by omega)
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp, by wram_simp [hP], by wram_simp [hB], by wram_simp⟩
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · -- the request of the first class
      show CoReqAt w _ _ (.set N y₀ D) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show SetInstAt w _ _ y₀ _
        wram_simp
        exact (hc0.mono_mem fun a ha => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact (hD.mono_mem fun a ha => by sw19co_upd).mono (by omega)
    · -- the state `trans N x D ys 0 []`
      show SetStateAt O w _ _ (.trans N xs D (y₀ :: ys') 0 []) _
      refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, ?_, by wram_simp, by simp, rfl,
        fun h => absurd rfl h, trivial, by wram_simp; rfl⟩
      · wram_simp
        exact hqy _ fun a ha => by sw19co_upd
      · wram_simp
        exact (hys.mono_mem fun a ha => by sw19co_upd).mono (by omega)

/-- `TransStartW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 40 → Fin r') (hg : g.Injective) (x : Data r')
    {f N : ℕ} {xs : SetInst N} {D : LCoset N} {ys : List (SetInst N)}
    (hf : x.regs (g frontier) = f) (hdg : x.regs (g dg) = N)
    (hq : CoReqAt w x.mem (x.regs (g pq)) (.set N xs D) f)
    (hys : SetInstListAt w x.mem (x.regs (g pys)) ys f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs (g res))
        (collectStep (ys.map fun y => setMk N y D) (.trans N xs D ys) (setTransFin O xs D) 0 [])
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pys) = x.regs (g pys) ∧ y.regs (g dg) = x.regs (g dg) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (O := O) (x.comap g) hf hdg hq hys hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end TransStartW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
