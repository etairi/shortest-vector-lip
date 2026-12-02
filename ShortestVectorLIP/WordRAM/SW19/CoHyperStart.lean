import ShortestVectorLIP.WordRAM.SW19.CoHyperResume

/-!
# [SW19, Lemma 12] on the word RAM: the first transition of CL_Hyper, part 1 (M9, W4)

The code segments of the first transition of CL_Hyper (`hyperStart O`,
`WordRAM/SW19/CoHyper.lean`) common to all cases, the case `K = ∅`, and the transitive case. The
base case `|A| ≤ 1` and the intransitive case are in `CoHyperBase.lean` and
`CoHyperIntrans.lean`. It proves no numbered statement of [SW19] or of the paper.

* `loadCode`: the constants, the request `[3, N, →x, →D]`, the record `x = [→K, →A]`, `|K|`, and
  `|A|` (`HyperSplitW` on `A, A`).
* `emptyCode` (`K = ∅`): the done record `[1, →D]`.
* `orbCode`: `A₁ = minOrbit D A` (`MinOrbitW`), `A₂ = A \ A₁` and the test `A₁ = A`
  (`HyperSplitW` on `A, A₁`: `|A \ A₁| + |A₁ \ A| = 0`).
* `transCode` (`A₁ = A`): `half D A` (`HalfW`), `branches O D (half D A)` (`BranchesW`), the first
  transition of the branch loop with procedure `3` and kind `3` (`BranchStartW`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

/-- The number of branches of the transitive case at `(D, A)` (`length_branches`). -/
def hyperEll {N : ℕ} (D : LCoset N) (A : Finset (Fin N)) : ℕ :=
  (subsetOrbit D.2 ((half D A).map D.1⁻¹.toEmbedding)).length

/-- **The test of transitivity by counts**: `A₁ = A` iff `|A \ A₁| + |A₁ \ A| = 0`. -/
theorem hyper_eq_iff_card_sdiff {N : ℕ} (A A₁ : Finset (Fin N)) :
    A₁ = A ↔ (A \ A₁).card + (A₁ \ A).card = 0 := by
  constructor
  · rintro rfl; simp
  · intro h
    have h₁ : (A \ A₁).card = 0 := by omega
    have h₂ : (A₁ \ A).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h₁ h₂
    exact Finset.Subset.antisymm h₂ h₁

/-- The bank registers of the routines of the first transition are distinct. -/
theorem startRoles (C : MembershipCode O) :
    (xPx (C := C)) ≠ xPy ∧ (xPx (C := C)) ≠ xFr ∧ (xPy (C := C)) ≠ xFr ∧
    (oPd (C := C)) ≠ oPa ∧ (oPd (C := C)) ≠ oFr ∧ (oPa (C := C)) ≠ oFr ∧
    (hPd (C := C)) ≠ hPa ∧ (hPd (C := C)) ≠ hFr ∧ (hPa (C := C)) ≠ hFr ∧
    (bPd (C := C)) ≠ bPb ∧ (bPd (C := C)) ≠ bBeta ∧ (bPd (C := C)) ≠ bHalf ∧
    (bPd (C := C)) ≠ bFr ∧ (bPb (C := C)) ≠ bBeta ∧ (bPb (C := C)) ≠ bHalf ∧
    (bPb (C := C)) ≠ bFr ∧ (bBeta (C := C)) ≠ bHalf ∧ (bBeta (C := C)) ≠ bFr ∧
    (bHalf (C := C)) ≠ bFr ∧
    (sPq (C := C)) ≠ sPbs ∧ (sPq (C := C)) ≠ sDg ∧ (sPq (C := C)) ≠ sFr ∧
    (sPbs (C := C)) ≠ sDg ∧ (sPbs (C := C)) ≠ sFr ∧ (sDg (C := C)) ≠ sFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

section Program

variable (C : MembershipCode O)

/-- `HyperSplitW` in the bank. -/
def splitCode : Code .standard (7 + (41 + bkH C)) := HyperSplitW.program.rename (b24 C)
/-- `MinOrbitW` in the bank. -/
def orbitCode : Code .standard (7 + (41 + bkH C)) := MinOrbitW.program.rename (b82 C)
/-- `HalfW` in the bank. -/
def halfCode : Code .standard (7 + (41 + bkH C)) := HalfW.program.rename (b30 C)
/-- `BranchesW` in the bank. -/
def branchesCode : Code .standard (7 + (41 + bkH C)) := (BranchesW.program C).rename (bbr C)
/-- `BranchStartW` (procedure `3`, kind `3`) in the bank. -/
def bstartCode : Code .standard (7 + (41 + bkH C)) := (BranchStartW.program 3 3).rename (b40 C)

/-- **Reading the request**, `|K|` and `|A|`. -/
def loadCode : Code .standard (7 + (41 + bkH C)) := ram[
  rone ← #1; rzero ← #0; rtwo ← #2; rthree ← #3; rfour ← #4;
  rt ← coPa + rone; rN ← *rt; rt ← rt + rone; rX ← *rt; rt ← rt + rone; rD ← *rt;
  rK ← *rX; rt ← rX + rone; rA ← *rt; rtK ← *rK;
  xPx ← rA; xPy ← rA; xFr ← coFr; ⟪splitCode C⟫; rcnt ← xC1; coFr ← xFr ]

/-- **`K = ∅`**: the answer `Δρ`. -/
def emptyCode : Code .standard (7 + (41 + bkH C)) := ram[
  coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rD; rt ← rt + rone; coFr ← rt ]

/-- **The test of transitivity**: `A₁ = minOrbit D A`, `A₂ = A \ A₁`, `|A \ A₁| + |A₁ \ A|`. -/
def orbCode : Code .standard (7 + (41 + bkH C)) := ram[
  oPd ← rD; oPa ← rA; oFr ← coFr; ⟪orbitCode C⟫; rA1 ← oRes; coFr ← oFr;
  xPx ← rA; xPy ← rA1; xFr ← coFr; ⟪splitCode C⟫; rA2 ← xR2; ru ← xC2; rv ← xC3; ru ← ru + rv;
  coFr ← xFr ]

/-- **The transitive case**: the canonical half, the branches, the first branch. -/
def transCode : Code .standard (7 + (41 + bkH C)) := ram[
  hPd ← rD; hPa ← rA; hFr ← coFr; ⟪halfCode C⟫; rH ← hRes; coFr ← hFr;
  bPd ← rD; bPb ← rH; bBeta ← coBeta; bHalf ← coHalf; bFr ← coFr; ⟪branchesCode C⟫;
  rB ← bRs; coFr ← bFr;
  sPq ← coPa; sPbs ← rB; sDg ← rN; sFr ← coFr; ⟪bstartCode C⟫; coRes ← sRes; coFr ← sFr ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of `loadCode`. -/
def loadTime (N : ℕ) : ℕ := HyperSplitW.time N + 30
/-- The cells of `loadCode`. -/
def loadAlloc (N : ℕ) : ℕ := HyperSplitW.alloc N
/-- The instruction bound of `emptyCode`. -/
def emptyTime : ℕ := 10
/-- The cells of `emptyCode`. -/
def emptyAlloc : ℕ := 2
/-- The instruction bound of `orbCode`. -/
def orbTime (N s : ℕ) : ℕ := MinOrbitW.time N s + HyperSplitW.time N + 20
/-- The cells of `orbCode`. -/
def orbAlloc (N : ℕ) : ℕ := MinOrbitW.alloc N + HyperSplitW.alloc N
/-- The instruction bound of `transCode`. -/
def transTime (N s ℓ : ℕ) : ℕ :=
  HalfW.time N + BranchesW.time C N s ℓ + BranchStartW.time N + 20
/-- The cells of `transCode`. -/
def transAlloc (N s ℓ : ℕ) : ℕ :=
  HalfW.alloc N + BranchesW.alloc C N s ℓ + BranchStartW.alloc N

end Costs

/-! ### The segments -/

section Segments

variable (C : MembershipCode O)

set_option maxHeartbeats 8000000 in
/-- **Reading the request**, `|K|` and `|A|` (`HyperSplitW` on `A, A`). -/
theorem load_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f P N : ℕ} {xi : HyperInst N}
    {D : LCoset N} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hq : CoReqAt w x.mem P (.hyper N xi D) f) (hfit : Fits w (f + loadAlloc N)) :
    ∃ y, ExecWithin w (loadCode C) x y (loadTime N) ∧
      y.regs rone = 1 ∧ y.regs rzero = 0 ∧ y.regs rtwo = 2 ∧ y.regs rthree = 3 ∧
      y.regs rfour = 4 ∧ y.regs rN = N ∧ y.regs rtK = xi.K.length ∧ y.regs rcnt = xi.A.card ∧
      CoReqAt w y.mem P (.hyper N xi D) (y.regs coFr) ∧
      HyperInstAt w y.mem (y.regs rX) xi (y.regs coFr) ∧
      HyperListAt w y.mem (y.regs rK) xi.K (y.regs coFr) ∧
      VSetAt w y.mem (y.regs rA) xi.A (y.regs coFr) ∧
      LCosetAt w y.mem (y.regs rD) D (y.regs coFr) ∧
      y.regs coFr = f + loadAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → y.regs j = x.regs j := by
  have hq₀ := hq
  obtain ⟨hPf, -, hN, hX, hD⟩ := hq₀
  obtain ⟨Px, hPx⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  have hX' : HyperInstAt w x.mem Px xi f := by rw [← hPx]; exact hX
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  have hN' : x.mem (P + 1) = N := hN
  obtain ⟨hPxf, hK, hA⟩ := hX'
  obtain ⟨Pk, hPk⟩ : ∃ v, x.mem Px = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.mem (Px + 1) = v := ⟨_, rfl⟩
  rw [hPk] at hK
  rw [hPa] at hA
  have hKlen := hK.2.1
  have hal : loadAlloc N = HyperSplitW.alloc N := rfl
  have htm : loadTime N = HyperSplitW.time N + 30 := rfl
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  have fX : Fits w (Px + 1) := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by unfold HyperSplitW.alloc at hal; omega)
  obtain ⟨dx1, dx2, dx3, -⟩ := startRoles C
  unfold loadCode
  wram_exec [hP, hN', hPx, hPd, hPk, hPa, hKlen, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HyperSplitW.exec (z₁.comap (b24 C)) (N := N) (f := f) (X := xi.A) (Y := xi.A)
      (by show z₁.regs xFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs xPx) xi.A f; rw [em₁]; subst hz₁; wram_simp; exact hA)
      (by show VSetAt w z₁.mem (z₁.regs xPy) xi.A f; rw [em₁]; subst hz₁; wram_simp; exact hA)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨-, -, -, -, hc₁, -, -, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hc₁' : u₁.regs xC1 = (xi.A ∩ xi.A).card := hc₁
  rw [Finset.inter_self] at hc₁'
  have hfr₁' : u₁.regs xFr = f + HyperSplitW.alloc N := hfr₁
  have hFa : u₁.regs (abank C (le_24 C) HyperSplitW.frontier) = f + HyperSplitW.alloc N := hfr₁
  have hCa : u₁.regs (abank C (le_24 C) HyperSplitW.c1) = xi.A.card := hc₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have k₁' : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → j ≠ rcnt → j ≠ coFr →
      u₁.regs j = z₁.regs j := fun j hj _ _ => k₁ j hj
  wram_exec [hc₁', hfr₁', hFa, hCa]
  have hmo : ∀ c < f, ∀ m' : ℕ → ℕ, m' = u₁.mem → m' c = x.mem c := by
    intro c hc m' hm'; rw [hm', u₁low c hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_, ?_, ?_, ?_, by wram_simp; rfl,
    fun c hc => by wram_simp; rw [u₁low c hc], fun j hj h₁ => ?_⟩
  · wram_simp; rw [k₁ rone (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rzero (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rtwo (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rthree (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rfour (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rN (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rtK (by simp)]; subst hz₁; wram_simp
  · wram_simp
    exact (hq.mono_mem u₁low).mono (by omega)
  · wram_simp
    rw [k₁ rX (by simp)]
    have e : z₁.regs rX = Px := by subst hz₁; wram_simp
    rw [e]
    exact (HyperInstAt.mono_mem ⟨hPxf, by rw [hPk]; exact hK, by rw [hPa]; exact hA⟩ u₁low).mono
      (by omega)
  · wram_simp
    rw [k₁ rK (by simp)]
    have e : z₁.regs rK = Pk := by subst hz₁; wram_simp
    rw [e]
    exact (hK.mono_mem u₁low).mono (by omega)
  · wram_simp
    rw [k₁ rA (by simp)]
    have e : z₁.regs rA = Pa := by subst hz₁; wram_simp
    rw [e]
    exact (hA.mono_mem u₁low).mono (by omega)
  · wram_simp
    rw [k₁ rD (by simp)]
    have e : z₁.regs rD = Pd := by subst hz₁; wram_simp
    rw [e]
    exact (hD'.mono_mem u₁low).mono (by omega)
  · wram_simp
    rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 2000000 in
/-- **`K = ∅`**: the done record of `Δρ`. -/
theorem empty_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f Pd N : ℕ} {D : LCoset N}
    (hf : x.regs coFr = f) (hone : x.regs rone = 1) (hD : x.regs rD = Pd)
    (hDc : LCosetAt w x.mem Pd D f) (hfit : Fits w (f + emptyAlloc)) :
    ∃ y, ExecWithin w (emptyCode C) x y emptyTime ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (.done ⟨N, D⟩) (y.regs coFr) ∧
      y.regs coFr = f + emptyAlloc ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  have hal : emptyAlloc = 2 := rfl
  have fE : Fits w (f + 2) := hfit.of_le (by omega)
  unfold emptyCode
  wram_exec [hf, hone, hD]
  refine ⟨?_, by wram_simp; rfl, fun c hc => by wram_simp, fun j hj h₁ h₂ => by wram_simp⟩
  refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
  show LCosetAt w _ _ D _
  wram_simp
  exact (hDc.mono_mem fun c hc => by sw19co_upd).mono (by omega)

set_option maxHeartbeats 8000000 in
/-- **The test of transitivity**: `A₁ = minOrbit D A` (`MinOrbitW`), `A₂ = A \ A₁` and
`|A \ A₁| + |A₁ \ A|` (`HyperSplitW`). -/
theorem orb_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f Pa Pd N : ℕ} {A : Finset (Fin N)}
    {D : LCoset N} (hf : x.regs coFr = f) (hA : x.regs rA = Pa) (hD : x.regs rD = Pd)
    (hAv : VSetAt w x.mem Pa A f) (hDc : LCosetAt w x.mem Pd D f)
    (hfit : Fits w (f + orbAlloc N)) :
    ∃ y, ExecWithin w (orbCode C) x y (orbTime N D.2.length) ∧
      VSetAt w y.mem (y.regs rA1) (minOrbit D A) (y.regs coFr) ∧
      VSetAt w y.mem (y.regs rA2) (A \ minOrbit D A) (y.regs coFr) ∧
      (y.regs ru = 0 ↔ minOrbit D A = A) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + orbAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → j ≠ rA1 → j ≠ rA2 → j ≠ ru → j ≠ rv →
        j ≠ coFr → y.regs j = x.regs j := by
  have hal : orbAlloc N = MinOrbitW.alloc N + HyperSplitW.alloc N := rfl
  have hDf := hDc.1
  obtain ⟨dx1, dx2, dx3, do1, do2, do3, -⟩ := startRoles C
  unfold orbCode
  -- `A₁ = minOrbit D A`
  wram_exec [hA, hD, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (MinOrbitW.exec (z₁.comap (b82 C)) (N := N) (D := D) (A := A) (f := f)
      (by show z₁.regs oFr = f; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs oPd) D f; rw [em₁]; subst hz₁; wram_simp; exact hDc)
      (by show VSetAt w z₁.mem (z₁.regs oPa) A f; rw [em₁]; subst hz₁; wram_simp; exact hAv)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hres₁, hO₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hO₁' : VSetAt w u₁.mem (u₁.regs oRes) (minOrbit D A) (u₁.regs oFr) := hO₁
  have hlo₁' : f ≤ u₁.regs oFr := hlo₁
  have hhi₁' : u₁.regs oFr ≤ f + MinOrbitW.alloc N := hhi₁
  obtain ⟨Po, hPo⟩ : ∃ v, u₁.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs oFr = v := ⟨_, rfl⟩
  rw [hPo, hF₁] at hO₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁A : u₁.regs rA = Pa := by rw [k₁ rA (by simp)]; subst hz₁; wram_simp [hA]
  have hA₁ : VSetAt w u₁.mem Pa A F₁ := (hAv.mono_mem u₁low).mono hlo₁'
  -- `A₂` and the counts
  wram_exec [hPo, hF₁, u₁A]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HyperSplitW.exec (z₂.comap (b24 C)) (N := N) (f := F₁) (X := A) (Y := minOrbit D A)
      (by show z₂.regs xFr = F₁; subst hz₂; wram_simp)
      (by show VSetAt w z₂.mem (z₂.regs xPx) A F₁
          have e : z₂.regs xPx = Pa := by subst hz₂; wram_simp
          rw [em₂, e]; exact hA₁)
      (by show VSetAt w z₂.mem (z₂.regs xPy) (minOrbit D A) F₁
          have e : z₂.regs xPy = Po := by subst hz₂; wram_simp
          rw [em₂, e]; exact hO₁')
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨-, hr2₂, -, hdiff₂, -, hc2₂, hc3₂, hfr₂, hmem₂, -, -⟩,
      hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => abank_ne C _ l j hj
  have hr2₂' : u₂.regs xR2 = F₁ + N + 1 := hr2₂
  have hc2₂' : u₂.regs xC2 = (A \ minOrbit D A).card := hc2₂
  have hc3₂' : u₂.regs xC3 = (minOrbit D A \ A).card := hc3₂
  have hfr₂' : u₂.regs xFr = F₁ + HyperSplitW.alloc N := hfr₂
  have hdiff₂' : VSetAt w u₂.mem (F₁ + N + 1) (A \ minOrbit D A) (u₂.regs xFr) := hdiff₂
  rw [hfr₂'] at hdiff₂'
  have hR2a : u₂.regs (abank C (le_24 C) HyperSplitW.res2) = F₁ + N + 1 := hr2₂
  have hC2a : u₂.regs (abank C (le_24 C) HyperSplitW.c2) = (A \ minOrbit D A).card := hc2₂
  have hC3a : u₂.regs (abank C (le_24 C) HyperSplitW.c3) = (minOrbit D A \ A).card := hc3₂
  have hFa : u₂.regs (abank C (le_24 C) HyperSplitW.frontier) = F₁ + HyperSplitW.alloc N := hfr₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂A1 : u₂.regs rA1 = Po := by rw [k₂ rA1 (by simp)]; subst hz₂; wram_simp
  have hO₂ : VSetAt w u₂.mem Po (minOrbit D A) (F₁ + HyperSplitW.alloc N) :=
    (hO₁'.mono_mem u₂low).mono (by omega)
  have hsa : HyperSplitW.alloc N = 2 * N + 2 := rfl
  have fc : Fits w ((A \ minOrbit D A).card + (minOrbit D A \ A).card) := by
    have h1 := Finset.card_le_univ (A \ minOrbit D A)
    have h2 := Finset.card_le_univ (minOrbit D A \ A)
    rw [Fintype.card_fin] at h1 h2
    exact hfit.of_le (by omega)
  wram_exec [hr2₂', hc2₂', hc3₂', hfr₂', hR2a, hC2a, hC3a, hFa]
  refine ⟨by unfold orbTime; omega, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [u₂low c (by omega), u₁low c hc],
    fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp [u₂A1]; exact hO₂
  · wram_simp; exact hdiff₂'
  · wram_simp; exact (hyper_eq_iff_card_sdiff A (minOrbit D A)).symm
  · wram_simp
    rw [k₂ j hj]; subst hz₂; wram_simp
    rw [k₁ j hj]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The transitive case**: `half`, `branches`, and the first transition of the branch loop
(`BranchStartW`, procedure `3`, kind `3`). -/
theorem trans_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f P Pa Pd N : ℕ}
    {xi : HyperInst N} {D : LCoset N} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hA : x.regs rA = Pa) (hD : x.regs rD = Pd) (hN : x.regs rN = N)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hq : CoReqAt w x.mem P (.hyper N xi D) f) (hDc : LCosetAt w x.mem Pd D f)
    (hAv : VSetAt w x.mem Pa xi.A f)
    (hfit : Fits w (f + transAlloc C N D.2.length (hyperEll D xi.A))) :
    ∃ y, ExecWithin w (transCode C) x y (transTime C N D.2.length (hyperEll D xi.A)) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (coMapSt HyperSt.branch (branchStart O (.hyper N xi D) (branches O D (half D xi.A))))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + transAlloc C N D.2.length (hyperEll D xi.A) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : transAlloc C N D.2.length (hyperEll D xi.A) = HalfW.alloc N +
      BranchesW.alloc C N D.2.length (hyperEll D xi.A) + BranchStartW.alloc N := rfl
  have hHA : HalfW.alloc N = 2 * N + 2 := rfl
  have hSA : BranchStartW.alloc N = N + 21 := rfl
  have hba : BranchesW.alloc C N D.2.length
      (subsetOrbit D.2 ((half D xi.A).map D.1⁻¹.toEmbedding)).length =
      BranchesW.alloc C N D.2.length (hyperEll D xi.A) := rfl
  have hbt : BranchesW.time C N D.2.length
      (subsetOrbit D.2 ((half D xi.A).map D.1⁻¹.toEmbedding)).length =
      BranchesW.time C N D.2.length (hyperEll D xi.A) := rfl
  have hst : BranchStartW.time (Req.deg (.hyper N xi D)) = BranchStartW.time N := rfl
  have hsa : BranchStartW.alloc (Req.deg (.hyper N xi D)) = BranchStartW.alloc N := rfl
  have hPf := hq.lt
  obtain ⟨-, -, -, -, -, -, dh1, dh2, dh3, db1, db2, db3, db4, db5, db6, db7, db8, db9, db10,
    ds1, ds2, ds3, ds4, ds5, ds6⟩ := startRoles C
  unfold transCode
  -- the canonical half
  wram_exec [hD, hA, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HalfW.exec (z₁.comap (b30 C)) (N := N) (D := D) (A := xi.A) (f := f)
      (by show z₁.regs hFr = f; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs hPd) D f; rw [em₁]; subst hz₁; wram_simp; exact hDc)
      (by show VSetAt w z₁.mem (z₁.regs hPa) xi.A f; rw [em₁]; subst hz₁; wram_simp; exact hAv)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨-, hH₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hH₁' : VSetAt w u₁.mem (u₁.regs hRes) (half D xi.A) (u₁.regs hFr) := hH₁
  have hfr₁' : u₁.regs hFr = f + HalfW.alloc N := hfr₁
  obtain ⟨H, hH⟩ : ∃ v, u₁.regs hRes = v := ⟨_, rfl⟩
  rw [hH, hfr₁'] at hH₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁D : u₁.regs rD = Pd := by rw [k₁ rD (by simp)]; subst hz₁; wram_simp [hD]
  have u₁beta : u₁.regs coBeta = radix w := by
    rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs coHalf = w / 2 := by
    rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁P : u₁.regs coPa = P := by rw [k₁ coPa (by simp)]; subst hz₁; wram_simp [hP]
  have u₁N : u₁.regs rN = N := by rw [k₁ rN (by simp)]; subst hz₁; wram_simp [hN]
  -- the branches
  wram_exec [hH, hfr₁', u₁D, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (BranchesW.exec C hw (z₂.comap (bbr C)) (N := N) (D := D)
      (B := half D xi.A) (f := f + HalfW.alloc N)
      (by show z₂.regs bFr = _; subst hz₂; wram_simp)
      (by show z₂.regs bBeta = _; subst hz₂; wram_simp)
      (by show z₂.regs bHalf = _; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs bPd) D _
          have e : z₂.regs bPd = Pd := by subst hz₂; wram_simp
          rw [em₂, e]
          exact (hDc.mono_mem u₁low).mono (by omega))
      (by show VSetAt w z₂.mem (z₂.regs bPb) (half D xi.A) _
          have e : z₂.regs bPb = H := by subst hz₂; wram_simp
          rw [em₂, e]; exact hH₁')
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨-, hbs₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => abank_ne C _ l j hj
  have hbs₂' : LCosetListAt w u₂.mem (u₂.regs bRs) (branches O D (half D xi.A))
      (u₂.regs bFr) := hbs₂
  have hlo₂' : f + HalfW.alloc N ≤ u₂.regs bFr := hlo₂
  have hhi₂' : u₂.regs bFr ≤ f + HalfW.alloc N +
      BranchesW.alloc C N D.2.length (hyperEll D xi.A) := hhi₂
  obtain ⟨Bp, hBp⟩ : ∃ v, u₂.regs bRs = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs bFr = v := ⟨_, rfl⟩
  rw [hBp, hF₂] at hbs₂'
  rw [hF₂] at hlo₂' hhi₂'
  have u₂low : ∀ c < f + HalfW.alloc N, u₂.mem c = u₁.mem c := fun c hc => by
    rw [hmem₂ c hc, em₂]
  have u₂P : u₂.regs coPa = P := by rw [k₂ coPa (by simp)]; subst hz₂; wram_simp [u₁P]
  have u₂N : u₂.regs rN = N := by rw [k₂ rN (by simp)]; subst hz₂; wram_simp [u₁N]
  -- the first branch
  wram_exec [hBp, hF₂, u₂P, u₂N]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  have hreq₃ : CoReqAt w z₃.mem P (.hyper N xi D) F₂ := by
    rw [em₃]
    exact (hq.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono (by omega)
  have f3 : Fits w 3 := hfit.of_le (by omega)
  wram_call (BranchStartW.exec (O := O) 3 3 (z₃.comap (b40 C)) (f := F₂) (r := .hyper N xi D)
      (bs := branches O D (half D xi.A))
      (by show z₃.regs sFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs sDg = N; subst hz₃; wram_simp)
      (by show CoReqAt w z₃.mem (z₃.regs sPq) (.hyper N xi D) F₂
          have e : z₃.regs sPq = P := by subst hz₃; wram_simp
          rw [e]; exact hreq₃)
      (by show LCosetListAt w z₃.mem (z₃.regs sPbs) (branches O D (half D xi.A)) F₂
          have e : z₃.regs sPbs = Bp := by subst hz₃; wram_simp
          rw [em₃, e]; exact hbs₂')
      f3 f3 (hfit.of_le (show F₂ + BranchStartW.alloc N ≤ _ by omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hY₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => abank_ne C _ l j hj
  have hY₃' : GYieldAt coRep (branchRep O 3 3) w u₃.mem (u₃.regs sRes)
      (branchStart O (.hyper N xi D) (branches O D (half D xi.A))) (u₃.regs sFr) := hY₃
  have hlo₃' : F₂ ≤ u₃.regs sFr := hlo₃
  have hhi₃' : u₃.regs sFr ≤ F₂ + BranchStartW.alloc N := hhi₃
  have hY₄ := gYieldAt_coMapSt (g := HyperSt.branch) (S' := hyperStateAt O) (fun hs => hs)
    (gYieldAt_branchStart_rank (i := 3) rfl hY₃')
  wram_exec
  refine ⟨by unfold transTime; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₄
  · wram_simp; rw [hmem₃ c (by omega), em₃, u₂low c (by omega), u₁low c hc]
  · wram_simp
    rw [k₃ j (by omega)]; subst hz₃; wram_simp
    rw [k₂ j (by omega)]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁; wram_simp

end Segments

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
