import ShortestVectorLIP.WordRAM.SW19.CoSetKey

/-!
# [SW19, Lemma 15] on the word RAM: the loop bodies on cosets of the first transition of CL_Set (M9, W5)

The bodies of the `MapChainW` loops of the first transition of CL_Set that work on the second coset
`Θτ` of an entry (or on the second coset of the first entry of a bundle). It proves no numbered
statement of [SW19] or of the paper.

* `CoSet.SetListListAt`: a list of CL_Set lists (an array of pointers to `SetListAt`s; the bundles
  and classes).
* `CoSet.BranchesB C`: the branches `branches O Θ B` of the entry `k` (`BranchesW`; `B` at `mE1`).
* `CoSet.RestrKeyB C`: the key `restrKey (ser O) (liftRestr O) B Θ = ser (liftRestr O Θ B).obj`
  (`LiftRestrW`, then `SerW`).
* `CoSet.OrbitB C`: the canonical orbit `minOrbit Θ A` (`MinOrbitW`; `A` at `mE1`).
* `CoSet.GammaB C`: for the bundle `k` (at `mE0`, a `SetListListAt`), `liftRestr O (firstPair b).2 B`.
* `CoSet.FirstOrbitB C`: for the bundle `k`, `minOrbit (firstPair b).2 A`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Lists of CL_Set lists -/

/-- **A list of CL_Set lists** at `q`: the length at `q`, then a pointer to the list `bs[k]`
(`SetListAt`) at `q + 1 + k`. -/
def SetListListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (bs : List (List (LCoset N × LCoset N)))
    (f : ℕ) : Prop :=
  q + 1 + bs.length ≤ f ∧ m q = bs.length ∧ ∀ k (hk : k < bs.length), SetListAt w m (m (q + 1 + k)) bs[k] f

section SetListList

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

theorem SetListListAt.mono_mem {q f : ℕ} {bs : List (List (LCoset N × LCoset N))}
    (h : SetListListAt w m q bs f) (hm : ∀ a < f, m' a = m a) : SetListListAt w m' q bs f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

theorem SetListListAt.mono {q f f' : ℕ} {bs : List (List (LCoset N × LCoset N))}
    (h : SetListListAt w m q bs f) (hf : f ≤ f') : SetListListAt w m q bs f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

end SetListList

namespace KeyBody

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `MinOrbitW.pD` in the bank. -/
abbrev oD : Fin (16 + (16 + bkK C)) := k82 C MinOrbitW.pD
/-- `MinOrbitW.pA` in the bank. -/
abbrev oA : Fin (16 + (16 + bkK C)) := k82 C MinOrbitW.pA
/-- `MinOrbitW.frontier` in the bank. -/
abbrev oFr : Fin (16 + (16 + bkK C)) := k82 C MinOrbitW.frontier
/-- `MinOrbitW.res` in the bank. -/
abbrev oRes : Fin (16 + (16 + bkK C)) := k82 C MinOrbitW.res
/-- `BranchesW.pD` in the bank. -/
abbrev brD : Fin (16 + (16 + bkK C)) := kbr C BranchesW.pD
/-- `BranchesW.pB` in the bank. -/
abbrev brB : Fin (16 + (16 + bkK C)) := kbr C BranchesW.pB
/-- `BranchesW.beta` in the bank. -/
abbrev brBeta : Fin (16 + (16 + bkK C)) := kbr C BranchesW.beta
/-- `BranchesW.half` in the bank. -/
abbrev brHalf : Fin (16 + (16 + bkK C)) := kbr C BranchesW.half
/-- `BranchesW.frontier` in the bank. -/
abbrev brFr : Fin (16 + (16 + bkK C)) := kbr C BranchesW.frontier
/-- `BranchesW.res` in the bank. -/
abbrev brRes : Fin (16 + (16 + bkK C)) := kbr C BranchesW.res
/-- `LiftRestrW.pC` in the bank. -/
abbrev lC : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.pC
/-- `LiftRestrW.pB` in the bank. -/
abbrev lB : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.pB
/-- `LiftRestrW.beta` in the bank. -/
abbrev lBeta : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.beta
/-- `LiftRestrW.half` in the bank. -/
abbrev lHalf : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.half
/-- `LiftRestrW.frontier` in the bank. -/
abbrev lFr : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.frontier
/-- `LiftRestrW.res` in the bank. -/
abbrev lRes : Fin (16 + (16 + bkK C)) := klr C LiftRestrW.res

end Roles

/-- The inputs of `MinOrbitW`, `BranchesW` and `LiftRestrW` in the bank are distinct. -/
theorem roles2 (C : MembershipCode O) :
    (oD (C := C)) ≠ oA ∧ (oD (C := C)) ≠ oFr ∧ (oA (C := C)) ≠ oFr ∧
    (brD (C := C)) ≠ brB ∧ (brD (C := C)) ≠ brBeta ∧ (brD (C := C)) ≠ brHalf ∧
    (brD (C := C)) ≠ brFr ∧ (brB (C := C)) ≠ brBeta ∧ (brB (C := C)) ≠ brHalf ∧
    (brB (C := C)) ≠ brFr ∧ (brBeta (C := C)) ≠ brHalf ∧ (brBeta (C := C)) ≠ brFr ∧
    (brHalf (C := C)) ≠ brFr ∧
    (lC (C := C)) ≠ lB ∧ (lC (C := C)) ≠ lBeta ∧ (lC (C := C)) ≠ lHalf ∧
    (lC (C := C)) ≠ lFr ∧ (lB (C := C)) ≠ lBeta ∧ (lB (C := C)) ≠ lHalf ∧
    (lB (C := C)) ≠ lFr ∧ (lBeta (C := C)) ≠ lHalf ∧ (lBeta (C := C)) ≠ lFr ∧
    (lHalf (C := C)) ≠ lFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [kb] at this

section Codes

variable (C : MembershipCode O)

/-- `MinOrbitW` in the bank. -/
def orbCode : Code .standard (16 + (16 + bkK C)) := MinOrbitW.program.rename (k82 C)
/-- `BranchesW` in the bank. -/
def brCode : Code .standard (16 + (16 + bkK C)) := (BranchesW.program C).rename (kbr C)
/-- `LiftRestrW` in the bank. -/
def lrCode : Code .standard (16 + (16 + bkK C)) := (LiftRestrW.program C).rename (klr C)

end Codes

end KeyBody

open KeyBody MapChainW

/-! ### `OrbitB`: the canonical orbit of an entry -/

namespace OrbitB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The canonical orbit `minOrbit Θ A`** of the entry `k`. -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mK + mK; bS ← mE0 + bS; bS ← bS + bOne; bS ← bS + bOne; bTh ← *bS;
  oD ← bTh; oA ← mE1; oFr ← mFr; ⟪orbCode C⟫; mOut ← oRes; mFr ← oFr ]

/-- The instruction bound (degree `N`, `s` generators of `Θ`). -/
def time (N s : ℕ) : ℕ := MinOrbitW.time N s + 20

/-- The cells allocated. -/
def alloc (N : ℕ) : ℕ := MinOrbitW.alloc N

set_option maxHeartbeats 8000000 in
/-- **The canonical orbit of the entry `k` on the word RAM**, a body of `MapChainW`. -/
theorem exec {w : ℕ} (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {L : List (LCoset N × LCoset N)} {A : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkL : k < L.length)
    (hL : SetListAt w y.mem (y.regs mE0) L F) (hA : VSetAt w y.mem (y.regs mE1) A F)
    (hfit : Fits w (F + alloc N)) :
    ∃ z, ExecWithin w (program C) y z (time N L[k].2.2.length) ∧
      VSetAt w z.mem (z.regs mOut) (minOrbit L[k].2 A) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧ z.regs mFr ≤ F + alloc N ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Lp, hLp⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  have hLf := hL.1
  obtain ⟨-, hΘ⟩ := hL.2.2 k hkL
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Lp + 2 + 2 * k) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hTh' : y.mem (Lp + (k + k) + 1 + 1) = Th := by
    rw [← hTh]; congr 1; omega
  have f1 : Fits w 1 := hfit.of_le (by unfold alloc MinOrbitW.alloc; omega)
  have fa : Fits w (Lp + (k + k) + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, -⟩ := roles2 C
  unfold program
  wram_exec [hk, hLp, hTh', hAp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (MinOrbitW.exec (z₁.comap (k82 C)) (N := N) (D := L[k].2) (A := A) (f := F)
      (by show z₁.regs oFr = F; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs oD) L[k].2 F
          have e : z₁.regs oD = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs oA) A F
          have e : z₁.regs oA = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      (hfit.of_le (by unfold alloc; omega)))
    renamed (kb_injective C _) with u₁ ⟨⟨hres₁, hO₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hO₁' : VSetAt w u₁.mem (u₁.regs oRes) (minOrbit L[k].2 A) (u₁.regs oFr) := hO₁
  have hlo₁' : F ≤ u₁.regs oFr := hlo₁
  have hhi₁' : u₁.regs oFr ≤ F + MinOrbitW.alloc N := hhi₁
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; unfold alloc; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    exact hO₁'
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end OrbitB

/-! ### `BranchesB`: the branches of an entry -/

namespace BranchesB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The branches `branches O Θ B`** of the entry `k`. -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mK + mK; bS ← mE0 + bS; bS ← bS + bOne; bS ← bS + bOne; bTh ← *bS;
  brD ← bTh; brB ← mE1; brBeta ← mBeta; brHalf ← mHalf; brFr ← mFr; ⟪brCode C⟫;
  mOut ← brRes; mFr ← brFr ]

/-- The instruction bound (degree `N`, `s` generators of `Θ`, `ℓ` branches). -/
def time (N s ℓ : ℕ) : ℕ := BranchesW.time C N s ℓ + 20

/-- The number of branches of `Θ` on `B`, the parameter of `BranchesW`. -/
def ell {N : ℕ} (P : LCoset N) (B : Finset (Fin N)) : ℕ :=
  (subsetOrbit P.2 (B.map P.1⁻¹.toEmbedding)).length

set_option maxHeartbeats 8000000 in
/-- **The branches of the entry `k` on the word RAM**, a body of `MapChainW`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {L : List (LCoset N × LCoset N)} {B : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkL : k < L.length)
    (hL : SetListAt w y.mem (y.regs mE0) L F) (hB : VSetAt w y.mem (y.regs mE1) B F)
    (hbeta : y.regs mBeta = radix w) (hhalf : y.regs mHalf = w / 2)
    (hfit : Fits w (F + BranchesW.alloc C N L[k].2.2.length (ell L[k].2 B))) :
    ∃ z, ExecWithin w (program C) y z (time C N L[k].2.2.length (ell L[k].2 B)) ∧
      LCosetListAt w z.mem (z.regs mOut) (branches O L[k].2 B) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧ z.regs mFr ≤ F + BranchesW.alloc C N L[k].2.2.length (ell L[k].2 B) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Lp, hLp⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hBp] at hB
  have hLf := hL.1
  have hBf := hB.1
  obtain ⟨-, hΘ⟩ := hL.2.2 k hkL
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Lp + 2 + 2 * k) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hTh' : y.mem (Lp + (k + k) + 1 + 1) = Th := by
    rw [← hTh]; congr 1; omega
  have f1 : Fits w 1 := (hfit.of_le (show Lp + 1 ≤ _ by omega)).of_le (by omega)
  have fa : Fits w (Lp + (k + k) + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨-, -, -, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, -⟩ := roles2 C
  unfold program
  wram_exec [hk, hLp, hTh', hBp, hF, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (BranchesW.exec C hw (z₁.comap (kbr C)) (N := N) (D := L[k].2) (B := B) (f := F)
      (by show z₁.regs brFr = F; subst hz₁; wram_simp)
      (by show z₁.regs brBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs brHalf = w / 2; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs brD) L[k].2 F
          have e : z₁.regs brD = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs brB) B F
          have e : z₁.regs brB = Bp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hB)
      hfit)
    renamed (kb_injective C _) with u₁ ⟨⟨hres₁, hbs₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hbs₁' : LCosetListAt w u₁.mem (u₁.regs brRes) (branches O L[k].2 B) (u₁.regs brFr) := hbs₁
  have hlo₁' : F ≤ u₁.regs brFr := hlo₁
  have hhi₁' : u₁.regs brFr ≤ F + BranchesW.alloc C N L[k].2.2.length (ell L[k].2 B) := hhi₁
  have ht : BranchesW.time C N L[k].2.2.length
      (subsetOrbit L[k].2.2 (B.map L[k].2.1⁻¹.toEmbedding)).length =
      BranchesW.time C N L[k].2.2.length (ell L[k].2 B) := rfl
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    exact hbs₁'
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end BranchesB

/-! ### `RestrKeyB`: the key of a restriction -/

namespace RestrKeyB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The key `ser (liftRestr O Θ B).obj`** of the entry `k` (`LiftRestrW`, then `SerW`). -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mK + mK; bS ← mE0 + bS; bS ← bS + bOne; bS ← bS + bOne; bTh ← *bS;
  lC ← bTh; lB ← mE1; lBeta ← mBeta; lHalf ← mHalf; lFr ← mFr; ⟪lrCode C⟫; bObj ← lRes;
  mFr ← lFr;
  sPtr ← bObj; sFr ← mFr; sBeta ← mBeta; sHalf ← mHalf; ⟪serCode C⟫; mOut ← sPtr; mFr ← sFr ]

/-- The instruction bound (degree `N`, `s` generators of `Θ`, `n` the size of the restriction). -/
def time (N s n : ℕ) : ℕ := LiftRestrW.time C N s + SerW.time C N n + 30

/-- The cells allocated. -/
def alloc (N s n : ℕ) : ℕ := LiftRestrW.alloc C N s + SerW.alloc C N n

set_option maxHeartbeats 8000000 in
/-- **The key of the restriction of the entry `k` on the word RAM**, a body of `MapChainW`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {L : List (LCoset N × LCoset N)} {B : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkL : k < L.length)
    (hL : SetListAt w y.mem (y.regs mE0) L F) (hB : VSetAt w y.mem (y.regs mE1) B F)
    (hbeta : y.regs mBeta = radix w) (hhalf : y.regs mHalf = w / 2)
    (hfit : Fits w (F + alloc C N L[k].2.2.length (Keys.objSize (liftRestr O L[k].2 B).obj))) :
    ∃ z, ExecWithin w (program C) y z
        (time C N L[k].2.2.length (Keys.objSize (liftRestr O L[k].2 B).obj)) ∧
      WordListAt w z.mem (z.regs mOut) (restrKey (ser O) (liftRestr O) B L[k].2) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧
      z.regs mFr ≤ F + alloc C N L[k].2.2.length (Keys.objSize (liftRestr O L[k].2 B).obj) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Lp, hLp⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hBp] at hB
  have hLf := hL.1
  have hBf := hB.1
  obtain ⟨-, hΘ⟩ := hL.2.2 k hkL
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Lp + 2 + 2 * k) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hTh' : y.mem (Lp + (k + k) + 1 + 1) = Th := by
    rw [← hTh]; congr 1; omega
  obtain ⟨s, hs⟩ : ∃ v, L[k].2.2.length = v := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ v, Keys.objSize (liftRestr O L[k].2 B).obj = v := ⟨_, rfl⟩
  rw [hs, hn] at hfit ⊢
  have hal : alloc C N s n = LiftRestrW.alloc C N s + SerW.alloc C N n := rfl
  have f1 : Fits w 1 := (hfit.of_le (show Lp + 1 ≤ _ by omega)).of_le (by omega)
  have fa : Fits w (Lp + (k + k) + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, d14, d15, d16, d17, d18, d19, d20, d21, d22,
    d23⟩ := roles2 C
  obtain ⟨-, -, -, -, -, -, s1, s2, s3, s4, s5, s6⟩ := roles C
  unfold program
  wram_exec [hk, hLp, hTh', hBp, hF, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (LiftRestrW.exec C hw (z₁.comap (klr C)) (N := N) (C := L[k].2) (B := B) (f := F)
      (by show z₁.regs lFr = F; subst hz₁; wram_simp)
      (by show z₁.regs lBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs lHalf = w / 2; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs lC) L[k].2 F
          have e : z₁.regs lC = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs lB) B F
          have e : z₁.regs lB = Bp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hB)
      (hfit.of_le (by rw [hs]; omega)))
    renamed (kb_injective C _) with u₁ ⟨⟨hres₁, hR₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hR₁' : LCosetAt w u₁.mem (u₁.regs lRes) (liftRestr O L[k].2 B) (u₁.regs lFr) := hR₁
  have hlo₁' : F ≤ u₁.regs lFr := hlo₁
  have hhi₁' : u₁.regs lFr ≤ F + LiftRestrW.alloc C N L[k].2.2.length := hhi₁
  rw [hs] at hhi₁'
  obtain ⟨X, hX⟩ : ∃ v, u₁.regs lRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs lFr = v := ⟨_, rfl⟩
  rw [hX, hF₁] at hR₁'
  rw [hF₁] at hhi₁' hlo₁'
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁beta : u₁.regs mBeta = radix w := by
    rw [k₁ mBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs mHalf = w / 2 := by
    rw [k₁ mHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  wram_exec [hX, hF₁, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SerW.exec C hw (z₂.comap (kser C)) (N := N) (f := F₁)
      (X := (liftRestr O L[k].2 B).obj)
      (by show z₂.regs sFr = F₁; subst hz₂; wram_simp)
      (by show HFObjAt w z₂.mem (z₂.regs sPtr) _ F₁
          rw [em₂]; subst hz₂; wram_simp; exact lcosetAt_iff_hfObjAt.1 hR₁')
      (by show z₂.regs sBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs sHalf = w / 2; subst hz₂; wram_simp)
      (hfit.of_le (by rw [hn]; omega)))
    renamed (kb_injective C _) with u₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => kb_ne C _ l j hj
  have hK₂' : WordListAt w u₂.mem (u₂.regs sPtr) (ser O (liftRestr O L[k].2 B).obj)
      (u₂.regs sFr) := hK₂
  have hlo₂' : F₁ ≤ u₂.regs sFr := hlo₂
  have hhi₂' : u₂.regs sFr ≤ F₁ + SerW.alloc C N (Keys.objSize (liftRestr O L[k].2 B).obj) := hhi₂
  rw [hn] at hhi₂'
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have ht1 : LiftRestrW.time C N L[k].2.2.length = LiftRestrW.time C N s := by rw [hs]
  have ht2 : SerW.time C N (Keys.objSize (liftRestr O L[k].2 B).obj) = SerW.time C N n := by
    rw [hn]
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    exact hK₂'
  · wram_simp
    rw [u₂low c (by omega), u₁low c hc]
  · wram_simp
    rw [k₂ j (by omega)]
    subst hz₂
    wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end RestrKeyB

/-! ### `GammaB`: the lifted restriction of a bundle -/

namespace GammaB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **`liftRestr O (firstPair b).2 B`** for the bundle `k` (at `mE0`, a `SetListListAt`). -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mE0 + mK; bS ← bS + bOne; bS ← *bS; bS ← bS + bOne; bS ← bS + bOne;
  bTh ← *bS;
  lC ← bTh; lB ← mE1; lBeta ← mBeta; lHalf ← mHalf; lFr ← mFr; ⟪lrCode C⟫; mOut ← lRes;
  mFr ← lFr ]

/-- The instruction bound (degree `N`, `s` generators). -/
def time (N s : ℕ) : ℕ := LiftRestrW.time C N s + 20

set_option maxHeartbeats 8000000 in
/-- **The lifted restriction of the bundle `k` on the word RAM**, a body of `MapChainW`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {bs : List (List (LCoset N × LCoset N))} {B : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkb : k < bs.length) (hne : bs[k] ≠ [])
    (hbs : SetListListAt w y.mem (y.regs mE0) bs F) (hB : VSetAt w y.mem (y.regs mE1) B F)
    (hbeta : y.regs mBeta = radix w) (hhalf : y.regs mHalf = w / 2)
    (hfit : Fits w (F + LiftRestrW.alloc C N (firstPair bs[k]).2.2.length)) :
    ∃ z, ExecWithin w (program C) y z (time C N (firstPair bs[k]).2.2.length) ∧
      LCosetAt w z.mem (z.regs mOut) (liftRestr O (firstPair bs[k]).2 B) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧ z.regs mFr ≤ F + LiftRestrW.alloc C N (firstPair bs[k]).2.2.length ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Q, hQ⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hQ] at hbs
  rw [hBp] at hB
  have hQf := hbs.1
  have hBf := hB.1
  obtain ⟨Bk, hBk⟩ : ∃ v, y.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  have hb := hbs.2.2 k hkb
  rw [hBk] at hb
  have hbf := hb.1
  have h0 : 0 < bs[k].length := List.length_pos_of_ne_nil hne
  obtain ⟨-, hΘ⟩ := hb.2.2 0 h0
  have hfp : firstPair bs[k] = bs[k][0] := by
    obtain ⟨p, l, e⟩ := List.exists_cons_of_ne_nil hne
    simp only [firstPair, e, List.headD_cons, List.getElem_cons_zero]
  rw [← hfp] at hΘ
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Bk + 2 + 2 * 0) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hBk' : y.mem (Q + k + 1) = Bk := by rw [← hBk]; congr 1; omega
  have hTh' : y.mem (Bk + 1 + 1) = Th := by rw [← hTh]
  have f1 : Fits w 1 := (hfit.of_le (show Q + 1 ≤ _ by omega)).of_le (by omega)
  have fa : Fits w (Q + k + 1) := hfit.of_le (by omega)
  have fb : Fits w (Bk + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, d14, d15, d16, d17, d18, d19, d20, d21, d22,
    d23⟩ := roles2 C
  unfold program
  wram_exec [hk, hQ, hBk', hTh', hBp, hF, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (LiftRestrW.exec C hw (z₁.comap (klr C)) (N := N) (C := (firstPair bs[k]).2) (B := B)
      (f := F)
      (by show z₁.regs lFr = F; subst hz₁; wram_simp)
      (by show z₁.regs lBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs lHalf = w / 2; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs lC) (firstPair bs[k]).2 F
          have e : z₁.regs lC = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs lB) B F
          have e : z₁.regs lB = Bp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hB)
      hfit)
    renamed (kb_injective C _) with u₁ ⟨⟨hres₁, hR₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hR₁' : LCosetAt w u₁.mem (u₁.regs lRes) (liftRestr O (firstPair bs[k]).2 B)
      (u₁.regs lFr) := hR₁
  have hlo₁' : F ≤ u₁.regs lFr := hlo₁
  have hhi₁' : u₁.regs lFr ≤ F + LiftRestrW.alloc C N (firstPair bs[k]).2.2.length := hhi₁
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    exact hR₁'
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end GammaB

/-! ### `FirstOrbitB`: the canonical orbit of a bundle -/

namespace FirstOrbitB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **`minOrbit (firstPair b).2 A`** for the bundle `k` (at `mE0`, a `SetListListAt`). -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mE0 + mK; bS ← bS + bOne; bS ← *bS; bS ← bS + bOne; bS ← bS + bOne;
  bTh ← *bS; oD ← bTh; oA ← mE1; oFr ← mFr; ⟪orbCode C⟫; mOut ← oRes; mFr ← oFr ]

/-- The instruction bound (degree `N`, `s` generators). -/
def time (N s : ℕ) : ℕ := MinOrbitW.time N s + 20

set_option maxHeartbeats 8000000 in
/-- **The canonical orbit of the bundle `k` on the word RAM**, a body of `MapChainW`. -/
theorem exec {w : ℕ} (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {bs : List (List (LCoset N × LCoset N))} {A : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkb : k < bs.length) (hne : bs[k] ≠ [])
    (hbs : SetListListAt w y.mem (y.regs mE0) bs F) (hA : VSetAt w y.mem (y.regs mE1) A F)
    (hfit : Fits w (F + MinOrbitW.alloc N)) :
    ∃ z, ExecWithin w (program C) y z (time N (firstPair bs[k]).2.2.length) ∧
      VSetAt w z.mem (z.regs mOut) (minOrbit (firstPair bs[k]).2 A) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧ z.regs mFr ≤ F + MinOrbitW.alloc N ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Q, hQ⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hQ] at hbs
  rw [hAp] at hA
  have hQf := hbs.1
  obtain ⟨Bk, hBk⟩ : ∃ v, y.mem (Q + 1 + k) = v := ⟨_, rfl⟩
  have hb := hbs.2.2 k hkb
  rw [hBk] at hb
  have hbf := hb.1
  have h0 : 0 < bs[k].length := List.length_pos_of_ne_nil hne
  obtain ⟨-, hΘ⟩ := hb.2.2 0 h0
  have hfp : firstPair bs[k] = bs[k][0] := by
    obtain ⟨p, l, e⟩ := List.exists_cons_of_ne_nil hne
    simp only [firstPair, e, List.headD_cons, List.getElem_cons_zero]
  rw [← hfp] at hΘ
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Bk + 2 + 2 * 0) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hBk' : y.mem (Q + k + 1) = Bk := by rw [← hBk]; congr 1; omega
  have hTh' : y.mem (Bk + 1 + 1) = Th := by rw [← hTh]
  have f1 : Fits w 1 := hfit.of_le (by unfold MinOrbitW.alloc; omega)
  have fa : Fits w (Q + k + 1) := hfit.of_le (by omega)
  have fb : Fits w (Bk + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, -⟩ := roles2 C
  unfold program
  wram_exec [hk, hQ, hBk', hTh', hAp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (MinOrbitW.exec (z₁.comap (k82 C)) (N := N) (D := (firstPair bs[k]).2) (A := A)
      (f := F)
      (by show z₁.regs oFr = F; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs oD) (firstPair bs[k]).2 F
          have e : z₁.regs oD = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs oA) A F
          have e : z₁.regs oA = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      hfit)
    renamed (kb_injective C _) with u₁ ⟨⟨hres₁, hO₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hO₁' : VSetAt w u₁.mem (u₁.regs oRes) (minOrbit (firstPair bs[k]).2 A) (u₁.regs oFr) := hO₁
  have hlo₁' : F ≤ u₁.regs oFr := hlo₁
  have hhi₁' : u₁.regs oFr ≤ F + MinOrbitW.alloc N := hhi₁
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    exact hO₁'
  · wram_simp
    rw [hmem₁ c hc, em₁]
  · wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end FirstOrbitB

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
