import ShortestVectorLIP.WordRAM.SW19.CoSetVSet

/-!
# [SW19, Lemma 15] on the word RAM: the keys of the first transition of CL_Set (M9, W5)

The keys by which the first transition of CL_Set (`setCoStart`) orders the entries of `L`:
`smallKey ser A p = ser (vsetObj A^τ)` (case `|A| ≤ 1`) and `ser (tripleObj A C p)` (the canonical
triples `(A^τ, C^τ, Θ^Can)`), for `p = (Δρ, Θτ)`. It proves no numbered statement of [SW19] or of
the paper.

## Level F

The builders write relabeled objects (`HyperRelVSetW`, `HyperRelCosetW` of CL_Hyper,
`WordRAM/SW19/CoHyperObj.lean`), whose serializations are the keys:
* `CoSet.ser_relabelObj_vsetObj`: `ser (relabelObj τ (vsetObj A)) = ser (vsetObj A^τ)` (the same
  vertices in another order; `ser` sorts set entries), so `smallKey ser A p` is the serialization of
  `relabelObj τ (vsetObj A)` (`CoSet.smallKey_eq`);
* `CoSet.tripleRelObj A C p = (relabelObj τ (vsetObj A), relabelObj τ (vsetObj C), Θ^τ)` and
  `CoSet.ser_tripleRelObj`: its serialization is `ser (tripleObj A C p)`.

## The bodies of the key loops (`MapChainW` instances, `16 + (16 + bkK C)` registers)

Common layout (`CoSet.KeyBody`): the registers `0–15` of `MapChainW`, own registers `16–31`, one
shared bank at `32 + j` for `HyperRelVSetW`, `HyperRelCosetW`, `SerW`, `MinOrbitW`, `BranchesW`,
`LiftRestrW`.
* `CoSet.SmallKeyB C`: for the entry `k` of `L` (at `mE0`) and `A` (at `mE1`): `smallKey (ser O) A
  L[k]` (`HyperRelVSetW`, then `SerW`).
* `CoSet.TripleKeyB C`: with `C` at `mE2`: `ser O (tripleObj A C L[k])` (two `HyperRelVSetW`, one
  `HyperRelCosetW`, the tuple node, then `SerW`). This is `TripleObjW` of the design, inlined.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- **A relabeled set of vertices has the serialization of the image** (`ser` sorts the entries of
a set). -/
theorem ser_relabelObj_vsetObj (O : MembershipOracle) (τ : Equiv.Perm (Fin N))
    (A : Finset (Fin N)) :
    ser O (CanonTransporter.relabelObj τ (vsetObj A)) = ser O (vsetObj (A.map τ.toEmbedding)) := by
  rw [ser_eq_iff, relabelObj_vsetObj, vsetObj, CanonTransporter.isoBy_set_iff]
  constructor
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    refine ⟨.vertex (τ v), List.mem_map.2 ⟨τ v, mem_vertexList.2
      (Finset.mem_map_of_mem _ (mem_vertexList.1 hv)), rfl⟩, ?_⟩
    rw [CanonTransporter.isoBy_vertex_iff]
    rfl
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 (mem_vertexList.1 hv)
    refine ⟨.vertex (τ u), List.mem_map.2 ⟨u, mem_vertexList.2 hu, rfl⟩, ?_⟩
    rw [CanonTransporter.isoBy_vertex_iff]
    rfl

/-- **The key of the case `|A| ≤ 1`** is the serialization of `relabelObj τ (vsetObj A)`. -/
theorem smallKey_eq (O : MembershipOracle) (A : Finset (Fin N)) (p : LCoset N × LCoset N) :
    smallKey (ser O) A p = ser O (CanonTransporter.relabelObj p.2.1 (vsetObj A)) := by
  rw [smallKey, ser_relabelObj_vsetObj]

/-- The relabeled canonical triple `(relabelObj τ (vsetObj A), relabelObj τ (vsetObj C), Θ^τ)`
of a pair `p = (Δρ, Θτ)`, as the builder writes it. -/
def tripleRelObj (A C : Finset (Fin N)) (p : LCoset N × LCoset N) : HFObj N :=
  .tuple [CanonTransporter.relabelObj p.2.1 (vsetObj A),
    CanonTransporter.relabelObj p.2.1 (vsetObj C), (hyperRelCoset p.2.1 p.2).obj]

/-- **The relabeled triple has the serialization of the canonical triple.** -/
theorem ser_tripleRelObj (O : MembershipOracle) (A C : Finset (Fin N))
    (p : LCoset N × LCoset N) : ser O (tripleRelObj A C p) = ser O (tripleObj A C p) := by
  rw [tripleRelObj, tripleObj, ser_tuple, ser_tuple, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, ser_relabelObj_vsetObj, ser_relabelObj_vsetObj]
  rfl

end LevelF

/-! ### The common layout of the loop bodies -/

namespace KeyBody

variable {O : MembershipOracle}

/-- The registers of the shared bank of the bodies. -/
abbrev bkK (C : MembershipCode O) : ℕ :=
  (14 + SerTrans.rT C) + (96 + BranchesW.pk C) + (29 + LiftRestrW.bk C) + 82

section Banks

variable (C : MembershipCode O)

/-- The shared bank: register `j` of a routine is register `32 + j`. -/
def kb {kk : ℕ} (hk : kk ≤ bkK C) (j : Fin kk) : Fin (16 + (16 + bkK C)) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem kb_injective {kk : ℕ} (hk : kk ≤ bkK C) : (kb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kb] at this; exact Fin.ext (by omega)

theorem kb_ne {kk : ℕ} (hk : kk ≤ bkK C) (j : Fin kk) (r : Fin (16 + (16 + bkK C)))
    (hr : r.val < 32) : kb C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [kb] at this; omega

theorem le_20 : 20 ≤ bkK C := by unfold bkK; omega
theorem le_36 : 36 ≤ bkK C := by unfold bkK; omega
theorem le_82 : 82 ≤ bkK C := by unfold bkK; omega
theorem le_ser : 14 + SerTrans.rT C ≤ bkK C := by unfold bkK; omega
theorem le_br : 96 + BranchesW.pk C ≤ bkK C := by unfold bkK; omega
theorem le_lr : 29 + LiftRestrW.bk C ≤ bkK C := by unfold bkK; omega

/-- `HyperRelVSetW` in the bank. -/
abbrev k20 : Fin 20 → Fin (16 + (16 + bkK C)) := kb C (le_20 C)
/-- `HyperRelCosetW` in the bank. -/
abbrev k36 : Fin 36 → Fin (16 + (16 + bkK C)) := kb C (le_36 C)
/-- `MinOrbitW` in the bank. -/
abbrev k82 : Fin 82 → Fin (16 + (16 + bkK C)) := kb C (le_82 C)
/-- `SerW` in the bank. -/
abbrev kser : Fin (14 + SerTrans.rT C) → Fin (16 + (16 + bkK C)) := kb C (le_ser C)
/-- `BranchesW` in the bank. -/
abbrev kbr : Fin (96 + BranchesW.pk C) → Fin (16 + (16 + bkK C)) := kb C (le_br C)
/-- `LiftRestrW` in the bank. -/
abbrev klr : Fin (29 + LiftRestrW.bk C) → Fin (16 + (16 + bkK C)) := kb C (le_lr C)

end Banks

section Regs

variable {M : ℕ}

/-- Constant one. -/
abbrev bOne : Fin (16 + (16 + M)) := ⟨16, by omega⟩
/-- Address scratch. -/
abbrev bS : Fin (16 + (16 + M)) := ⟨17, by omega⟩
/-- The coset `Θτ` of the entry. -/
abbrev bTh : Fin (16 + (16 + M)) := ⟨18, by omega⟩
/-- The representative `τ`. -/
abbrev bTau : Fin (16 + (16 + M)) := ⟨19, by omega⟩
/-- The object to serialize. -/
abbrev bObj : Fin (16 + (16 + M)) := ⟨20, by omega⟩
/-- The relabeled first set. -/
abbrev bA : Fin (16 + (16 + M)) := ⟨21, by omega⟩
/-- The relabeled second set. -/
abbrev bC : Fin (16 + (16 + M)) := ⟨22, by omega⟩
/-- The tuple node. -/
abbrev bTup : Fin (16 + (16 + M)) := ⟨23, by omega⟩
/-- Constant two. -/
abbrev bTwo : Fin (16 + (16 + M)) := ⟨24, by omega⟩
/-- Constant three. -/
abbrev bThree : Fin (16 + (16 + M)) := ⟨25, by omega⟩

end Regs

section Roles

variable {C : MembershipCode O}

/-- `HyperRelVSetW.pA` in the bank. -/
abbrev vA : Fin (16 + (16 + bkK C)) := k20 C HyperRelVSetW.pA
/-- `HyperRelVSetW.pp` in the bank. -/
abbrev vP : Fin (16 + (16 + bkK C)) := k20 C HyperRelVSetW.pp
/-- `HyperRelVSetW.frontier` in the bank. -/
abbrev vFr : Fin (16 + (16 + bkK C)) := k20 C HyperRelVSetW.frontier
/-- `HyperRelVSetW.res` in the bank. -/
abbrev vRes : Fin (16 + (16 + bkK C)) := k20 C HyperRelVSetW.res
/-- `HyperRelCosetW.pc` in the bank. -/
abbrev cC : Fin (16 + (16 + bkK C)) := k36 C HyperRelCosetW.pc
/-- `HyperRelCosetW.pp` in the bank. -/
abbrev cP : Fin (16 + (16 + bkK C)) := k36 C HyperRelCosetW.pp
/-- `HyperRelCosetW.frontier` in the bank. -/
abbrev cFr : Fin (16 + (16 + bkK C)) := k36 C HyperRelCosetW.frontier
/-- `HyperRelCosetW.res` in the bank. -/
abbrev cRes : Fin (16 + (16 + bkK C)) := k36 C HyperRelCosetW.res
/-- `SerW`'s pointer in the bank. -/
abbrev sPtr : Fin (16 + (16 + bkK C)) := kser C GMachineDriver.ptr
/-- `SerW`'s frontier in the bank. -/
abbrev sFr : Fin (16 + (16 + bkK C)) := kser C GMachineDriver.frontier
/-- `SerW`'s `radix w` in the bank. -/
abbrev sBeta : Fin (16 + (16 + bkK C)) := kser C (GMachineDriver.bank SerTrans.beta)
/-- `SerW`'s `w / 2` in the bank. -/
abbrev sHalf : Fin (16 + (16 + bkK C)) := kser C (GMachineDriver.bank SerTrans.half)

end Roles

/-- The inputs of `HyperRelVSetW`, `HyperRelCosetW` and `SerW` in the bank are distinct. -/
theorem roles (C : MembershipCode O) :
    (vA (C := C)) ≠ vP ∧ (vA (C := C)) ≠ vFr ∧ (vP (C := C)) ≠ vFr ∧
    (cC (C := C)) ≠ cP ∧ (cC (C := C)) ≠ cFr ∧ (cP (C := C)) ≠ cFr ∧
    (sPtr (C := C)) ≠ sFr ∧ (sPtr (C := C)) ≠ sBeta ∧ (sPtr (C := C)) ≠ sHalf ∧
    (sFr (C := C)) ≠ sBeta ∧ (sFr (C := C)) ≠ sHalf ∧ (sBeta (C := C)) ≠ sHalf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [kb] at this

section Codes

variable (C : MembershipCode O)

/-- `HyperRelVSetW` in the bank. -/
def hrvCode : Code .standard (16 + (16 + bkK C)) := HyperRelVSetW.program.rename (k20 C)
/-- `HyperRelCosetW` in the bank. -/
def hrcCode : Code .standard (16 + (16 + bkK C)) := HyperRelCosetW.program.rename (k36 C)
/-- `SerW` in the bank. -/
def serCode : Code .standard (16 + (16 + bkK C)) := (SerW.program C).rename (kser C)

end Codes

end KeyBody

open KeyBody MapChainW

/-! ### `SmallKeyB`: the key of the case `|A| ≤ 1` -/

namespace SmallKeyB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The key of the entry `k`**: `relabelObj τ (vsetObj A)` (`HyperRelVSetW`), serialized. -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bS ← mK + mK; bS ← mE0 + bS; bS ← bS + bOne; bS ← bS + bOne; bTh ← *bS;
  bS ← bTh + bOne; bTau ← *bS;
  vA ← mE1; vP ← bTau; vFr ← mFr; ⟪hrvCode C⟫; bObj ← vRes; mFr ← vFr;
  sPtr ← bObj; sFr ← mFr; sBeta ← mBeta; sHalf ← mHalf; ⟪serCode C⟫; mOut ← sPtr; mFr ← sFr ]

/-- The instruction bound (degree `N`, `n = objSize (vsetObj A)`). -/
def time (N n : ℕ) : ℕ := HyperRelVSetW.time N + SerW.time C N n + 30

/-- The cells allocated. -/
def alloc (N n : ℕ) : ℕ := HyperRelVSetW.alloc N + SerW.alloc C N n

set_option maxHeartbeats 8000000 in
/-- **The key of the entry `k` on the word RAM**, in the shape of a body of `MapChainW`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {L : List (LCoset N × LCoset N)} {A : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkL : k < L.length)
    (hL : SetListAt w y.mem (y.regs mE0) L F) (hA : VSetAt w y.mem (y.regs mE1) A F)
    (hbeta : y.regs mBeta = radix w) (hhalf : y.regs mHalf = w / 2)
    (hfit : Fits w (F + alloc C N (Keys.objSize (vsetObj A)))) :
    ∃ z, ExecWithin w (program C) y z (time C N (Keys.objSize (vsetObj A))) ∧
      WordListAt w z.mem (z.regs mOut) (smallKey (ser O) A L[k]) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧ z.regs mFr ≤ F + alloc C N (Keys.objSize (vsetObj A)) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Lp, hLp⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  have hLf := hL.1
  obtain ⟨-, hΘ⟩ := hL.2.2 k hkL
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Lp + 2 + 2 * k) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hΘf := hΘ.1
  obtain ⟨Tau, hTau⟩ : ∃ v, y.mem (Th + 1) = v := ⟨_, rfl⟩
  have hτ : PermAt w y.mem Tau L[k].2.1 F := by rw [← hTau]; exact hΘ.rep
  have hTh' : y.mem (Lp + (k + k) + 1 + 1) = Th := by
    rw [← hTh]; congr 1; omega
  have hal : alloc C N (Keys.objSize (vsetObj A)) =
      HyperRelVSetW.alloc N + SerW.alloc C N (Keys.objSize (vsetObj A)) := rfl
  have hva : HyperRelVSetW.alloc N = 3 * N + 2 := rfl
  have hsz : Keys.objSize (CanonTransporter.relabelObj L[k].2.1 (vsetObj A)) =
      Keys.objSize (vsetObj A) := Keys.objSize_relabelObj _ _
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fa : Fits w (Lp + (k + k) + 1 + 1) := hfit.of_le (by omega)
  have fb : Fits w (Th + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, -, -, -, d7, d8, d9, d10, d11, d12⟩ := roles C
  unfold program
  wram_exec [hk, hLp, hTh', hTau, hAp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  wram_call (HyperRelVSetW.exec (z₁.comap (k20 C)) (N := N) (A := A) (π := L[k].2.1) (f := F)
      (by show z₁.regs vFr = F; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs vA) A F
          have e : z₁.regs vA = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      (by show PermAt w z₁.mem (z₁.regs vP) L[k].2.1 F
          have e : z₁.regs vP = Tau := by subst hz₁; wram_simp
          rw [em₁, e]; exact hτ)
      (hfit.of_le (by omega)))
    renamed (kb_injective C _) with u₁ ⟨⟨hX₁, hres₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hX₁' : HFObjAt w u₁.mem (u₁.regs vRes)
      (CanonTransporter.relabelObj L[k].2.1 (vsetObj A)) (u₁.regs vFr) := hX₁
  have hhi₁' : u₁.regs vFr ≤ F + HyperRelVSetW.alloc N := hhi₁
  have hres₁' : F ≤ u₁.regs vRes := hres₁
  obtain ⟨X, hX⟩ : ∃ v, u₁.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs vFr = v := ⟨_, rfl⟩
  rw [hX, hF₁] at hX₁'
  rw [hF₁] at hhi₁'
  rw [hX] at hres₁'
  have hXf : X < F₁ := by cases hX₁'; omega
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁beta : u₁.regs mBeta = radix w := by
    rw [k₁ mBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs mHalf = w / 2 := by
    rw [k₁ mHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  -- the key
  wram_exec [hX, hF₁, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SerW.exec C hw (z₂.comap (kser C)) (N := N) (f := F₁)
      (X := CanonTransporter.relabelObj L[k].2.1 (vsetObj A))
      (by show z₂.regs sFr = F₁; subst hz₂; wram_simp)
      (by show HFObjAt w z₂.mem (z₂.regs sPtr) _ F₁
          rw [em₂]; subst hz₂; wram_simp; exact hX₁')
      (by show z₂.regs sBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs sHalf = w / 2; subst hz₂; wram_simp)
      (hfit.of_le (by rw [hsz]; omega)))
    renamed (kb_injective C _) with u₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => kb_ne C _ l j hj
  have hK₂' : WordListAt w u₂.mem (u₂.regs sPtr)
      (ser O (CanonTransporter.relabelObj L[k].2.1 (vsetObj A))) (u₂.regs sFr) := hK₂
  have hlo₂' : F₁ ≤ u₂.regs sFr := hlo₂
  have hhi₂' : u₂.regs sFr ≤ F₁ + SerW.alloc C N
      (Keys.objSize (CanonTransporter.relabelObj L[k].2.1 (vsetObj A))) := hhi₂
  rw [hsz] at hhi₂'
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  wram_exec
  refine ⟨by unfold time; rw [hsz]; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    rw [smallKey_eq]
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

end SmallKeyB

/-! ### `TripleKeyB`: the canonical triple -/

namespace TripleKeyB

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The key of the entry `k`**: the tuple `(relabelObj τ (vsetObj A), relabelObj τ (vsetObj C),
Θ^τ)` (`HyperRelVSetW` twice, `HyperRelCosetW`, the tuple node `[2, 3, →·, →·, →·]`),
serialized. -/
def program : Code .standard (16 + (16 + bkK C)) := ram[
  bOne ← #1; bTwo ← #2; bThree ← #3; bS ← mK + mK; bS ← mE0 + bS; bS ← bS + bOne;
  bS ← bS + bOne; bTh ← *bS; bS ← bTh + bOne; bTau ← *bS;
  vA ← mE1; vP ← bTau; vFr ← mFr; ⟪hrvCode C⟫; bA ← vRes; mFr ← vFr;
  vA ← mE2; vP ← bTau; vFr ← mFr; ⟪hrvCode C⟫; bC ← vRes; mFr ← vFr;
  cC ← bTh; cP ← bTau; cFr ← mFr; ⟪hrcCode C⟫; bObj ← cRes; mFr ← cFr;
  bTup ← mFr; *bTup ← bTwo; bS ← bTup + bOne; *bS ← bThree; bS ← bS + bOne; *bS ← bA;
  bS ← bS + bOne; *bS ← bC; bS ← bS + bOne; *bS ← bObj; bS ← bS + bOne; mFr ← bS;
  sPtr ← bTup; sFr ← mFr; sBeta ← mBeta; sHalf ← mHalf; ⟪serCode C⟫; mOut ← sPtr; mFr ← sFr ]

/-- The instruction bound (degree `N`, `s` generators of `Θ`, `n` the size of the triple). -/
def time (N s n : ℕ) : ℕ :=
  HyperRelVSetW.time N + HyperRelVSetW.time N + HyperRelCosetW.time N s + SerW.time C N n + 80

/-- The cells allocated. -/
def alloc (N s n : ℕ) : ℕ :=
  HyperRelVSetW.alloc N + HyperRelVSetW.alloc N + HyperRelCosetW.alloc N s + 5 + SerW.alloc C N n

set_option maxHeartbeats 16000000 in
/-- **The canonical triple of the entry `k` on the word RAM**, in the shape of a body of
`MapChainW`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (y : Data (16 + (16 + bkK C))) {N F k : ℕ}
    {L : List (LCoset N × LCoset N)} {A Cs : Finset (Fin N)}
    (hF : y.regs mFr = F) (hk : y.regs mK = k) (hkL : k < L.length)
    (hL : SetListAt w y.mem (y.regs mE0) L F) (hA : VSetAt w y.mem (y.regs mE1) A F)
    (hC : VSetAt w y.mem (y.regs mE2) Cs F)
    (hbeta : y.regs mBeta = radix w) (hhalf : y.regs mHalf = w / 2)
    (hfit : Fits w (F + alloc C N L[k].2.2.length (Keys.objSize (tripleRelObj A Cs L[k])))) :
    ∃ z, ExecWithin w (program C) y z
        (time C N L[k].2.2.length (Keys.objSize (tripleRelObj A Cs L[k]))) ∧
      WordListAt w z.mem (z.regs mOut) (ser O (tripleObj A Cs L[k])) (z.regs mFr) ∧
      F ≤ z.regs mFr ∧
      z.regs mFr ≤ F + alloc C N L[k].2.2.length (Keys.objSize (tripleRelObj A Cs L[k])) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (16 + (16 + bkK C)), j.val < 16 → j ≠ mOut → j ≠ mFr → z.regs j = y.regs j := by
  obtain ⟨Lp, hLp⟩ : ∃ v, y.regs mE0 = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, y.regs mE1 = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, y.regs mE2 = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  have hLf := hL.1
  obtain ⟨-, hΘ⟩ := hL.2.2 k hkL
  obtain ⟨Th, hTh⟩ : ∃ v, y.mem (Lp + 2 + 2 * k) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hΘf := hΘ.1
  obtain ⟨Tau, hTau⟩ : ∃ v, y.mem (Th + 1) = v := ⟨_, rfl⟩
  have hτ : PermAt w y.mem Tau L[k].2.1 F := by rw [← hTau]; exact hΘ.rep
  have hTh' : y.mem (Lp + (k + k) + 1 + 1) = Th := by
    rw [← hTh]; congr 1; omega
  obtain ⟨s, hs⟩ : ∃ v, L[k].2.2.length = v := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ v, Keys.objSize (tripleRelObj A Cs L[k]) = v := ⟨_, rfl⟩
  rw [hs, hn] at hfit ⊢
  have hal : alloc C N s n = HyperRelVSetW.alloc N + HyperRelVSetW.alloc N +
      HyperRelCosetW.alloc N s + 5 + SerW.alloc C N n := rfl
  have hva : HyperRelVSetW.alloc N = 3 * N + 2 := rfl
  have f1 : Fits w 3 := hfit.of_le (by omega)
  have fa : Fits w (Lp + (k + k) + 1 + 1) := hfit.of_le (by omega)
  have fb : Fits w (Th + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := roles C
  unfold program
  wram_exec [hk, hLp, hTh', hTau, hAp, hF]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
  -- the first set
  wram_call (HyperRelVSetW.exec (z₁.comap (k20 C)) (N := N) (A := A) (π := L[k].2.1) (f := F)
      (by show z₁.regs vFr = F; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs vA) A F
          have e : z₁.regs vA = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      (by show PermAt w z₁.mem (z₁.regs vP) L[k].2.1 F
          have e : z₁.regs vP = Tau := by subst hz₁; wram_simp
          rw [em₁, e]; exact hτ)
      (hfit.of_le (by omega)))
    renamed (kb_injective C _) with u₁ ⟨⟨hX₁, hres₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => kb_ne C _ l j hj
  have hX₁' : HFObjAt w u₁.mem (u₁.regs vRes)
      (CanonTransporter.relabelObj L[k].2.1 (vsetObj A)) (u₁.regs vFr) := hX₁
  have hhi₁' : u₁.regs vFr ≤ F + HyperRelVSetW.alloc N := hhi₁
  have hres₁' : F ≤ u₁.regs vRes := hres₁
  obtain ⟨X₁, hX⟩ : ∃ v, u₁.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs vFr = v := ⟨_, rfl⟩
  rw [hX, hF₁] at hX₁'
  rw [hF₁] at hhi₁'
  rw [hX] at hres₁'
  have hXf : X₁ < F₁ := by cases hX₁'; omega
  have u₁low : ∀ c < F, u₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁C : u₁.regs mE2 = Cp := by rw [k₁ mE2 (by simp)]; subst hz₁; wram_simp [hCp]
  have u₁tau : u₁.regs bTau = Tau := by rw [k₁ bTau (by simp)]; subst hz₁; wram_simp
  have u₁th : u₁.regs bTh = Th := by rw [k₁ bTh (by simp)]; subst hz₁; wram_simp
  -- the second set
  wram_exec [hX, hF₁, u₁C, u₁tau]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (HyperRelVSetW.exec (z₂.comap (k20 C)) (N := N) (A := Cs) (π := L[k].2.1) (f := F₁)
      (by show z₂.regs vFr = F₁; subst hz₂; wram_simp)
      (by show VSetAt w z₂.mem (z₂.regs vA) Cs F₁
          have e : z₂.regs vA = Cp := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hC.mono_mem u₁low).mono (by omega))
      (by show PermAt w z₂.mem (z₂.regs vP) L[k].2.1 F₁
          have e : z₂.regs vP = Tau := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hτ.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (kb_injective C _) with u₂ ⟨⟨hX₂, hres₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => kb_ne C _ l j hj
  have hX₂' : HFObjAt w u₂.mem (u₂.regs vRes)
      (CanonTransporter.relabelObj L[k].2.1 (vsetObj Cs)) (u₂.regs vFr) := hX₂
  have hhi₂' : u₂.regs vFr ≤ F₁ + HyperRelVSetW.alloc N := hhi₂
  have hres₂' : F₁ ≤ u₂.regs vRes := hres₂
  obtain ⟨X₂, hX'⟩ : ∃ v, u₂.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs vFr = v := ⟨_, rfl⟩
  rw [hX', hF₂] at hX₂'
  rw [hF₂] at hhi₂'
  rw [hX'] at hres₂'
  have hXf₂ : X₂ < F₂ := by cases hX₂'; omega
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂tau : u₂.regs bTau = Tau := by rw [k₂ bTau (by simp)]; subst hz₂; wram_simp [u₁tau]
  have u₂th : u₂.regs bTh = Th := by rw [k₂ bTh (by simp)]; subst hz₂; wram_simp [u₁th]
  -- the relabeled coset
  wram_exec [hX', hF₂, u₂tau, u₂th]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (HyperRelCosetW.exec (z₃.comap (k36 C)) (N := N) (C := L[k].2) (π := L[k].2.1)
      (f := F₂)
      (by show z₃.regs cFr = F₂; subst hz₃; wram_simp)
      (by show LCosetAt w z₃.mem (z₃.regs cC) L[k].2 F₂
          have e : z₃.regs cC = Th := by subst hz₃; wram_simp
          rw [em₃, e]
          exact (hΘ.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega))
      (by show PermAt w z₃.mem (z₃.regs cP) L[k].2.1 F₂
          have e : z₃.regs cP = Tau := by subst hz₃; wram_simp
          rw [em₃, e]
          exact (hτ.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega))
      (hfit.of_le (by rw [hs]; omega)))
    renamed (kb_injective C _) with u₃ ⟨⟨hX₃, hres₃, hhi₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => kb_ne C _ l j hj
  have hX₃' : LCosetAt w u₃.mem (u₃.regs cRes) (hyperRelCoset L[k].2.1 L[k].2)
      (u₃.regs cFr) := hX₃
  have hhi₃' : u₃.regs cFr ≤ F₂ + HyperRelCosetW.alloc N L[k].2.2.length := hhi₃
  have hres₃' : F₂ ≤ u₃.regs cRes := hres₃
  rw [hs] at hhi₃'
  obtain ⟨X₃, hX''⟩ : ∃ v, u₃.regs cRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs cFr = v := ⟨_, rfl⟩
  rw [hX'', hF₃] at hX₃'
  rw [hF₃] at hhi₃'
  rw [hX''] at hres₃'
  have hXf₃ : X₃ + 2 < F₃ := hX₃'.1
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃A : u₃.regs bA = X₁ := by
    rw [k₃ bA (by simp)]; subst hz₃; wram_simp; rw [k₂ bA (by simp)]; subst hz₂; wram_simp
  have u₃C : u₃.regs bC = X₂ := by rw [k₃ bC (by simp)]; subst hz₃; wram_simp
  have u₃one : u₃.regs bOne = 1 := by
    rw [k₃ bOne (by simp)]; subst hz₃; wram_simp; rw [k₂ bOne (by simp)]; subst hz₂; wram_simp
    rw [k₁ bOne (by simp)]; subst hz₁; wram_simp
  have u₃two : u₃.regs bTwo = 2 := by
    rw [k₃ bTwo (by simp)]; subst hz₃; wram_simp; rw [k₂ bTwo (by simp)]; subst hz₂; wram_simp
    rw [k₁ bTwo (by simp)]; subst hz₁; wram_simp
  have u₃three : u₃.regs bThree = 3 := by
    rw [k₃ bThree (by simp)]; subst hz₃; wram_simp; rw [k₂ bThree (by simp)]; subst hz₂
    wram_simp; rw [k₁ bThree (by simp)]; subst hz₁; wram_simp
  have u₃beta : u₃.regs mBeta = radix w := by
    rw [k₃ mBeta (by simp)]; subst hz₃; wram_simp; rw [k₂ mBeta (by simp)]; subst hz₂
    wram_simp; rw [k₁ mBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₃half : u₃.regs mHalf = w / 2 := by
    rw [k₃ mHalf (by simp)]; subst hz₃; wram_simp; rw [k₂ mHalf (by simp)]; subst hz₂
    wram_simp; rw [k₁ mHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  have fF₃ : Fits w (F₃ + 5) := hfit.of_le (by omega)
  -- the tuple node
  obtain ⟨MEM, hMEM⟩ : ∃ m, m = Function.update (Function.update (Function.update
      (Function.update (Function.update u₃.mem F₃ 2) (F₃ + 1) 3) (F₃ + 1 + 1) X₁)
      (F₃ + 1 + 1 + 1) X₂) (F₃ + 1 + 1 + 1 + 1) X₃ := ⟨_, rfl⟩
  have hlow : ∀ c < F₃, MEM c = u₃.mem c := fun c hc => by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have e0 : MEM F₃ = 2 := by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have e1 : MEM (F₃ + 1) = 3 := by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have e2 : MEM (F₃ + 2 + 0) = X₁ := by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have e3 : MEM (F₃ + 2 + 1) = X₂ := by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have e4 : MEM (F₃ + 2 + 2) = X₃ := by
    rw [hMEM]; simp only [Function.update_apply]; split_ifs <;> omega
  have hm1 : ∀ c < F₁, MEM c = u₁.mem c := fun c hc => by
    rw [hlow c (by omega), u₃low c (by omega), u₂low c hc]
  have hm2 : ∀ c < F₂, MEM c = u₂.mem c := fun c hc => by rw [hlow c (by omega), u₃low c hc]
  have hT : HFObjAt w MEM F₃ (tripleRelObj A Cs L[k]) (F₃ + 1 + 1 + 1 + 1 + 1) := by
    refine HFObjAt.tuple _ (by simp only [List.length_cons, List.length_nil]; omega) e0
      (by rw [e1]; rfl) fun i hi => ?_
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [e2]
      exact hfObjAt_mono_bound (hX₁'.mono_mem hm1) (by omega)
    · rw [e3]
      exact hfObjAt_mono_bound (hX₂'.mono_mem hm2) (by omega)
    · rw [e4]
      exact lcosetAt_iff_hfObjAt.1 ((hX₃'.mono_mem hlow).mono (by omega))
  wram_exec [hF₃, u₃one, u₃two, u₃three, u₃A, u₃C, hX'', u₃beta, u₃half]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = MEM := by subst hz₄; rw [hMEM]; rfl
  have u₄low : ∀ c < F₃, z₄.mem c = u₃.mem c := fun c hc => by rw [em₄]; exact hlow c hc
  wram_call (SerW.exec C hw (z₄.comap (kser C)) (N := N) (f := F₃ + 1 + 1 + 1 + 1 + 1)
      (X := tripleRelObj A Cs L[k])
      (by show z₄.regs sFr = _; subst hz₄; wram_simp)
      (by show HFObjAt w z₄.mem (z₄.regs sPtr) _ _
          have e : z₄.regs sPtr = F₃ := by subst hz₄; wram_simp
          rw [em₄, e]; exact hT)
      (by show z₄.regs sBeta = radix w; subst hz₄; wram_simp)
      (by show z₄.regs sHalf = w / 2; subst hz₄; wram_simp)
      (hfit.of_le (by rw [hn]; omega)))
    renamed (kb_injective C _) with u₄ ⟨⟨hK₄, hlo₄, hhi₄, hmem₄, -, -⟩, hframe₄⟩
  have k₄ : ∀ j : Fin (16 + (16 + bkK C)), j.val < 32 → u₄.regs j = z₄.regs j :=
    fun j hj => hframe₄ j fun l => kb_ne C _ l j hj
  have hK₄' : WordListAt w u₄.mem (u₄.regs sPtr) (ser O (tripleRelObj A Cs L[k]))
      (u₄.regs sFr) := hK₄
  have hlo₄' : F₃ + 1 + 1 + 1 + 1 + 1 ≤ u₄.regs sFr := hlo₄
  have hhi₄' : u₄.regs sFr ≤ F₃ + 1 + 1 + 1 + 1 + 1 + SerW.alloc C N
      (Keys.objSize (tripleRelObj A Cs L[k])) := hhi₄
  rw [hn] at hhi₄'
  have u₄low' : ∀ c < F₃ + 1 + 1 + 1 + 1 + 1, u₄.mem c = z₄.mem c := fun c hc => hmem₄ c hc
  have ht1 : HyperRelCosetW.time N L[k].2.2.length = HyperRelCosetW.time N s := by rw [hs]
  have ht2 : SerW.time C N (Keys.objSize (tripleRelObj A Cs L[k])) = SerW.time C N n := by
    rw [hn]
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp
    rw [← ser_tripleRelObj]
    exact hK₄'
  · wram_simp
    rw [u₄low' c (by omega), u₄low c (by omega), u₃low c (by omega), u₂low c (by omega),
      u₁low c hc]
  · wram_simp
    rw [k₄ j (by omega)]
    subst hz₄
    wram_simp
    rw [k₃ j (by omega)]
    subst hz₃
    wram_simp
    rw [k₂ j (by omega)]
    subst hz₂
    wram_simp
    rw [k₁ j (by omega)]
    subst hz₁
    wram_simp

end TripleKeyB

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
