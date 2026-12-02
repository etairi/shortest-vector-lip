import ShortestVectorLIP.WordRAM.SW19.CoSetStart7

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 5 (M9, W5)

It proves no numbered statement of [SW19] or of the paper.

* `CoSet.KeysP C G`: a key per entry of `L` (`MapRevW G`, the body reading `L`, `A`, `C`, `radix w`,
  `w / 2` from `mE0, mE1, mE2, mBeta, mHalf`), the array of the keys at `qRes`, and the number of
  distinct keys (`SortDedupW`) in `p3`. The tests "two classes of canonical triples" and "all
  `A_{i,1}` equal" (`length_ordClasses_eq_sortDedup`, `allEq_iff_length_sortDedup`).
* `CoSet.EqCommonP C`: the common part of the case "all `A_{i,1}` equal": `A₁ ∪ C` (`p1`),
  `A ∖ A₁` (`p2`), the keys `eqKey` (`MapRevW RestrKeyB`) and the bundles `eqBundles` (at `qRes`,
  a `SetListListAt`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace PhaseW

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `SortDedupW.pq` in the bank. -/
abbrev sdPq : Fin (64 + bkP C) := b48 C SortDedupW.pq
/-- `SortDedupW.frontier` in the bank. -/
abbrev sdFr : Fin (64 + bkP C) := b48 C SortDedupW.frontier
/-- `SortDedupW.res` in the bank. -/
abbrev sdRes : Fin (64 + bkP C) := b48 C SortDedupW.res
/-- `VSetUnionW.pa` (also `VSetDiffW.pa`) in the bank. -/
abbrev vuA : Fin (64 + bkP C) := b12 C VSetUnionW.pa
/-- `VSetUnionW.pb` in the bank. -/
abbrev vuB : Fin (64 + bkP C) := b12 C VSetUnionW.pb
/-- `VSetUnionW.frontier` in the bank. -/
abbrev vuFr : Fin (64 + bkP C) := b12 C VSetUnionW.frontier
/-- `VSetUnionW.res` in the bank. -/
abbrev vuRes : Fin (64 + bkP C) := b12 C VSetUnionW.res

end Roles

theorem roles5 (C : MembershipCode O) :
    (sdPq (C := C)) ≠ sdFr ∧ (vuA (C := C)) ≠ vuB ∧ (vuA (C := C)) ≠ vuFr ∧
    (vuB (C := C)) ≠ vuFr := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [pb] at this

section Codes

variable (C : MembershipCode O)

/-- `SortDedupW` in the bank. -/
def sdCode : Code .standard (64 + bkP C) := SortDedupW.program.rename (b48 C)
/-- `VSetUnionW` in the bank. -/
def vuCode : Code .standard (64 + bkP C) := VSetUnionW.program.rename (b12 C)
/-- `VSetDiffW` in the bank. -/
def vdCode : Code .standard (64 + bkP C) := VSetDiffW.program.rename (b12 C)

end Codes

end PhaseW

open PhaseW

/-! ### Keys of the entries -/

namespace KeysP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **A key per entry** (body `G`), and the number of distinct keys. -/
def program (G : Code .standard (16 + (16 + KeyBody.bkK C))) : Code .standard (64 + bkP C) := ram[
  pt ← *qL; mpN ← pt; mpE0 ← qL; mpE1 ← qA; mpE2 ← qC; mpBeta ← qBeta; mpHalf ← qHalf;
  mpFr ← qFr; ⟪mapCode C G⟫; p1 ← mpOut; qFr ← mpFr;
  sdPq ← p1; sdFr ← qFr; ⟪sdCode C⟫; p2 ← sdRes; qFr ← sdFr; p3 ← *p2; qRes ← p1 ]

/-- The instruction bound (`n` entries, per-entry bound `T`, keys of length at most `ℓ`). -/
def time (T : ℕ → ℕ) (n ℓ : ℕ) : ℕ := MapRevW.time T n + SortDedupW.time n ℓ + 30

/-- The cells allocated. -/
def alloc (A : ℕ → ℕ) (n : ℕ) : ℕ := MapRevW.alloc A n + 1 + SortDedupW.alloc n

set_option maxHeartbeats 16000000 in
/-- **A key per entry on the word RAM**: if the body `G` writes the key `K[k]` of the entry `k`
(reading `L`, `A`, `C`, `radix w`, `w / 2` from its input registers), the array of the keys `K` at
`qRes` and the number of distinct keys in `p3`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (G : Code .standard (16 + (16 + KeyBody.bkK C)))
    (x : Data (64 + bkP C)) {N f ℓ : ℕ} {L : List (LCoset N × LCoset N)} {K : List (List ℕ)}
    (T A : ℕ → ℕ) (hf : x.regs qFr = f) (hL : SetListAt w x.mem (x.regs qL) L f)
    (hKL : K.length = L.length) (hℓ : ∀ s ∈ K, s.length ≤ ℓ)
    (hG : ∀ k < L.length, ∀ y : Data (16 + (16 + KeyBody.bkK C)), y.regs MapChainW.mK = k →
      y.regs MapChainW.mE0 = x.regs qL → y.regs MapChainW.mE1 = x.regs qA →
      y.regs MapChainW.mE2 = x.regs qC → y.regs MapChainW.mBeta = x.regs qBeta →
      y.regs MapChainW.mHalf = x.regs qHalf → (∀ c < f, y.mem c = x.mem c) →
      f ≤ y.regs MapChainW.mFr → Fits w (y.regs MapChainW.mFr + A k) →
      ∃ z, ExecWithin w G y z (T k) ∧
        WordListAt w z.mem (z.regs MapChainW.mOut) (K.getD k []) (z.regs MapChainW.mFr) ∧
        y.regs MapChainW.mFr ≤ z.regs MapChainW.mFr ∧
        z.regs MapChainW.mFr ≤ y.regs MapChainW.mFr + A k ∧
        (∀ c < y.regs MapChainW.mFr, z.mem c = y.mem c) ∧
        ∀ j : Fin (16 + (16 + KeyBody.bkK C)), j.val < 16 → j ≠ MapChainW.mOut →
          j ≠ MapChainW.mFr → z.regs j = y.regs j)
    (hfit : Fits w (f + alloc A L.length)) :
    ∃ y, ExecWithin w (program C G) x y (time T L.length ℓ) ∧
      WordListListAt w y.mem (y.regs qRes) K (y.regs qFr) ∧
      y.regs p3 = (Keys.sortDedup K).length ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc A L.length ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  rw [hLp] at hL hG
  have hLc : x.mem Lp = L.length := hL.2.1
  have hLf : Lp + 1 + 2 * L.length ≤ f := hL.1
  have hal : alloc A L.length = MapRevW.alloc A L.length + 1 + SortDedupW.alloc L.length := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, -⟩ := roles4 C
  obtain ⟨r1, -⟩ := roles5 C
  unfold program
  wram_exec [hLp, hLc, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (MapRevW.exec G (z₁.comap (bmap C)) (n := L.length) (f₀ := f)
      (fun k m p f => WordListAt w m p (K.getD k []) f) T A
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        refine hG k hk y hyk ?_ ?_ ?_ ?_ ?_ (fun c hc => by rw [hylow c hc]; show z₁.mem c = _; rw [em₁])
          hylo hyfit
        · rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]; show z₁.regs mpE0 = Lp
          subst hz₁; wram_simp
        · rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]; show z₁.regs mpE1 = _
          subst hz₁; wram_simp
        · rw [hkept.2 MapChainW.mE2 (by simp) (by simp)]; show z₁.regs mpE2 = _
          subst hz₁; wram_simp
        · rw [hkept.2 MapChainW.mBeta (by simp) (by simp)]; show z₁.regs mpBeta = _
          subst hz₁; wram_simp
        · rw [hkept.2 MapChainW.mHalf (by simp) (by simp)]; show z₁.regs mpHalf = _
          subst hz₁; wram_simp)
      (by show z₁.regs mpFr = f; subst hz₁; wram_simp)
      (by show z₁.regs mpN = L.length; subst hz₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hlo₁, hcnt₁, harr₁, hend₁, hhi₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  obtain ⟨Kp, hKp⟩ : ∃ v, u₁.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs mpFr = v := ⟨_, rfl⟩
  have hlo₁' : f ≤ Kp := by rw [← hKp]; exact hlo₁
  have hend₁' : Kp + 1 + L.length = F₁ := by rw [← hKp, ← hF₁]; exact hend₁
  have hhi₁' : F₁ ≤ f + MapRevW.alloc A L.length := by rw [← hF₁]; exact hhi₁
  have hK₁ : WordListListAt w u₁.mem Kp K F₁ := by
    refine wordListListAt_of_arr (by omega) (by rw [← hKp, hKL]; exact hcnt₁) fun i hi => ?_
    have := harr₁ i (by omega)
    rw [hKp, hF₁] at this
    exact this
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hKp, hF₁]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (SortDedupW.exec hw (z₂.comap (b48 C)) (L := K) (f := F₁) (ℓ := ℓ)
      (by show z₂.regs sdFr = F₁; subst hz₂; wram_simp)
      (by show WordListListAt w z₂.mem (z₂.regs sdPq) K F₁
          have e : z₂.regs sdPq = Kp := by subst hz₂; wram_simp
          rw [em₂, e]; exact hK₁)
      hℓ (hfit.of_le (by rw [hKL]; omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hS₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hS₂' : WordListListAt w u₂.mem (u₂.regs sdRes) (Keys.sortDedup K) (u₂.regs sdFr) := hS₂
  have hres₂' : F₁ ≤ u₂.regs sdRes := hres₂
  have hhi₂' : u₂.regs sdFr ≤ F₁ + SortDedupW.alloc K.length := hhi₂
  rw [hKL] at hhi₂'
  have hsc : u₂.mem (u₂.regs sdRes) = (Keys.sortDedup K).length := hS₂'.2.1
  have hlo₂ : F₁ ≤ u₂.regs sdFr := by have := hS₂'.1; omega
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂p1 : u₂.regs p1 = Kp := by rw [k₂ p1 (by simp)]; subst hz₂; wram_simp
  have ht : SortDedupW.time K.length ℓ = SortDedupW.time L.length ℓ := by rw [hKL]
  wram_exec [hsc, u₂p1]
  refine ⟨by unfold time; rw [ht]; omega, ?_, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_⟩
  · wram_simp
    exact (hK₁.mono_mem fun c hc => u₂low c hc).mono (by omega)
  · wram_simp
    rw [u₂low c (by omega), u₁low c hc]

end KeysP

/-! ### The common part of the case "all `A_{i,1}` equal" -/

namespace EqCommonP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The common part**: `A₁ ∪ C`, `A ∖ A₁`, the keys of the restrictions to `A₁ ∪ C`, the
bundles. -/
def program : Code .standard (64 + bkP C) := ram[
  vuA ← qX; vuB ← qC; vuFr ← qFr; ⟪vuCode C⟫; p1 ← vuRes; qFr ← vuFr;
  vuA ← qA; vuB ← qX; vuFr ← qFr; ⟪vdCode C⟫; p2 ← vuRes; qFr ← vuFr;
  pt ← *qL; mpN ← pt; mpE0 ← qL; mpE1 ← p1; mpBeta ← qBeta; mpHalf ← qHalf; mpFr ← qFr;
  ⟪mapCode C (RestrKeyB.program C)⟫; p3 ← mpOut; qFr ← mpFr;
  ocPe ← qL; ocPk ← p3; ocFr ← qFr; ⟪buCode C⟫; qRes ← ocRes; qFr ← ocFr ]

/-- The default entry. -/
abbrev entry0 (N : ℕ) : LCoset N × LCoset N := ((1, []), (1, []))

/-- The per-entry bound of the key loop. -/
def tR {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) (k : ℕ) : ℕ :=
  RestrKeyB.time C N (L.getD k (entry0 N)).2.2.length
    (Keys.objSize (liftRestr O (L.getD k (entry0 N)).2 B).obj)

/-- The per-entry cells of the key loop. -/
def aR {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) (k : ℕ) : ℕ :=
  RestrKeyB.alloc C N (L.getD k (entry0 N)).2.2.length
    (Keys.objSize (liftRestr O (L.getD k (entry0 N)).2 B).obj)

/-- The instruction bound. -/
def time {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) (ℓ : ℕ) : ℕ :=
  VSetUnionW.time N + VSetDiffW.time N + MapRevW.time (tR C L B) L.length +
    BundlesW.time L.length ℓ + 40

/-- The cells allocated. -/
def alloc {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) : ℕ :=
  VSetUnionW.alloc N + VSetDiffW.alloc N + MapRevW.alloc (aR C L B) L.length + 1 +
    BundlesW.alloc L.length

set_option maxHeartbeats 32000000 in
/-- **The common part of the case "all `A_{i,1}` equal" on the word RAM**, with `A₁` at `qX`: the
bundles `eqBundles` at `qRes`, `A₁ ∪ C` in `p1`, `A ∖ A₁` in `p2`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {xs : SetInst N}
    (hf : x.regs qFr = f) (hL : SetListAt w x.mem (x.regs qL) xs.L f)
    (hA : VSetAt w x.mem (x.regs qA) xs.A f) (hC : VSetAt w x.mem (x.regs qC) xs.C f)
    (hA1 : VSetAt w x.mem (x.regs qX) (eqA1 minOrbit xs) f)
    (hbeta : x.regs qBeta = radix w) (hhalf : x.regs qHalf = w / 2)
    (hfit : Fits w (f + alloc C xs.L (eqA1 minOrbit xs ∪ xs.C))) :
    ∃ y, ExecWithin w (program C) x y (time C xs.L (eqA1 minOrbit xs ∪ xs.C)
        (keyMax (xs.L.map (eqKey minOrbit (liftRestr O) (ser O) xs)))) ∧
      SetListListAt w y.mem (y.regs qRes) (eqBundles minOrbit (liftRestr O) (ser O) xs)
        (y.regs qFr) ∧
      VSetAt w y.mem (y.regs p1) (eqA1 minOrbit xs ∪ xs.C) (y.regs qFr) ∧
      VSetAt w y.mem (y.regs p2) (xs.A \ eqA1 minOrbit xs) (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc C xs.L (eqA1 minOrbit xs ∪ xs.C) ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  obtain ⟨A1p, hA1p⟩ : ∃ v, x.regs qX = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  rw [hA1p] at hA1
  obtain ⟨hpl, hrel⟩ := SetListAt.ptrs hL
  set B := eqA1 minOrbit xs ∪ xs.C with hB
  set key := eqKey minOrbit (liftRestr O) (ser O) xs with hkey
  have hLc : x.mem Lp = xs.L.length := hL.2.1
  have hLf : Lp + 1 + 2 * xs.L.length ≤ f := hL.1
  have hal : alloc C xs.L B = VSetUnionW.alloc N + VSetDiffW.alloc N +
      MapRevW.alloc (aR C xs.L B) xs.L.length + 1 + BundlesW.alloc xs.L.length := rfl
  have hua : VSetUnionW.alloc N = N + 1 := rfl
  have hda : VSetDiffW.alloc N = N + 1 := rfl
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, -⟩ := roles4 C
  obtain ⟨r1, r2, r3, r4⟩ := roles5 C
  unfold program
  -- `A₁ ∪ C`
  wram_exec [hA1p, hCp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (VSetUnionW.exec (z₁.comap (b12 C)) (N := N) (f := f) (A := eqA1 minOrbit xs)
      (B := xs.C)
      (by show z₁.regs vuFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs vuA) _ f
          have e : z₁.regs vuA = A1p := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA1)
      (by show VSetAt w z₁.mem (z₁.regs vuB) _ f
          have e : z₁.regs vuB = Cp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hC)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hres₁, hU₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  have hres₁' : u₁.regs vuRes = f := hres₁
  have hfr₁' : u₁.regs vuFr = f + VSetUnionW.alloc N := hfr₁
  have hU₁' : VSetAt w u₁.mem f B (f + VSetUnionW.alloc N) := by rw [← hfr₁']; exact hU₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁A : u₁.regs qA = Ap := by rw [k₁ qA (by simp)]; subst hz₁; wram_simp [hAp]
  have u₁A1 : u₁.regs qX = A1p := by rw [k₁ qX (by simp)]; subst hz₁; wram_simp [hA1p]
  set F₁ := f + VSetUnionW.alloc N with hF₁
  -- `A ∖ A₁`
  wram_exec [hres₁', hfr₁', u₁A, u₁A1]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (VSetDiffW.exec (z₂.comap (b12 C)) (N := N) (f := F₁) (A := xs.A)
      (B := eqA1 minOrbit xs)
      (by show z₂.regs vuFr = F₁; subst hz₂; wram_simp)
      (by show VSetAt w z₂.mem (z₂.regs vuA) _ F₁
          have e : z₂.regs vuA = Ap := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hA.mono_mem u₁low).mono (by omega))
      (by show VSetAt w z₂.mem (z₂.regs vuB) _ F₁
          have e : z₂.regs vuB = A1p := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hA1.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hD₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hres₂' : u₂.regs vuRes = F₁ := hres₂
  have hfr₂' : u₂.regs vuFr = F₁ + VSetDiffW.alloc N := hfr₂
  have hD₂' : VSetAt w u₂.mem F₁ (xs.A \ eqA1 minOrbit xs) (F₁ + VSetDiffW.alloc N) := by
    rw [← hfr₂']; exact hD₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂L : u₂.regs qL = Lp := by
    rw [k₂ qL (by simp)]; subst hz₂; wram_simp; rw [k₁ qL (by simp)]; subst hz₁; wram_simp [hLp]
  have u₂p1 : u₂.regs p1 = f := by
    rw [k₂ p1 (by simp)]; subst hz₂; wram_simp [hres₁']
  have u₂beta : u₂.regs qBeta = radix w := by
    rw [k₂ qBeta (by simp)]; subst hz₂; wram_simp; rw [k₁ qBeta (by simp)]; subst hz₁
    wram_simp [hbeta]
  have u₂half : u₂.regs qHalf = w / 2 := by
    rw [k₂ qHalf (by simp)]; subst hz₂; wram_simp; rw [k₁ qHalf (by simp)]; subst hz₁
    wram_simp [hhalf]
  have u₂Lc : u₂.mem Lp = xs.L.length := by
    rw [u₂low Lp (by omega), u₁low Lp (by omega), hLc]
  set F₂ := F₁ + VSetDiffW.alloc N with hF₂
  have hlow2 : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  -- the keys
  wram_exec [hres₂', hfr₂', u₂L, u₂p1, u₂beta, u₂half, u₂Lc]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (MapRevW.exec (RestrKeyB.program C) (z₃.comap (bmap C)) (n := xs.L.length) (f₀ := F₂)
      (fun k m p f => WordListAt w m p ((xs.L.map key).getD k []) f) (tR C xs.L B) (aR C xs.L B)
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = Lp := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]
          show z₃.regs mpE0 = Lp
          subst hz₃; wram_simp
        have e1 : y.regs MapChainW.mE1 = f := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]
          show z₃.regs mpE1 = f
          subst hz₃; wram_simp
        have eb : y.regs MapChainW.mBeta = radix w := by
          rw [hkept.2 MapChainW.mBeta (by simp) (by simp)]
          show z₃.regs mpBeta = radix w
          subst hz₃; wram_simp
        have eh : y.regs MapChainW.mHalf = w / 2 := by
          rw [hkept.2 MapChainW.mHalf (by simp) (by simp)]
          show z₃.regs mpHalf = w / 2
          subst hz₃; wram_simp
        have hyl : ∀ c < F₂, y.mem c = u₂.mem c := fun c hc => by
          rw [hylow c hc]; show z₃.mem c = _; rw [em₃]
        have hk' : xs.L.getD k (entry0 N) = xs.L[k] := List.getD_eq_getElem _ _ hk
        obtain ⟨z, hz, hV, h1, h2, h3, h4⟩ := RestrKeyB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := xs.L) (B := B) rfl hyk hk
          (by rw [e0]; exact (hL.mono_mem fun c hc => by
            rw [hyl c (by omega), hlow2 c hc]).mono (by omega))
          (by rw [e1]; exact (hU₁'.mono_mem fun c hc => by
            rw [hyl c (by omega), u₂low c hc]).mono (by omega))
          eb eh (by have := hyfit; unfold aR at this; rw [hk'] at this; exact this)
        refine ⟨z, ?_, ?_, h1, by unfold aR; rw [hk']; exact h2, h3, h4⟩
        · have e : tR C xs.L B k = RestrKeyB.time C N xs.L[k].2.2.length
              (Keys.objSize (liftRestr O xs.L[k].2 B).obj) := by
            unfold tR; rw [hk']
          rw [e]; exact hz
        · have e : (xs.L.map key).getD k [] = restrKey (ser O) (liftRestr O) B xs.L[k].2 := by
            rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]; rfl
          rw [e]; exact hV)
      (by show z₃.regs mpFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs mpN = xs.L.length; subst hz₃; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hlo₃, hcnt₃, harr₃, hend₃, hhi₃, hmem₃, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => pb_ne C _ l j hj
  obtain ⟨Kp, hKp⟩ : ∃ v, u₃.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs mpFr = v := ⟨_, rfl⟩
  have hlo₃' : F₂ ≤ Kp := by rw [← hKp]; exact hlo₃
  have hend₃' : Kp + 1 + xs.L.length = F₃ := by rw [← hKp, ← hF₃]; exact hend₃
  have hhi₃' : F₃ ≤ F₂ + MapRevW.alloc (aR C xs.L B) xs.L.length := by rw [← hF₃]; exact hhi₃
  have hK₃ : WordListListAt w u₃.mem Kp (xs.L.map key) F₃ := by
    refine wordListListAt_of_arr (by simp; omega) (by rw [← hKp]; simpa using hcnt₃)
      fun i hi => ?_
    have := harr₃ i (by simpa using hi)
    rw [hKp, hF₃] at this
    exact this
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃L : u₃.regs qL = Lp := by rw [k₃ qL (by simp)]; subst hz₃; wram_simp [u₂L]
  have hlow3 : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), hlow2 c hc]
  -- the bundles
  wram_exec [hKp, hF₃, u₃L]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (BundlesW.exec hw (z₄.comap (b80 C)) (es := setPtrs x.mem Lp xs.L.length)
      (ks := xs.L.map key) (f := F₃) (ℓ := keyMax (xs.L.map key))
      (by show z₄.regs ocFr = F₃; subst hz₄; wram_simp)
      (by show PairListAt w z₄.mem (z₄.regs ocPe) _ F₃
          have e : z₄.regs ocPe = Lp := by subst hz₄; wram_simp
          rw [em₄, e]; exact (hpl.mono_mem hlow3).mono (by omega))
      (by show WordListListAt w z₄.mem (z₄.regs ocPk) _ F₃
          have e : z₄.regs ocPk = Kp := by subst hz₄; wram_simp
          rw [em₄, e]; exact hK₃)
      (by simp) (fun s hs => le_keyMax hs) (hfit.of_le (by simp only [List.length_map]; omega)))
    renamed (pb_injective C _) with u₄ ⟨⟨hres₄, hE₄, hhi₄, hmem₄, -, -⟩, hframe₄⟩
  have k₄ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₄.regs j = z₄.regs j :=
    fun j hj => hframe₄ j fun l => pb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₄.regs ocRes = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, u₄.regs ocFr = v := ⟨_, rfl⟩
  have hres₄' : F₃ ≤ Q := by rw [← hQ]; exact hres₄
  have hhi₄' : F₄ ≤ F₃ + BundlesW.alloc (xs.L.map key).length := by rw [← hF₄]; exact hhi₄
  rw [List.length_map] at hhi₄'
  have hE₄' : PairListListAt w u₄.mem Q
      ((bundles Prod.snd ((setPtrs x.mem Lp xs.L.length).zip (xs.L.map key))).map
        (List.map Prod.fst)) F₄ := by rw [← hQ, ← hF₄]; exact hE₄
  have u₄low : ∀ c < F₃, u₄.mem c = u₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have hlow4 : ∀ c < f, u₄.mem c = x.mem c := fun c hc => by
    rw [u₄low c (by omega), hlow3 c hc]
  have hbs : SetListListAt w u₄.mem Q (eqBundles minOrbit (liftRestr O) (ser O) xs) F₄ :=
    setListListAt_of hE₄' ((forall₂_bundles_zip key hrel).imp fun _ _ h =>
      h.imp fun _ _ h' => (h'.mono_mem hlow4).mono (by have := hE₄'.1; omega))
  have u₄p1 : u₄.regs p1 = f := by
    rw [k₄ p1 (by simp)]; subst hz₄; wram_simp; rw [k₃ p1 (by simp)]; subst hz₃; wram_simp [u₂p1]
  have u₄p2 : u₄.regs p2 = F₁ := by
    rw [k₄ p2 (by simp)]; subst hz₄; wram_simp; rw [k₃ p2 (by simp)]; subst hz₃
    wram_simp [hres₂']
  have ht : BundlesW.time (xs.L.map key).length (keyMax (xs.L.map key)) =
      BundlesW.time xs.L.length (keyMax (xs.L.map key)) := by rw [List.length_map]
  wram_exec
  have hlo4 : F₃ ≤ F₄ := by have := hE₄'.1; omega
  refine ⟨by unfold time; rw [ht]; omega, by wram_simp; rw [hQ, hF₄]; exact hbs, ?_, ?_,
    by wram_simp; omega,
    by wram_simp; omega, fun c hc => by wram_simp; exact hlow4 c hc⟩
  · wram_simp
    rw [u₄p1]
    exact (hU₁'.mono_mem fun c hc => by
      rw [u₄low c (by omega), u₃low c (by omega), u₂low c hc]).mono (by omega)
  · wram_simp
    rw [u₄p2]
    exact (hD₂'.mono_mem fun c hc => by
      rw [u₄low c (by omega), u₃low c (by omega)]).mono (by omega)

end EqCommonP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
