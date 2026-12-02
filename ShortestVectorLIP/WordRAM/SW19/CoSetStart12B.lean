import ShortestVectorLIP.WordRAM.SW19.CoSetStart12

/-!
# [SW19, Lemma 15] on the word RAM: the intransitive tests of CL_Set (M9, W5)

The part of the first transition of CL_Set (`setCoStart`) after the test "(D) fails": the canonical
orbit `A₁ = minOrbit Θ₀ A` of the first entry (`MinOrbitW`), the test `A₁ = A` (`DiagEqW`) of the
transitive case, and otherwise the canonical orbits of all entries (`KeysP` with `OrbitB`), the
test "all `A_{i,1}` equal" (one distinct flag list, `allEq_iff_length_sortDedup`) and the cases
`eqAllCode` / `neCode`. It proves no numbered statement of [SW19] or of the paper.

* `CoSet.SetStartW.eqne_exec`, `CoSet.SetStartW.intr_exec`: from the context, the outcome record
  of the corresponding subterm of `setCoStart` (`eqneOut`, `intrOut`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace SetStartW

open PhaseW

/-! ### The outcomes of the subterms of `setCoStart` -/

section Outcomes

variable (O : MembershipOracle) {N : ℕ} (xs : SetInst N) (D : LCoset N)

/-- The outcome of the case "all `A_{i,1}` equal". -/
def eqOut : GYield SetCoSt Req Ans :=
  if (eqBundles minOrbit (liftRestr O) (ser O) xs).length = xs.L.length then
    iterStep (setMk N) [eqInstT minOrbit xs] (.iterSet N [eqInstT minOrbit xs]) 0 D
  else if (eqBundles minOrbit (liftRestr O) (ser O) xs).length = 1 then
    iterStep (setMk N) [eqInstOne minOrbit xs] (.iterSet N [eqInstOne minOrbit xs]) 0 D
  else
    collectStep ((eqBundles minOrbit (liftRestr O) (ser O) xs).map
        fun b => setMk N (eqBundleInst minOrbit xs b) D)
      (.eqMix N xs D (eqBundles minOrbit (liftRestr O) (ser O) xs))
      (setEqFin O xs D (eqBundles minOrbit (liftRestr O) (ser O) xs)) 0 []

/-- The outcome of the case "some `A_{i,1}` differ". -/
def neOut : GYield SetCoSt Req Ans :=
  collectStep ((neBundles minOrbit xs).map fun b => setMk N (neInst xs b) D)
    (.ne N xs D (neBundles minOrbit xs)) (setNeFin O xs D (neBundles minOrbit xs)) 0 []

/-- The outcome of the test "all `A_{i,1}` equal". -/
def eqneOut : GYield SetCoSt Req Ans :=
  if xs.L.all (fun p => decide (minOrbit p.2 xs.A = minOrbit (setHd xs).2 xs.A)) = true then
    eqOut O xs D
  else neOut O xs D

/-- The outcome of the transitive case. -/
def transOut : GYield SetCoSt Req Ans :=
  collectStep ((transInsts (branches O) half (liftRestr O) (ser O) xs).map fun y => setMk N y D)
    (.trans N xs D (transInsts (branches O) half (liftRestr O) (ser O) xs)) (setTransFin O xs D) 0 []

/-- The outcome of the tests after "(D) fails". -/
def intrOut : GYield SetCoSt Req Ans :=
  if minOrbit (setHd xs).2 xs.A = xs.A then transOut O xs D else eqneOut O xs D

end Outcomes

variable {O : MembershipOracle}

/-! ### The codes -/

section Codes

variable (C : MembershipCode O)

/-- **The test "all `A_{i,1}` equal"**: the canonical orbits of the entries (flag lists, at
`sOs`), the number of distinct ones, then `eqAllCode` or `neCode`. -/
def eqneCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; ⟪phCode C (KeysP.program C (OrbitB.program C))⟫; sOs ← φRes; sd1 ← φp3;
  coFr ← φFr;
  if sd1 = sone then [ ⟪eqAllCode C⟫ ] else [ ⟪neCode C⟫ ] ]

/-- **The tests after "(D) fails"**: `A₁ = minOrbit Θ₀ A` (at `sA1`), the test `A₁ = A`, then the
transitive case or `eqneCode`. -/
def intrCode : Code .standard (7 + rkS C) := ram[
  st ← sL + stwo; sTh ← *st;
  moD ← sTh; moA ← sA; moFr ← coFr; ⟪orbCode C⟫; sA1 ← moRes; coFr ← moFr;
  deX ← sA1; deY ← sA; ⟪eqCode C⟫; sNeq ← deNeq;
  if sNeq = szero then [ ⟪transCode C⟫ ] else [ ⟪eqneCode C⟫ ] ]

end Codes

/-! ### The costs -/

section Costs

/-- The per-entry bound of the canonical orbits. -/
def orbT {N : ℕ} (L : List (LCoset N × LCoset N)) (k : ℕ) : ℕ :=
  OrbitB.time N (L.getD k (TransP.ent0 N)).2.2.length

variable (C : MembershipCode O)

/-- The bound of `eqneCode` (instructions and cells). -/
def eqneCost {N : ℕ} (xs : SetInst N) : ℕ :=
  KeysP.time (orbT xs.L) xs.L.length N + KeysP.alloc (fun _ => OrbitB.alloc N) xs.L.length +
    eqAllCost C xs + neCost xs + 30

/-- The bound of `intrCode` (instructions and cells). -/
def intrCost {N : ℕ} (xs : SetInst N) : ℕ :=
  MinOrbitW.time N (setHd xs).2.2.length + MinOrbitW.alloc N + DiagEqW.time N + transCost C xs +
    eqneCost C xs + 30

end Costs

/-- The registers of `MinOrbitW` and `DiagEqW` in the bank are distinct. -/
theorem iroles (C : MembershipCode O) :
    (moD (C := C)) ≠ moA ∧ (moD (C := C)) ≠ moFr ∧ (moA (C := C)) ≠ moFr ∧
    (moRes (C := C)) ≠ moFr ∧ (deX (C := C)) ≠ deY ∧ (deX (C := C)) ≠ deNeq ∧
    (deY (C := C)) ≠ deNeq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [sb] at this

/-! ### The test "all `A_{i,1}` equal" -/

section EqNe

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **The test "all `A_{i,1}` equal" on the word RAM**, from the context and `A₁` at `sA1`, for
nonempty `L`. -/
theorem eqne_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f)
    (hA1 : VSetAt w z.mem (z.regs sA1) (eqA1 minOrbit xs) f) (hne : xs.L ≠ [])
    (hfit : Fits w (f + eqneCost C xs)) :
    ∃ y, ExecWithin w (eqneCode C) z y (eqneCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (eqneOut O xs D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + eqneCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  set K := xs.L.map fun p => vflags (minOrbit p.2 xs.A) with hK
  have hc : eqneCost C xs = KeysP.time (orbT xs.L) xs.L.length N +
      KeysP.alloc (fun _ => OrbitB.alloc N) xs.L.length + eqAllCost C xs + neCost xs + 30 := rfl
  unfold eqneCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  have hL₁ : SetListAt w (z₁.comap (sph C)).mem ((z₁.comap (sph C)).regs qL) xs.L f := by
    show SetListAt w z₁.mem (z₁.regs φL) xs.L f
    rw [em₁]; subst hz₁; wram_simp; exact hz.l
  have hA₁ : VSetAt w (z₁.comap (sph C)).mem ((z₁.comap (sph C)).regs qA) xs.A f := by
    show VSetAt w z₁.mem (z₁.regs φA) xs.A f
    rw [em₁]; subst hz₁; wram_simp; exact hz.a
  wram_call (KeysP.exec C hw (OrbitB.program C) (z₁.comap (sph C)) (N := N) (f := f) (ℓ := N)
      (L := xs.L) (K := K) (orbT xs.L) (fun _ => OrbitB.alloc N)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      hL₁ (by rw [hK, List.length_map])
      (fun s hs => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
        exact (length_vflags _).le)
      (fun k hk y hyk e0 e1 _ _ _ hyl hylo hyfit => by
        obtain ⟨z', hz', hV, h1, h2, h3, h4⟩ := OrbitB.exec C y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := xs.L) (A := xs.A) rfl hyk hk
          (by rw [e0]; exact (hL₁.mono_mem hyl).mono hylo)
          (by rw [e1]; exact (hA₁.mono_mem hyl).mono hylo) hyfit
        have eg : xs.L.getD k (TransP.ent0 N) = xs.L[k] := List.getD_eq_getElem _ _ hk
        have hkK : k < K.length := by rw [hK, List.length_map]; exact hk
        have ek : K.getD k [] = vflags (minOrbit xs.L[k].2 xs.A) := by
          rw [List.getD_eq_getElem _ _ hkK]
          simp only [hK, List.getElem_map]
        refine ⟨z', ?_, ?_, h1, h2, h3, h4⟩
        · show ExecWithin w _ y z' (OrbitB.time N (xs.L.getD k (TransP.ent0 N)).2.2.length)
          rw [eg]; exact hz'
        · rw [ek]; exact vsetAt_iff_wordListAt.1 hV)
      (hfit.of_le (by omega)))
    renamed (sb_injective C _) with u₁ ⟨⟨hK₁, hd₁, hlo₁, hhi₁, hmem₁⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkS C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => sb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₁.regs φRes = v := ⟨_, rfl⟩
  obtain ⟨dv, hdv⟩ : ∃ v, u₁.regs φp3 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs φFr = v := ⟨_, rfl⟩
  have hK₁' : WordListListAt w u₁.mem Q K F₁ := by rw [← hQ, ← hF₁]; exact hK₁
  have hd₁' : dv = (Keys.sortDedup K).length := by rw [← hdv]; exact hd₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + KeysP.alloc (fun _ => OrbitB.alloc N) xs.L.length := by
    rw [← hF₁]; exact hhi₁
  have u₁low : ∀ c < f, u₁.mem c = z.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hCtx₁ : Ctx C w u₁ xs D f := hz.of_regs le_rfl u₁low (fun j hj h => by
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]) (by rw [k₁ coFr (by simp)]; subst hz₁; wram_simp [hz.fr])
  have u₁A1 : u₁.regs sA1 = z.regs sA1 := by
    rw [k₁ sA1 (by simp)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ sA1 := fun k => sb_ne C _ k sA1 (by simp)
    wram_simp [e1]
  have hfin : ∀ (z₂ : Data (7 + rkS C)) (v : ℕ), z₂ = (((u₁.set sOs Q).set sd1 v).set coFr F₁) →
      Ctx C w z₂ xs D F₁ ∧ VSetAt w z₂.mem (z₂.regs sA1) (eqA1 minOrbit xs) F₁ ∧
      WordListListAt w z₂.mem (z₂.regs sOs) K F₁ ∧ (∀ c < f, z₂.mem c = z.mem c) := by
    intro z₂ v hz₂
    have em : z₂.mem = u₁.mem := by subst hz₂; rfl
    refine ⟨hCtx₁.of_regs hlo₁' (fun c hc => by rw [em]) (fun j hj h => ?_)
      (by subst hz₂; wram_simp), ?_, ?_, fun c hc => by rw [em, u₁low c hc]⟩
    · subst hz₂
      have j1 : j ≠ sOs := fun e => by subst e; simp at hj
      have j2 : j ≠ sd1 := fun e => by subst e; simp at hj
      wram_simp [j1, j2, h]
    · rw [em]; subst hz₂; wram_simp [u₁A1]
      exact (hA1.mono_mem u₁low).mono hlo₁'
    · rw [em]; subst hz₂; wram_simp; exact hK₁'
  have hone₁ : u₁.regs sone = 1 := hCtx₁.one
  rw [eqneOut]
  by_cases h1 : xs.L.all (fun p => decide (minOrbit p.2 xs.A = minOrbit (setHd xs).2 xs.A)) = true
  · have hd1 : (Keys.sortDedup K).length = 1 := (allEq_iff_length_sortDedup xs hne).1 h1
    rw [ite_eq_left h1]
    wram_exec [hQ, hdv, hF₁, hd₁', hd1, hone₁]
    refine WP.name fun z₂ hz₂ => ?_
    obtain ⟨c₂, a1₂, -, low₂⟩ := hfin z₂ _ hz₂
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := eqAll_exec C hw z₂ c₂ a1₂ hne
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]
  · have hd1 : ¬ (Keys.sortDedup K).length = 1 := fun h =>
      h1 ((allEq_iff_length_sortDedup xs hne).2 h)
    rw [ite_eq_right h1]
    wram_exec [hQ, hdv, hF₁, hd₁', hd1, hone₁]
    refine WP.name fun z₂ hz₂ => ?_
    obtain ⟨c₂, -, os₂, low₂⟩ := hfin z₂ _ hz₂
    have hO₂ : VSetListAt w z₂.mem (z₂.regs sOs) (xs.L.map fun p => minOrbit p.2 xs.A) F₁ :=
      vsetListAt_of_wordListListAt (by rw [List.map_map]; exact os₂)
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := ne_exec C hw z₂ c₂ hO₂ hne
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]

end EqNe

/-! ### The tests after "(D) fails" -/

section Intr

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **The tests after "(D) fails" on the word RAM**, from the context, for nonempty `L`. -/
theorem intr_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f) (hne : xs.L ≠ [])
    (hfit : Fits w (f + intrCost C xs)) :
    ∃ y, ExecWithin w (intrCode C) z y (intrCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (intrOut O xs D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + intrCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := iroles C
  have h0 : 0 < xs.L.length := List.length_pos_of_ne_nil hne
  have hhd : setHd xs = xs.L[0] := setHd_eq_getElem xs hne
  have hc : intrCost C xs = MinOrbitW.time N xs.L[0].2.2.length + MinOrbitW.alloc N +
      DiagEqW.time N + transCost C xs + eqneCost C xs + 30 := by rw [intrCost, hhd]
  have hA1d : eqA1 minOrbit xs = minOrbit xs.L[0].2 xs.A := by rw [eqA1, hhd]
  obtain ⟨Lp, hLp⟩ : ∃ v, z.regs sL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, z.regs sA = v := ⟨_, rfl⟩
  have hl := hz.l
  rw [hLp] at hl
  have ha := hz.a
  rw [hAp] at ha
  have hTh : LCosetAt w z.mem (z.mem (Lp + 2)) xs.L[0].2 f := by
    have e := (hl.2.2 0 h0).2
    have e2 : Lp + 2 + 2 * 0 = Lp + 2 := by omega
    rw [e2] at e
    exact e
  obtain ⟨Tp, hTp⟩ : ∃ v, z.mem (Lp + 2) = v := ⟨_, rfl⟩
  rw [hTp] at hTh
  have hfr := hz.fr
  have htwo := hz.two
  have fL : Fits w (Lp + 2) := hfit.of_le (by have := hl.1; omega)
  have nA : ∀ k : Fin 82, s82 C k ≠ sA := fun k => sb_ne C _ k sA (by simp)
  have nA' : ∀ k : Fin 12, s12 C k ≠ sA := fun k => sb_ne C _ k sA (by simp)
  have nA1 : ∀ k : Fin 12, s12 C k ≠ sA1 := fun k => sb_ne C _ k sA1 (by simp)
  unfold intrCode
  -- `A₁ = minOrbit Θ₀ A`
  wram_exec [hLp, htwo, hTp, hAp, hfr, fL]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  wram_call (MinOrbitW.exec (z₁.comap (s82 C)) (N := N) (D := xs.L[0].2) (A := xs.A) (f := f)
      (by show z₁.regs moFr = f; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs moD) xs.L[0].2 f
          have e : z₁.regs moD = Tp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hTh)
      (by show VSetAt w z₁.mem (z₁.regs moA) xs.A f
          have e : z₁.regs moA = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact ha)
      (hfit.of_le (by omega)))
    renamed (sb_injective C _) with u₁ ⟨⟨-, hO₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkS C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => sb_ne C _ l j hj
  obtain ⟨Po, hPo⟩ : ∃ v, u₁.regs moRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs moFr = v := ⟨_, rfl⟩
  have hO₁' : VSetAt w u₁.mem Po (minOrbit xs.L[0].2 xs.A) F₁ := by
    rw [← hPo, ← hF₁]; exact hO₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + MinOrbitW.alloc N := by rw [← hF₁]; exact hhi₁
  have u₁low : ∀ c < f, u₁.mem c = z.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁A : u₁.regs sA = Ap := by
    rw [k₁ sA (by simp)]; subst hz₁; wram_simp [hAp, nA]
  -- the test `A₁ = A`
  wram_exec [hPo, hF₁, u₁A]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (DiagEqW.exec (z₂.comap (s12 C)) (N := N) (X := minOrbit xs.L[0].2 xs.A)
      (Y := xs.A) (f := F₁)
      (by show VSetAt w z₂.mem (z₂.regs deX) (minOrbit xs.L[0].2 xs.A) F₁
          have e : z₂.regs deX = Po := by subst hz₂; wram_simp
          rw [em₂, e]; exact hO₁')
      (by show VSetAt w z₂.mem (z₂.regs deY) xs.A F₁
          have e : z₂.regs deY = Ap := by subst hz₂; wram_simp [u₁A, nA']
          rw [em₂, e]; exact (ha.mono_mem u₁low).mono hlo₁')
      (hfit.of_le (by omega)))
    renamed (sb_injective C _) with u₂ ⟨⟨hiff₂, h01₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + rkS C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => sb_ne C _ l j hj
  obtain ⟨nv, hnv⟩ : ∃ v, u₂.regs deNeq = v := ⟨_, rfl⟩
  have hiff₂' : nv = 0 ↔ minOrbit xs.L[0].2 xs.A = xs.A := by rw [← hnv]; exact hiff₂
  have h01₂' : nv = 0 ∨ nv = 1 := by rw [← hnv]; exact h01₂
  have hmem₂' : u₂.mem = u₁.mem := by rw [← em₂]; exact hmem₂
  have u₂low : ∀ c < f, u₂.mem c = z.mem c := fun c hc => by rw [hmem₂', u₁low c hc]
  -- the context after the test
  have hreg : ∀ j : Fin (7 + rkS C), (j.val < 17 ∨ j.val = 28) → j ≠ coFr →
      u₂.regs j = z.regs j := by
    intro j hj h₂
    have hj' : j.val < 64 := by omega
    have e1 : ∀ k : Fin 12, s12 C k ≠ j := fun k => sb_ne C _ k j hj'
    have e2 : ∀ k : Fin 82, s82 C k ≠ j := fun k => sb_ne C _ k j hj'
    have j1 : j ≠ sA1 := fun e => by subst e; simp at hj
    have j2 : j ≠ st := fun e => by subst e; simp at hj
    have j3 : j ≠ sTh := fun e => by subst e; simp at hj
    rw [k₂ j hj']; subst hz₂; wram_simp [e1, j1, h₂]
    rw [k₁ j hj']; subst hz₁; wram_simp [e2, j2, j3]
  have u₂F : u₂.regs coFr = F₁ := by
    rw [k₂ coFr (by simp)]; subst hz₂; wram_simp
  have u₂A1 : u₂.regs sA1 = Po := by
    rw [k₂ sA1 (by simp)]; subst hz₂; wram_simp [nA1]
  have hCtx₂ : Ctx C w u₂ xs D F₁ := hz.of_regs hlo₁' u₂low hreg u₂F
  have hzero₂ : u₂.regs szero = 0 := hCtx₂.zero
  have hfin : ∀ (z₃ : Data (7 + rkS C)) (v : ℕ), z₃ = u₂.set sNeq v →
      Ctx C w z₃ xs D F₁ ∧ VSetAt w z₃.mem (z₃.regs sA1) (eqA1 minOrbit xs) F₁ ∧
      (∀ c < f, z₃.mem c = z.mem c) := by
    intro z₃ v hz₃
    have em : z₃.mem = u₂.mem := by subst hz₃; rfl
    refine ⟨hCtx₂.of_regs le_rfl (fun c hc => by rw [em]) (fun j hj h => ?_)
      (by subst hz₃; wram_simp [u₂F]), ?_, fun c hc => by rw [em, u₂low c hc]⟩
    · subst hz₃
      have j1 : j ≠ sNeq := fun e => by subst e; simp at hj
      wram_simp [j1]
    · rw [em, hA1d, hmem₂']; subst hz₃; wram_simp [u₂A1]; exact hO₁'
  rw [intrOut]
  by_cases ht : minOrbit (setHd xs).2 xs.A = xs.A
  · have hn0 : nv = 0 := hiff₂'.2 (by rw [← hhd]; exact ht)
    rw [ite_eq_left ht]
    wram_exec [hnv, hn0, hzero₂]
    refine WP.name fun z₃ hz₃ => ?_
    obtain ⟨c₃, -, low₃⟩ := hfin z₃ _ hz₃
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := trans_exec C hw z₃ c₃ hne (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₃ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₃
    have j1 : j ≠ sNeq := fun e => by subst e; simp at hj
    wram_simp [j1]
    exact hreg j (Or.inl (by omega)) (fun e => by subst e; simp at hj)
  · have hn1 : nv = 1 := by
      rcases h01₂' with h | h
      · exact absurd (by rw [hhd]; exact hiff₂'.1 h) ht
      · exact h
    rw [ite_eq_right ht]
    wram_exec [hnv, hn1, hzero₂]
    refine WP.name fun z₃ hz₃ => ?_
    obtain ⟨c₃, a1₃, low₃⟩ := hfin z₃ _ hz₃
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := eqne_exec C hw z₃ c₃ a1₃ hne
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₃ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₃
    have j1 : j ≠ sNeq := fun e => by subst e; simp at hj
    wram_simp [j1]
    exact hreg j (Or.inl (by omega)) (fun e => by subst e; simp at hj)

end Intr

end SetStartW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
