import ShortestVectorLIP.WordRAM.SW19.CoSetStart12B

/-!
# [SW19, Lemma 15] on the word RAM: the first transition of CL_Set (M9, W5)

The program `CoSet.SetStartW.startCode C` of the first transition of CL_Set (`setCoStart O`, `O` the
oracle of the membership code `C`) and its contract `CoSet.SetStartW.exec`, in the shape of the
field `exec_start` of `ProcTrans`: reading the request `[4, N, →x, →Δρ]` and `x = [→L, →A, →C]`,
`|L|`, `|A|` (`DiagScanW`), then the tests of `clSet` in the order of `setCoStart`: `|L| = 0`,
`|A| ≤ 1`, "(D) fails" (the number of classes of the canonical triples, `KeysP` with `TripleKeyB`
and `length_ordClasses_eq_sortDedup`), then the tests of `WordRAM/SW19/CoSetStart12B.lean`. The
bound `startCost C x` charges every case (instructions and cells). It proves no numbered statement
of [SW19] or of the paper.

* `CoSet.SetStartW.big_exec`: the case `|L| ≥ 1`, `|A| ≥ 2`.
* `CoSet.SetStartW.load_exec`: reading the request.
* `CoSet.SetStartW.exec`: **the first transition of CL_Set on the word RAM.**
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace SetStartW

open PhaseW

/-! ### The outcome of the case `|A| ≥ 2` -/

/-- The outcome of the case `|L| ≥ 1`, `|A| ≥ 2`. -/
def bigOut (O : MembershipOracle) {N : ℕ} (xs : SetInst N) (D : LCoset N) :
    GYield SetCoSt Req Ans :=
  if 2 ≤ (ordClasses (fun p => ser O (tripleObj xs.A xs.C p)) xs.L).length then
    iterStep (setMk N) (tripleInsts (ser O) xs) (.iterSet N (tripleInsts (ser O) xs)) 0 D
  else intrOut O xs D

/-- **The first transition of CL_Set**, with the subterms `bigOut`, `intrOut`, `eqneOut`. -/
theorem setCoStart_set_eq {O : MembershipOracle} {N : ℕ} (xs : SetInst N) (D : LCoset N) :
    setCoStart O (.set N xs D) =
      if xs.L.isEmpty = true then
        iterStep (intMk N) [liftLabel O xs.A, liftLabel O xs.C]
          (.iterInt N [liftLabel O xs.A, liftLabel O xs.C]) 0 D
      else if xs.A.card ≤ 1 then
        iterStep (intMk N) (smallList (ser O) xs) (.iterInt N (smallList (ser O) xs)) 0 D
      else bigOut O xs D :=
  rfl

variable {O : MembershipOracle}

/-! ### The codes -/

section Codes

variable (C : MembershipCode O)

/-- **The case `|A| ≥ 2`**: the keys of the canonical triples (at `sK`), the number of classes,
then `intrCode` or `tripleCode`. -/
def bigCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; ⟪phCode C (KeysP.program C (TripleKeyB.program C))⟫; sK ← φRes; sc1 ← φp3;
  coFr ← φFr;
  if sc1 < stwo then [ ⟪intrCode C⟫ ] else [ ⟪tripleCode C⟫ ] ]

/-- **Reading the request** `[4, N, →x, →Δρ]`, `x = [→L, →A, →C]`, `|L|` and `|A|`. -/
def loadCode : Code .standard (7 + rkS C) := ram[
  sone ← #1; stwo ← #2; szero ← #0;
  st ← coPa + sone; sN ← *st; st ← st + sone; sX ← *st; st ← st + sone; sD ← *st;
  sL ← *sX; st ← sX + sone; sA ← *st; st ← st + sone; sC ← *st; sLen ← *sL;
  dsA ← sA; ⟪scanCode C⟫; sCnt ← dsCnt ]

/-- **The first transition of CL_Set.** -/
def startCode : Code .standard (7 + rkS C) := ram[
  ⟪loadCode C⟫;
  if sLen = szero then [ ⟪nilCode C⟫ ] else [
    if sCnt < stwo then [ ⟪smallCode C⟫ ] else [ ⟪bigCode C⟫ ] ] ]

end Codes

/-! ### The costs -/

section Costs

variable (C : MembershipCode O)

/-- The per-entry bound of the keys of the canonical triples. -/
def tripT {N : ℕ} (xs : SetInst N) (k : ℕ) : ℕ :=
  TripleKeyB.time C N (xs.L.getD k (TransP.ent0 N)).2.2.length
    (Keys.objSize (tripleRelObj xs.A xs.C (xs.L.getD k (TransP.ent0 N))))

/-- The per-entry cells of the keys of the canonical triples. -/
def tripA {N : ℕ} (xs : SetInst N) (k : ℕ) : ℕ :=
  TripleKeyB.alloc C N (xs.L.getD k (TransP.ent0 N)).2.2.length
    (Keys.objSize (tripleRelObj xs.A xs.C (xs.L.getD k (TransP.ent0 N))))

/-- The bound of `bigCode` (instructions and cells). -/
def bigCost {N : ℕ} (xs : SetInst N) : ℕ :=
  KeysP.time (tripT C xs) xs.L.length (keyMax (tripleKeys O xs)) +
    KeysP.alloc (tripA C xs) xs.L.length + intrCost C xs + tripleCost O xs + 30

/-- **The bound charged to the first transition** of CL_Set on the instance `x` (instructions and
cells; every case is charged). -/
def startCost {N : ℕ} (xs : SetInst N) : ℕ :=
  DiagScanW.time N + 40 + nilCost C N + smallCost C xs + bigCost C xs

end Costs

/-! ### The case `|A| ≥ 2` -/

section Big

variable (C : MembershipCode O)

set_option maxHeartbeats 32000000 in
/-- **The case `|L| ≥ 1`, `|A| ≥ 2` on the word RAM**, from the context. -/
theorem big_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f) (hne : xs.L ≠ []) (hfit : Fits w (f + bigCost C xs)) :
    ∃ y, ExecWithin w (bigCode C) z y (bigCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (bigOut O xs D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bigCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  set K := tripleKeys O xs with hK
  have hc : bigCost C xs = KeysP.time (tripT C xs) xs.L.length (keyMax K) +
      KeysP.alloc (tripA C xs) xs.L.length + intrCost C xs + tripleCost O xs + 30 := rfl
  have hcl : (ordClasses (fun p => ser O (tripleObj xs.A xs.C p)) xs.L).length =
      (Keys.sortDedup K).length := length_ordClasses_eq_sortDedup _ _
  unfold bigCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  have hL₁ : SetListAt w (z₁.comap (sph C)).mem ((z₁.comap (sph C)).regs qL) xs.L f := by
    show SetListAt w z₁.mem (z₁.regs φL) xs.L f
    rw [em₁]; subst hz₁; wram_simp; exact hz.l
  have hA₁ : VSetAt w (z₁.comap (sph C)).mem ((z₁.comap (sph C)).regs qA) xs.A f := by
    show VSetAt w z₁.mem (z₁.regs φA) xs.A f
    rw [em₁]; subst hz₁; wram_simp; exact hz.a
  have hC₁ : VSetAt w (z₁.comap (sph C)).mem ((z₁.comap (sph C)).regs qC) xs.C f := by
    show VSetAt w z₁.mem (z₁.regs φC) xs.C f
    rw [em₁]; subst hz₁; wram_simp; exact hz.c
  have hb₁ : (z₁.comap (sph C)).regs qBeta = radix w := by
    show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta]
  have hh₁ : (z₁.comap (sph C)).regs qHalf = w / 2 := by
    show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half]
  wram_call (KeysP.exec C hw (TripleKeyB.program C) (z₁.comap (sph C)) (N := N) (f := f)
      (ℓ := keyMax K) (L := xs.L) (K := K) (tripT C xs) (tripA C xs)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      hL₁ (by rw [hK, tripleKeys, List.length_map]) (fun s hs => le_keyMax hs)
      (fun k hk y hyk e0 e1 e2 eb eh hyl hylo hyfit => by
        have eg : xs.L.getD k (TransP.ent0 N) = xs.L[k] := List.getD_eq_getElem _ _ hk
        have hkK : k < K.length := by rw [hK, tripleKeys, List.length_map]; exact hk
        have ek : K.getD k [] = ser O (tripleObj xs.A xs.C xs.L[k]) := by
          rw [List.getD_eq_getElem _ _ hkK]
          simp only [hK, tripleKeys, List.getElem_map]
        have hyfit' : Fits w (y.regs MapChainW.mFr + TripleKeyB.alloc C N xs.L[k].2.2.length
            (Keys.objSize (tripleRelObj xs.A xs.C xs.L[k]))) := by
          have e : tripA C xs k = TripleKeyB.alloc C N xs.L[k].2.2.length
              (Keys.objSize (tripleRelObj xs.A xs.C xs.L[k])) := by rw [tripA, eg]
          rw [← e]; exact hyfit
        obtain ⟨z', hz', hV, h1, h2, h3, h4⟩ := TripleKeyB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := xs.L) (A := xs.A) (Cs := xs.C) rfl hyk hk
          (by rw [e0]; exact (hL₁.mono_mem hyl).mono hylo)
          (by rw [e1]; exact (hA₁.mono_mem hyl).mono hylo)
          (by rw [e2]; exact (hC₁.mono_mem hyl).mono hylo)
          (eb.trans hb₁) (eh.trans hh₁) hyfit'
        have et : tripT C xs k = TripleKeyB.time C N xs.L[k].2.2.length
            (Keys.objSize (tripleRelObj xs.A xs.C xs.L[k])) := by rw [tripT, eg]
        have ea : tripA C xs k = TripleKeyB.alloc C N xs.L[k].2.2.length
            (Keys.objSize (tripleRelObj xs.A xs.C xs.L[k])) := by rw [tripA, eg]
        refine ⟨z', by rw [et]; exact hz', by rw [ek]; exact hV, h1, by rw [ea]; exact h2, h3,
          h4⟩)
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
  have hhi₁' : F₁ ≤ f + KeysP.alloc (tripA C xs) xs.L.length := by rw [← hF₁]; exact hhi₁
  have u₁low : ∀ c < f, u₁.mem c = z.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hCtx₁ : Ctx C w u₁ xs D f := hz.of_regs le_rfl u₁low (fun j hj h => by
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]) (by rw [k₁ coFr (by simp)]; subst hz₁; wram_simp [hz.fr])
  have hfin : ∀ (z₂ : Data (7 + rkS C)) (v : ℕ), z₂ = (((u₁.set sK Q).set sc1 v).set coFr F₁) →
      Ctx C w z₂ xs D F₁ ∧ WordListListAt w z₂.mem (z₂.regs sK) K F₁ ∧
      (∀ c < f, z₂.mem c = z.mem c) := by
    intro z₂ v hz₂
    have em : z₂.mem = u₁.mem := by subst hz₂; rfl
    refine ⟨hCtx₁.of_regs hlo₁' (fun c hc => by rw [em]) (fun j hj h => ?_)
      (by subst hz₂; wram_simp), ?_, fun c hc => by rw [em, u₁low c hc]⟩
    · subst hz₂
      have j1 : j ≠ sK := fun e => by subst e; simp at hj
      have j2 : j ≠ sc1 := fun e => by subst e; simp at hj
      wram_simp [j1, j2, h]
    · rw [em]; subst hz₂; wram_simp; exact hK₁'
  have htwo₁ : u₁.regs stwo = 2 := hCtx₁.two
  rw [bigOut]
  by_cases h2 : 2 ≤ (ordClasses (fun p => ser O (tripleObj xs.A xs.C p)) xs.L).length
  · have hlt : ¬ dv < 2 := by omega
    rw [ite_eq_left h2]
    wram_exec [hQ, hdv, hF₁, hlt, htwo₁]
    refine WP.name fun z₂ hz₂ => ?_
    obtain ⟨c₂, k₂, low₂⟩ := hfin z₂ _ hz₂
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := triple_exec C hw z₂ c₂ k₂ (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]
  · have hlt : dv < 2 := by omega
    rw [ite_eq_right h2]
    wram_exec [hQ, hdv, hF₁, hlt, htwo₁]
    refine WP.name fun z₂ hz₂ => ?_
    obtain ⟨c₂, -, low₂⟩ := hfin z₂ _ hz₂
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := intr_exec C hw z₂ c₂ hne (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]

end Big

/-! ### Reading the request -/

section Load

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **Reading the request** `.set N x D` at `coPa`: the context, `|A|` in `sCnt`. -/
theorem load_exec {w : ℕ} (x : Data (7 + rkS C)) {f P N : ℕ} {xs : SetInst N} {D : LCoset N}
    (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hq : CoReqAt w x.mem P (.set N xs D) f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (loadCode C) x y (DiagScanW.time N + 20) ∧ Ctx C w y xs D f ∧
      y.regs sCnt = xs.A.card ∧ y.mem = x.mem ∧
      ∀ j : Fin (7 + rkS C), j.val < 7 → y.regs j = x.regs j := by
  have hq₀ := hq
  obtain ⟨hPf, -, hN, hX, hD⟩ := hq₀
  obtain ⟨Px, hPx⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  have hX' : SetInstAt w x.mem Px xs f := by rw [← hPx]; exact hX
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  have hN' : x.mem (P + 1) = N := hN
  obtain ⟨hPxf, hL, hA, hC⟩ := hX'
  obtain ⟨Pl, hPl⟩ : ∃ v, x.mem Px = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.mem (Px + 1) = v := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ v, x.mem (Px + 2) = v := ⟨_, rfl⟩
  rw [hPl] at hL
  rw [hPa] at hA
  rw [hPc] at hC
  have hLlen : x.mem Pl = xs.L.length := hL.2.1
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  have fX : Fits w (Px + 2) := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have eo : ∀ j : Fin (7 + rkS C), j.val < 64 → ∀ k : Fin 12, s12 C k ≠ j :=
    fun j hj k => sb_ne C _ k j hj
  unfold loadCode
  wram_exec [hP, hN', hPx, hPd, hPl, hPa, hPc, hLlen]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (DiagScanW.exec (z₁.comap (s12 C)) (N := N) (A := xs.A) (f := f)
      (by show VSetAt w z₁.mem (z₁.regs dsA) xs.A f
          have e : z₁.regs dsA = Pa := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      hfit)
    renamed (sb_injective C _) with u₁ ⟨⟨hc₁, -, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkS C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => sb_ne C _ l j hj
  have hc₁' : u₁.regs dsCnt = xs.A.card := hc₁
  have hmem₁' : u₁.mem = x.mem := by rw [← em₁]; exact hmem₁
  wram_exec [hc₁']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp, by wram_simp [hmem₁'],
    fun j hj => ?_⟩
  · wram_simp; rw [k₁ coPa (by simp), hmem₁']; subst hz₁; wram_simp [eo coPa (by simp), hP]
    exact hq
  · wram_simp; rw [k₁ sN (by simp)]; subst hz₁; wram_simp [eo sN (by simp)]
  · wram_simp; rw [k₁ sL (by simp), hmem₁']; subst hz₁; wram_simp [eo sL (by simp)]; exact hL
  · wram_simp; rw [k₁ sA (by simp), hmem₁']; subst hz₁; wram_simp [eo sA (by simp)]; exact hA
  · wram_simp; rw [k₁ sC (by simp), hmem₁']; subst hz₁; wram_simp [eo sC (by simp)]; exact hC
  · wram_simp; rw [k₁ sD (by simp), hmem₁']; subst hz₁; wram_simp [eo sD (by simp)]; exact hD'
  · wram_simp; rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [eo coBeta (by simp), hbeta]
  · wram_simp; rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [eo coHalf (by simp), hhalf]
  · wram_simp; rw [k₁ coFr (by simp)]; subst hz₁; wram_simp [eo coFr (by simp), hf]
  · wram_simp; rw [k₁ sone (by simp)]; subst hz₁; wram_simp [eo sone (by simp)]
  · wram_simp; rw [k₁ stwo (by simp)]; subst hz₁; wram_simp [eo stwo (by simp)]
  · wram_simp; rw [k₁ szero (by simp)]; subst hz₁; wram_simp [eo szero (by simp)]
  · wram_simp; rw [k₁ sLen (by simp)]; subst hz₁; wram_simp [eo sLen (by simp)]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp [eo j (by omega)]

end Load

/-! ### The first transition -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The first transition of CL_Set on the word RAM** (refines `setCoStart O`, `O` the oracle of
`C`), as a contract in the shape of `ProcTrans`: with the request `.set N x D` at `coPa`
(`CoReqAt`) below the frontier `f`, `radix w` in `coBeta`, `w / 2` in `coHalf`, and
`f + startCost C x` fitting a word, the program writes the outcome record of
`setCoStart O (.set N x D)` (states as `setStateRep O`) at the address in `coRes`, within
`startCost C x` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + rkS C)) {f N : ℕ} {xs : SetInst N}
    {D : LCoset N} (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hf : x.regs coFr = f) (hq : CoReqAt w x.mem (x.regs coPa) (.set N xs D) f)
    (hfit : Fits w (f + startCost C xs)) :
    CitedRun w (startCode C) x coFr [coEnv, coBeta, coHalf] f (startCost C xs)
      fun y => GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (setCoStart O (.set N xs D)) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  rw [hP] at hq
  have hc : startCost C xs =
      DiagScanW.time N + 40 + nilCost C N + smallCost C xs + bigCost C xs := rfl
  obtain ⟨y₁, hy₁, c₁, cnt₁, m₁, r₁⟩ :=
    load_exec C x hf hP hbeta hhalf hq (hfit.of_le (by omega))
  have hkeep : ∀ y : Data (7 + rkS C), (∀ j : Fin (7 + rkS C), j.val < 5 →
      y.regs j = y₁.regs j) → ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro y hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rw [hy _ (by simp), r₁ _ (by simp)]
  have hlen := c₁.len
  have hzero := c₁.zero
  have htwo := c₁.two
  unfold CitedRun startCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  rw [setCoStart_set_eq]
  by_cases h0 : xs.L.isEmpty = true
  · have hl0 : xs.L.length = 0 := by
      rw [List.isEmpty_iff] at h0; rw [h0, List.length_nil]
    rw [ite_eq_left h0]
    wram_exec [hlen, hl0, hzero]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hk₂⟩ := nil_exec C hw y₁ c₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
      fun c hc' => by rw [hmem₂ c hc', m₁], hkeep y₂ hk₂⟩
  · have hne : xs.L ≠ [] := fun h => h0 (List.isEmpty_iff.2 h)
    have hl0 : ¬ xs.L.length = 0 := fun h => hne (List.length_eq_zero_iff.1 h)
    rw [ite_eq_right h0]
    by_cases h1 : xs.A.card ≤ 1
    · have hlt : xs.A.card < 2 := by omega
      rw [ite_eq_left h1]
      wram_exec [hlen, hl0, hzero, cnt₁, htwo, hlt]
      obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hk₂⟩ :=
        small_exec C hw y₁ c₁ (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
        fun c hc' => by rw [hmem₂ c hc', m₁], hkeep y₂ hk₂⟩
    · have hlt : ¬ xs.A.card < 2 := by omega
      rw [ite_eq_right h1]
      wram_exec [hlen, hl0, hzero, cnt₁, htwo, hlt]
      obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hk₂⟩ :=
        big_exec C hw y₁ c₁ hne (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
        fun c hc' => by rw [hmem₂ c hc', m₁], hkeep y₂ hk₂⟩

end Main

end SetStartW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
