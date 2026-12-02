import ShortestVectorLIP.WordRAM.SW19.CoSetStart6

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 4 (M9, W5)

The subcases of the case "(D), intransitive, all `A_{i,1}` equal" of `clSet` (`eqStep`). It proves
no numbered statement of [SW19] or of the paper.

* `CoSet.SingleP C`: one instance `⟨L, A', C'⟩` (`A'` at `qX`, `C'` at `qY`): the array `[1, →L]`,
  the instance (`RecsW`), the iterated CL_Set instance on it (`IterStepW 4 1`). The subcases
  `s = t` (`eqInstT`) and `s = 1` (`eqInstOne`).
* `CoSet.EqMixP C`: the subcase `1 < s < t`: from the bundles (at `qL`, a `SetListListAt`), `A ∖ A₁`
  (at `qA`), `A₁ ∪ C` (at `qC`) and `A₁` (at `qX`): the bundle instances `eqBundleInst` (`RecsW`),
  the cosets `Γ_b = eqGamma b` (`MapRevW GammaB`), the first request and the frame of kind `4`
  (`CollStartW 4`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

open PhaseW

/-! ### One instance -/

namespace SingleP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **One instance** `⟨L, A', C'⟩` and the iterated CL_Set instance on it. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; pzero ← #0; p1 ← qFr; *p1 ← pone; pt ← p1 + pone; *pt ← qL; pt ← pt + pone;
  qFr ← pt;
  rcPq ← p1; rcPa ← qX; rcPb ← qY; rcFr ← qFr; ⟪recsCode C⟫; p2 ← rcRes; qFr ← rcFr;
  itN ← qN; itXs ← p2; itIdx ← pzero; itD ← qD; itFr ← qFr; ⟪iterCode C 4 1⟫; qRes ← itRes;
  qFr ← itFr ]

/-- The instruction bound. -/
def time : ℕ := RecsW.time 1 + IterStepW.time + 40

/-- The cells allocated. -/
def alloc : ℕ := 2 + RecsW.alloc 1 + IterStepW.alloc

set_option maxHeartbeats 16000000 in
/-- **One instance on the word RAM**: the outcome record of the iterated CL_Set instance on
`[⟨L, A', C'⟩]` with `Δρ`. -/
theorem exec {w : ℕ} (x : Data (64 + bkP C)) {N f : ℕ} {L : List (LCoset N × LCoset N)}
    {A' C' : Finset (Fin N)} {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hL : SetListAt w x.mem (x.regs qL) L f) (hA : VSetAt w x.mem (x.regs qX) A' f)
    (hC : VSetAt w x.mem (x.regs qY) C' f) (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program C) x y time ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (iterStep (setMk N) [⟨L, A', C'⟩] (.iterSet N [⟨L, A', C'⟩]) 0 D) (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qX = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qY = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  rw [hDp] at hD
  have hal : alloc = 2 + RecsW.alloc 1 + IterStepW.alloc := rfl
  have hra : RecsW.alloc 1 = 5 := rfl
  have hia : IterStepW.alloc = 12 := rfl
  have hra' : RecsW.alloc [L].length = 5 := rfl
  have f2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨-, -, -, -, -, -, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := roles C
  unfold program
  wram_exec [hLp, hAp, hCp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have hlow₁ : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by
    have c1 : c ≠ f := by omega
    have c2 : c ≠ f + 1 := by omega
    subst hz₁; wram_simp [c1, c2]
  have hbs : SetListListAt w z₁.mem f [L] (f + 1 + 1) := by
    have e0 : z₁.mem f = 1 := by subst hz₁; wram_simp
    have e1 : z₁.mem (f + 1 + 0) = Lp := by subst hz₁; wram_simp
    refine ⟨by simp, by rw [e0]; rfl, fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    rw [e1]
    exact (hL.mono_mem hlow₁).mono (by omega)
  wram_call (RecsW.exec (z₁.comap (b16 C)) (N := N) (f := f + 1 + 1) (bs := [L]) (A' := A')
      (C' := C')
      (by show z₁.regs rcFr = _; subst hz₁; wram_simp)
      (by show SetListListAt w z₁.mem (z₁.regs rcPq) [L] _
          have e : z₁.regs rcPq = f := by subst hz₁; wram_simp
          rw [e]; exact hbs)
      (by show VSetAt w z₁.mem (z₁.regs rcPa) A' _
          have e : z₁.regs rcPa = Ap := by subst hz₁; wram_simp
          rw [e]; exact (hA.mono_mem hlow₁).mono (by omega))
      (by show VSetAt w z₁.mem (z₁.regs rcPb) C' _
          have e : z₁.regs rcPb = Cp := by subst hz₁; wram_simp
          rw [e]; exact (hC.mono_mem hlow₁).mono (by omega))
      (hfit.of_le (by rw [hra']; omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hI₂, hfr₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₁.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hres₂' : u₂.regs rcRes = f + 1 + 1 := hres₂
  have hfr₂' : u₂.regs rcFr = f + 1 + 1 + RecsW.alloc 1 := hfr₂
  have hI₂' : SetInstListAt w u₂.mem (f + 1 + 1) [⟨L, A', C'⟩] (f + 1 + 1 + RecsW.alloc 1) := by
    have := hI₂
    rw [hfr₂'] at this
    simpa using this
  have u₂low : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [hmem₂ c (by omega), hlow₁ c hc]
  have u₂N : u₂.regs qN = N := by rw [k₂ qN (by simp)]; subst hz₁; wram_simp [hN]
  have u₂D : u₂.regs qD = Dp := by rw [k₂ qD (by simp)]; subst hz₁; wram_simp [hDp]
  have u₂zero : u₂.regs pzero = 0 := by rw [k₂ pzero (by simp)]; subst hz₁; wram_simp
  wram_exec [hres₂', hfr₂', u₂N, u₂D, u₂zero]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  obtain ⟨hs1, hs2⟩ := IterStepW.set_hyps (O := O) (w := w) [(⟨L, A', C'⟩ : SetInst N)] D
  wram_call (IterStepW.exec (O := O) 4 1 (by omega) (by omega) (z₃.comap (b16 C))
      (f := f + 1 + 1 + RecsW.alloc 1) (i := 0) (mk := setMk N)
      (xs := [(⟨L, A', C'⟩ : SetInst N)]) (emb := SetCoSt.iterSet N [⟨L, A', C'⟩]) (Λ := D)
      (fun m q f => SetInstListAt w m q [(⟨L, A', C'⟩ : SetInst N)] f)
      (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hs1 hs2
      (by show z₃.regs itFr = _; subst hz₃; wram_simp)
      (by show z₃.regs itN = N; subst hz₃; wram_simp)
      (by show SetInstListAt w z₃.mem (z₃.regs itXs) _ _
          have e : z₃.regs itXs = f + 1 + 1 := by subst hz₃; wram_simp
          rw [em₃, e]; exact hI₂')
      (by show z₃.regs itIdx = 0; subst hz₃; wram_simp)
      (by show LCosetAt w z₃.mem (z₃.regs itD) D _
          have e : z₃.regs itD = Dp := by subst hz₃; wram_simp
          rw [em₃, e]
          exact (hD.mono_mem fun c hc => u₂low c hc).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hY₃, hlo₃, hhi₃, hmem₃⟩, hframe₃⟩
  have hY₃' : GYieldAt coRep (setStateRep O) w u₃.mem (u₃.regs itRes)
      (iterStep (setMk N) [⟨L, A', C'⟩] (.iterSet N [⟨L, A', C'⟩]) 0 D) (u₃.regs itFr) := hY₃
  have hlo₃' : f + 1 + 1 + RecsW.alloc 1 ≤ u₃.regs itFr := hlo₃
  have hhi₃' : u₃.regs itFr ≤ f + 1 + 1 + RecsW.alloc 1 + IterStepW.alloc := hhi₃
  have ht : RecsW.time [L].length = RecsW.time 1 := rfl
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hY₃', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩
  wram_simp
  rw [hmem₃ c (by omega), em₃, u₂low c hc]

end SingleP

/-! ### The subcase `1 < s < t` -/

namespace EqMixP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The subcase `1 < s < t`**: the bundle instances, the cosets `Γ_b`, the first request and the
frame of kind `4`. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; pzero ← #0;
  rcPq ← qL; rcPa ← qA; rcPb ← qC; rcFr ← qFr; ⟪recsCode C⟫; p2 ← rcRes; qFr ← rcFr;
  pt ← *qL; mpN ← pt; mpE0 ← qL; mpE1 ← qC; mpBeta ← qBeta; mpHalf ← qHalf; mpFr ← qFr;
  ⟪mapCode C (GammaB.program C)⟫; p3 ← mpOut; qFr ← mpFr;
  csR ← qR; csBis ← p2; csX ← p3; csY ← qX; csN ← qN; csD ← qD; csFr ← qFr; ⟪collCode C 4⟫;
  qRes ← csRes; qFr ← csFr ]

/-- The per-bundle bound of the map loop. -/
def tG {N : ℕ} (bs : List (List (LCoset N × LCoset N))) (k : ℕ) : ℕ :=
  GammaB.time C N (firstPair (bs.getD k [])).2.2.length

/-- The per-bundle cells of the map loop. -/
def aG {N : ℕ} (bs : List (List (LCoset N × LCoset N))) (k : ℕ) : ℕ :=
  LiftRestrW.alloc C N (firstPair (bs.getD k [])).2.2.length

/-- The instruction bound. -/
def time {N : ℕ} (bs : List (List (LCoset N × LCoset N))) : ℕ :=
  RecsW.time bs.length + MapRevW.time (tG C bs) bs.length + CollStartW.time + 60

/-- The cells allocated. -/
def alloc {N : ℕ} (bs : List (List (LCoset N × LCoset N))) : ℕ :=
  RecsW.alloc bs.length + MapRevW.alloc (aG C bs) bs.length + 1 + CollStartW.alloc

set_option maxHeartbeats 32000000 in
/-- **The subcase `1 < s < t` on the word RAM**, for nonempty bundles `bs` (at `qL`): the outcome
record of the start of the collection of kind `4`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} (hf : x.regs qFr = f)
    (hN : x.regs qN = N) (hR : CoReqAt w x.mem (x.regs qR) (.set N xs D) f)
    (hbs : SetListListAt w x.mem (x.regs qL) bs f)
    (hA2 : VSetAt w x.mem (x.regs qA) (xs.A \ eqA1 minOrbit xs) f)
    (hB : VSetAt w x.mem (x.regs qC) (eqA1 minOrbit xs ∪ xs.C) f)
    (hA1 : VSetAt w x.mem (x.regs qX) (eqA1 minOrbit xs) f)
    (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hbeta : x.regs qBeta = radix w) (hhalf : x.regs qHalf = w / 2)
    (hbs0 : 0 < bs.length) (hbne : ∀ k (hk : k < bs.length), bs[k] ≠ [])
    (hfit : Fits w (f + alloc C bs)) :
    ∃ y, ExecWithin w (program C) x y (time C bs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (collectStep (bs.map fun b => setMk N (eqBundleInst minOrbit xs b) D)
          (.eqMix N xs D bs) (setEqFin O xs D bs) 0 []) (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc C bs ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Rp, hRp⟩ : ∃ v, x.regs qR = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨A2p, hA2p⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Bp, hBp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  obtain ⟨A1p, hA1p⟩ : ∃ v, x.regs qX = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  rw [hRp] at hR
  rw [hQ] at hbs
  rw [hA2p] at hA2
  rw [hBp] at hB
  rw [hA1p] at hA1
  rw [hDp] at hD
  set Gs := bs.map (eqGamma minOrbit (liftRestr O) xs) with hGs
  rw [collectStep_zero (by simpa using hbs0)]
  have hal : alloc C bs = RecsW.alloc bs.length + MapRevW.alloc (aG C bs) bs.length + 1 +
      CollStartW.alloc := rfl
  have hca : CollStartW.alloc = 15 := rfl
  have hra : RecsW.alloc bs.length = 4 * bs.length + 1 := rfl
  have hQf : Q + 1 + bs.length ≤ f := hbs.1
  have hQc : x.mem Q = bs.length := hbs.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38,
    g39, g40, g41, g42⟩ := roles4 C
  unfold program
  wram_exec [hQ, hA2p, hBp, hf]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = x.mem := by subst hz₂; rfl
  -- the bundle instances
  wram_call (RecsW.exec (z₂.comap (b16 C)) (N := N) (f := f) (bs := bs)
      (A' := xs.A \ eqA1 minOrbit xs) (C' := eqA1 minOrbit xs ∪ xs.C)
      (by show z₂.regs rcFr = f; subst hz₂; wram_simp)
      (by show SetListListAt w z₂.mem (z₂.regs rcPq) bs f
          have e : z₂.regs rcPq = Q := by subst hz₂; wram_simp
          rw [em₂, e]; exact hbs)
      (by show VSetAt w z₂.mem (z₂.regs rcPa) _ f
          have e : z₂.regs rcPa = A2p := by subst hz₂; wram_simp
          rw [em₂, e]; exact hA2)
      (by show VSetAt w z₂.mem (z₂.regs rcPb) _ f
          have e : z₂.regs rcPb = Bp := by subst hz₂; wram_simp
          rw [em₂, e]; exact hB)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hI₂, hfr₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hres₂' : u₂.regs rcRes = f := hres₂
  have hfr₂' : u₂.regs rcFr = f + RecsW.alloc bs.length := hfr₂
  have hI₂' : SetInstListAt w u₂.mem f (bs.map (eqBundleInst minOrbit xs))
      (f + RecsW.alloc bs.length) := by rw [← hfr₂']; exact hI₂
  have u₂low : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂Q : u₂.regs qL = Q := by rw [k₂ qL (by simp)]; subst hz₂; wram_simp [hQ]
  have u₂B : u₂.regs qC = Bp := by rw [k₂ qC (by simp)]; subst hz₂; wram_simp [hBp]
  have u₂beta : u₂.regs qBeta = radix w := by
    rw [k₂ qBeta (by simp)]; subst hz₂; wram_simp [hbeta]
  have u₂half : u₂.regs qHalf = w / 2 := by
    rw [k₂ qHalf (by simp)]; subst hz₂; wram_simp [hhalf]
  have u₂mQ : u₂.mem Q = bs.length := by rw [u₂low Q (by omega), hQc]
  set F₂ := f + RecsW.alloc bs.length with hF₂
  -- the cosets `Γ_b`
  wram_exec [hres₂', hfr₂', u₂Q, u₂B, u₂mQ, u₂beta, u₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (MapRevW.exec (GammaB.program C) (z₃.comap (bmap C)) (n := bs.length) (f₀ := F₂)
      (fun k m p f => LCosetAt w m p (Gs.getD k (1, [])) f) (tG C bs) (aG C bs)
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = Q := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]
          show z₃.regs mpE0 = Q
          subst hz₃; wram_simp
        have e1 : y.regs MapChainW.mE1 = Bp := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]
          show z₃.regs mpE1 = Bp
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
        have hbk : bs.getD k [] = bs[k] := List.getD_eq_getElem _ _ hk
        obtain ⟨z, hz, hV, h1, h2, h3, h4⟩ := GammaB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (bs := bs) (B := eqA1 minOrbit xs ∪ xs.C) rfl
          hyk hk (hbne k hk)
          (by rw [e0]; exact (hbs.mono_mem fun c hc => by
            rw [hyl c (by omega), u₂low c hc]).mono (by omega))
          (by rw [e1]; exact (hB.mono_mem fun c hc => by
            rw [hyl c (by omega), u₂low c hc]).mono (by omega))
          eb eh (by have := hyfit; unfold aG at this; rw [hbk] at this; exact this)
        refine ⟨z, ?_, ?_, h1, by unfold aG; rw [hbk]; exact h2, h3, h4⟩
        · have e : tG C bs k = GammaB.time C N (firstPair bs[k]).2.2.length := by
            unfold tG; rw [hbk]
          rw [e]; exact hz
        · have e : Gs.getD k (1, []) = liftRestr O (firstPair bs[k]).2 (eqA1 minOrbit xs ∪ xs.C) := by
            rw [List.getD_eq_getElem _ _ (by simpa [hGs] using hk), List.getElem_map]; rfl
          rw [e]; exact hV)
      (by show z₃.regs mpFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs mpN = bs.length; subst hz₃; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hlo₃, hcnt₃, harr₃, hend₃, hhi₃, hmem₃, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => pb_ne C _ l j hj
  obtain ⟨Gp, hGp⟩ : ∃ v, u₃.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs mpFr = v := ⟨_, rfl⟩
  have hlo₃' : F₂ ≤ Gp := by rw [← hGp]; exact hlo₃
  have hend₃' : Gp + 1 + bs.length = F₃ := by rw [← hGp, ← hF₃]; exact hend₃
  have hhi₃' : F₃ ≤ F₂ + MapRevW.alloc (aG C bs) bs.length := by rw [← hF₃]; exact hhi₃
  have hGs₃ : LCosetListAt w u₃.mem Gp Gs F₃ := by
    refine lcosetListAt_of_arr (by simp only [hGs, List.length_map]; omega)
      (by rw [← hGp]; simpa [hGs] using hcnt₃) fun i hi => ?_
    have := harr₃ i (by simpa [hGs] using hi)
    rw [hGp, hF₃] at this
    exact this
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃R : u₃.regs qR = Rp := by
    rw [k₃ qR (by simp)]; subst hz₃; wram_simp; rw [k₂ qR (by simp)]; subst hz₂; wram_simp [hRp]
  have u₃N : u₃.regs qN = N := by
    rw [k₃ qN (by simp)]; subst hz₃; wram_simp; rw [k₂ qN (by simp)]; subst hz₂; wram_simp [hN]
  have u₃D : u₃.regs qD = Dp := by
    rw [k₃ qD (by simp)]; subst hz₃; wram_simp; rw [k₂ qD (by simp)]; subst hz₂; wram_simp [hDp]
  have u₃A1 : u₃.regs qX = A1p := by
    rw [k₃ qX (by simp)]; subst hz₃; wram_simp; rw [k₂ qX (by simp)]; subst hz₂
    wram_simp [hA1p]
  have u₃p2 : u₃.regs p2 = f := by
    rw [k₃ p2 (by simp)]; subst hz₃; wram_simp [hres₂']
  have hlowF : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), u₂low c hc]
  have hbi : SetInstAt w u₃.mem (u₃.mem (f + 1)) (eqBundleInst minOrbit xs bs[0]) F₃ := by
    have := hI₂'.2.2 0 (by simpa using hbs0)
    rw [u₃low _ (by have := hI₂'.1; simp at this; omega)]
    simp only [List.getElem_map, Nat.add_zero] at this
    exact (this.mono_mem fun c hc => u₃low c hc).mono (by omega)
  -- the first request and the frame of kind 4
  wram_exec [hGp, hF₃, u₃R, u₃N, u₃D, u₃p2, u₃A1]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (CollStartW.exec (O := O) 4 (by omega) (z₄.comap (b16 C)) (f := F₃)
      (Bi := u₃.mem (f + 1)) (rqv := setMk N (eqBundleInst minOrbit xs bs[0]) D)
      (st := .eqMix N xs D bs 0 [])
      (by show z₄.regs csFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs csBis + 1 < F₃
          have e : z₄.regs csBis = f := by subst hz₄; wram_simp
          rw [e]; have := hI₂'.1; simp at this; omega)
      (by show z₄.mem (z₄.regs csBis + 1) = _
          have e : z₄.regs csBis = f := by subst hz₄; wram_simp
          rw [e, em₄])
      (fun m p F' hp hF' hm h0 h1 h2 h3 => by
        subst p F'
        refine ⟨by unfold CollStartW.alloc; omega, h0, ?_, ?_, ?_⟩
        · rw [h1]
          show z₄.regs csN = N; subst hz₄; wram_simp
        · show SetInstAt w m (m (F₃ + 2)) (eqBundleInst minOrbit xs bs[0]) (F₃ + CollStartW.alloc)
          rw [h2]
          exact (hbi.mono_mem fun c hc => by
            rw [hm c hc]; show z₄.mem c = _; rw [em₄]).mono (by omega)
        · show LCosetAt w m (m (F₃ + 3)) D (F₃ + CollStartW.alloc)
          rw [h3]
          have e : (z₄.comap (b16 C)).regs CollStartW.pD = Dp := by
            show z₄.regs csD = Dp; subst hz₄; wram_simp
          rw [e]
          exact (hD.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, hlowF c hc]).mono (by omega))
      (fun m p F' hp hF' hm h0 h1 h2 h3 h4 h6 h7 => by
        subst p F'
        refine ⟨by unfold CollStartW.alloc; omega, h0, h1, ?_, ?_, h4, hbs0, rfl, trivial, ?_, ?_⟩
        · rw [h2]
          have e : (z₄.comap (b16 C)).regs CollStartW.pr = Rp := by
            show z₄.regs csR = Rp; subst hz₄; wram_simp
          rw [e]
          exact (hR.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, hlowF c hc]).mono (by omega)
        · rw [h3]
          have e : (z₄.comap (b16 C)).regs CollStartW.pbis = f := by
            show z₄.regs csBis = f; subst hz₄; wram_simp
          rw [e]
          exact (hI₂'.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, u₃low c hc]).mono (by omega)
        · rw [h6]
          have e : (z₄.comap (b16 C)).regs CollStartW.pX = Gp := by
            show z₄.regs csX = Gp; subst hz₄; wram_simp
          rw [e]
          exact (hGs₃.mono_mem fun c hc => by
            rw [hm c hc]; show z₄.mem c = _; rw [em₄]).mono (by omega)
        · rw [h7]
          have e : (z₄.comap (b16 C)).regs CollStartW.pY = A1p := by
            show z₄.regs csY = A1p; subst hz₄; wram_simp
          rw [e]
          exact (hA1.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, hlowF c hc]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₄ ⟨⟨hY₄, hfr₄, hmem₄⟩, hframe₄⟩
  have hY₄' : GYieldAt coRep (setStateRep O) w u₄.mem (u₄.regs csRes)
      (.call (setMk N (eqBundleInst minOrbit xs bs[0]) D) (.eqMix N xs D bs 0 []))
      (u₄.regs csFr) := hY₄
  have hfr₄' : u₄.regs csFr = F₃ + CollStartW.alloc := hfr₄
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩
  · wram_simp
    simp only [List.getElem_map]
    exact hY₄'
  · wram_simp
    rw [hmem₄ c (by omega), em₄, hlowF c hc]

end EqMixP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
