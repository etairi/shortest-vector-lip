import ShortestVectorLIP.WordRAM.SW19.CoSetStart10

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 7 (M9, W5)

The transitive case of `clSet` (`transStep`): the start of the collection of kind `3`. It proves no
numbered statement of [SW19] or of the paper.

* `CoSet.TransP C`: `B = transB half x = half Θ₀ A` (`HalfW`), the branches of every entry
  (`MapRevW BranchesB`), the pairs `transBr` (`FlatBrW`, `brPairs_map`), their keys `transKey`
  (`MapRevW RestrKeyB`), the bundles `transBundles` (`BundlesW`), the instances `transInsts`
  (`RecsW`) and the first request (`TransStartW`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace PhaseW

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `HalfW.pD` in the bank. -/
abbrev hPd : Fin (64 + bkP C) := b30 C HalfW.pD
/-- `HalfW.pA` in the bank. -/
abbrev hPa : Fin (64 + bkP C) := b30 C HalfW.pA
/-- `HalfW.frontier` in the bank. -/
abbrev hFr : Fin (64 + bkP C) := b30 C HalfW.frontier
/-- `HalfW.res` in the bank. -/
abbrev hRes : Fin (64 + bkP C) := b30 C HalfW.res
/-- `FlatBrW.pL` in the bank. -/
abbrev fbL : Fin (64 + bkP C) := pb C (le_24 C) FlatBrW.pL
/-- `FlatBrW.pB` in the bank. -/
abbrev fbB : Fin (64 + bkP C) := pb C (le_24 C) FlatBrW.pB
/-- `FlatBrW.frontier` in the bank. -/
abbrev fbFr : Fin (64 + bkP C) := pb C (le_24 C) FlatBrW.frontier
/-- `FlatBrW.res` in the bank. -/
abbrev fbRes : Fin (64 + bkP C) := pb C (le_24 C) FlatBrW.res
/-- `TransStartW.pq` in the bank. -/
abbrev tsPq : Fin (64 + bkP C) := b40 C TransStartW.pq
/-- `TransStartW.pys` in the bank. -/
abbrev tsPys : Fin (64 + bkP C) := b40 C TransStartW.pys
/-- `TransStartW.dg` in the bank. -/
abbrev tsDg : Fin (64 + bkP C) := b40 C TransStartW.dg
/-- `TransStartW.frontier` in the bank. -/
abbrev tsFr : Fin (64 + bkP C) := b40 C TransStartW.frontier
/-- `TransStartW.res` in the bank. -/
abbrev tsRes : Fin (64 + bkP C) := b40 C TransStartW.res

end Roles

theorem roles7 (C : MembershipCode O) :
    (hPd (C := C)) ≠ hPa ∧ (hPd (C := C)) ≠ hFr ∧ (hPa (C := C)) ≠ hFr ∧
    (fbL (C := C)) ≠ fbB ∧ (fbL (C := C)) ≠ fbFr ∧ (fbB (C := C)) ≠ fbFr ∧
    (tsPq (C := C)) ≠ tsPys ∧ (tsPq (C := C)) ≠ tsDg ∧ (tsPq (C := C)) ≠ tsFr ∧
    (tsPys (C := C)) ≠ tsDg ∧ (tsPys (C := C)) ≠ tsFr ∧ (tsDg (C := C)) ≠ tsFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [pb] at this

section Codes

variable (C : MembershipCode O)

/-- `HalfW` in the bank. -/
def halfCode : Code .standard (64 + bkP C) := HalfW.program.rename (b30 C)
/-- `FlatBrW` in the bank. -/
def fbCode : Code .standard (64 + bkP C) := FlatBrW.program.rename (pb C (le_24 C))
/-- `TransStartW` in the bank. -/
def tsCode : Code .standard (64 + bkP C) := TransStartW.program.rename (b40 C)

end Codes

end PhaseW

open PhaseW

/-! ### The transitive case -/

namespace TransP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The transitive case**: the half, the branches, the pairs, their keys, the bundles, the
instances, the first request. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; ptwo ← #2;
  pt ← qL + ptwo; pt ← *pt; hPd ← pt; hPa ← qA; hFr ← qFr; ⟪halfCode C⟫; p1 ← hRes;
  qFr ← hFr;
  pt ← *qL; mpN ← pt; mpE0 ← qL; mpE1 ← p1; mpBeta ← qBeta; mpHalf ← qHalf; mpFr ← qFr;
  ⟪mapCode C (BranchesB.program C)⟫; p2 ← mpOut; qFr ← mpFr;
  fbL ← qL; fbB ← p2; fbFr ← qFr; ⟪fbCode C⟫; p3 ← fbRes; qFr ← fbFr;
  pt ← *p3; mpN ← pt; mpE0 ← p3; mpE1 ← qC; mpBeta ← qBeta; mpHalf ← qHalf; mpFr ← qFr;
  ⟪mapCode C (RestrKeyB.program C)⟫; p4 ← mpOut; qFr ← mpFr;
  ocPe ← p3; ocPk ← p4; ocFr ← qFr; ⟪buCode C⟫; p5 ← ocRes; qFr ← ocFr;
  rcPq ← p5; rcPa ← qA; rcPb ← qC; rcFr ← qFr; ⟪recsCode C⟫; p6 ← rcRes; qFr ← rcFr;
  tsPq ← qR; tsPys ← p6; tsDg ← qN; tsFr ← qFr; ⟪tsCode C⟫; qRes ← tsRes; qFr ← tsFr ]

/-- The default entry. -/
abbrev ent0 (N : ℕ) : LCoset N × LCoset N := ((1, []), (1, []))

/-- The per-entry bound of the branch loop. -/
def tB {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) (k : ℕ) : ℕ :=
  BranchesB.time C N (L.getD k (ent0 N)).2.2.length (BranchesB.ell (L.getD k (ent0 N)).2 B)

/-- The per-entry cells of the branch loop. -/
def aB {N : ℕ} (L : List (LCoset N × LCoset N)) (B : Finset (Fin N)) (k : ℕ) : ℕ :=
  BranchesW.alloc C N (L.getD k (ent0 N)).2.2.length (BranchesB.ell (L.getD k (ent0 N)).2 B)

/-- The instruction bound, for the instance `x` and `B = transB half x`. -/
def time {N : ℕ} (xs : SetInst N) (B : Finset (Fin N)) : ℕ :=
  HalfW.time N + MapRevW.time (tB C xs.L B) xs.L.length +
    FlatBrW.time xs.L.length (transBr (branches O) B xs).length +
    MapRevW.time (EqCommonP.tR C (transBr (branches O) B xs) xs.C)
      (transBr (branches O) B xs).length +
    BundlesW.time (transBr (branches O) B xs).length
      (keyMax ((transBr (branches O) B xs).map (transKey (liftRestr O) (ser O) xs))) +
    RecsW.time (transBundles (branches O) half (liftRestr O) (ser O) xs).length +
    TransStartW.time N + 80

/-- The cells allocated. -/
def alloc {N : ℕ} (xs : SetInst N) (B : Finset (Fin N)) : ℕ :=
  HalfW.alloc N + MapRevW.alloc (aB C xs.L B) xs.L.length + 1 +
    (2 * (transBr (branches O) B xs).length + 1) +
    MapRevW.alloc (EqCommonP.aR C (transBr (branches O) B xs) xs.C)
      (transBr (branches O) B xs).length + 1 +
    BundlesW.alloc (transBr (branches O) B xs).length +
    RecsW.alloc (transBundles (branches O) half (liftRestr O) (ser O) xs).length +
    TransStartW.alloc N

set_option maxHeartbeats 64000000 in
/-- **The transitive case on the word RAM**, for nonempty `L`: the outcome record of the start of
the collection of kind `3` (`setCoStart`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hR : CoReqAt w x.mem (x.regs qR) (.set N xs D) f)
    (hL : SetListAt w x.mem (x.regs qL) xs.L f) (hA : VSetAt w x.mem (x.regs qA) xs.A f)
    (hC : VSetAt w x.mem (x.regs qC) xs.C f)
    (hbeta : x.regs qBeta = radix w) (hhalf : x.regs qHalf = w / 2) (hne : xs.L ≠ [])
    (hfit : Fits w (f + alloc C xs (transB half xs))) :
    ∃ y, ExecWithin w (program C) x y (time C xs (transB half xs)) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (collectStep ((transInsts (branches O) half (liftRestr O) (ser O) xs).map
            fun y => setMk N y D)
          (.trans N xs D (transInsts (branches O) half (liftRestr O) (ser O) xs))
          (setTransFin O xs D) 0 []) (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc C xs (transB half xs) ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Rp, hRp⟩ : ∃ v, x.regs qR = v := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  rw [hRp] at hR
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  set B := transB half xs with hB
  set Bs := xs.L.map fun p => branches O p.2 B with hBs
  set TB := transBr (branches O) B xs with hTB
  set tkey := transKey (liftRestr O) (ser O) xs with htkey
  set tbs := transBundles (branches O) half (liftRestr O) (ser O) xs with htbs
  have hTBe : brPairs xs.L Bs = TB := brPairs_map _ _
  have htbs' : tbs = bundles tkey TB := rfl
  have hys : transInsts (branches O) half (liftRestr O) (ser O) xs =
      tbs.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N) := rfl
  rw [hys]
  have hLc : x.mem Lp = xs.L.length := hL.2.1
  have hLf : Lp + 1 + 2 * xs.L.length ≤ f := hL.1
  have h0 : 0 < xs.L.length := List.length_pos_of_ne_nil hne
  obtain ⟨-, hΘ⟩ := hL.2.2 0 h0
  obtain ⟨Th, hTh⟩ : ∃ v, x.mem (Lp + 2 + 2 * 0) = v := ⟨_, rfl⟩
  rw [hTh] at hΘ
  have hhd : (setHd xs).2 = xs.L[0].2 := by
    obtain ⟨p, l, e⟩ := List.exists_cons_of_ne_nil hne
    simp only [setHd, firstPair, e, List.headD_cons, List.getElem_cons_zero]
  rw [← hhd] at hΘ
  have hTh' : x.mem (Lp + 2) = Th := by rw [← hTh]
  have hal : alloc C xs B = HalfW.alloc N + MapRevW.alloc (aB C xs.L B) xs.L.length + 1 +
      (2 * TB.length + 1) + MapRevW.alloc (EqCommonP.aR C TB xs.C) TB.length + 1 +
      BundlesW.alloc TB.length + RecsW.alloc tbs.length + TransStartW.alloc N := rfl
  have hha : HalfW.alloc N = 2 * N + 2 := rfl
  have hta : TransStartW.alloc N = N + 21 := rfl
  have hra : RecsW.alloc tbs.length = 4 * tbs.length + 1 := rfl
  have f2 : Fits w (Lp + 2) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, -⟩ := roles4 C
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := roles7 C
  unfold program
  -- the half
  wram_exec [hLp, hTh', hAp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HalfW.exec (z₁.comap (b30 C)) (N := N) (D := (setHd xs).2) (A := xs.A) (f := f)
      (by show z₁.regs hFr = f; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs hPd) _ f
          have e : z₁.regs hPd = Th := by subst hz₁; wram_simp
          rw [em₁, e]; exact hΘ)
      (by show VSetAt w z₁.mem (z₁.regs hPa) xs.A f
          have e : z₁.regs hPa = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hres₁, hB₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  obtain ⟨Bp, hBp⟩ : ∃ v, u₁.regs hRes = v := ⟨_, rfl⟩
  have hfr₁' : u₁.regs hFr = f + HalfW.alloc N := hfr₁
  set F₁ := f + HalfW.alloc N with hF₁
  have hB₁' : VSetAt w u₁.mem Bp B F₁ := by rw [← hBp, ← hfr₁']; exact hB₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁L : u₁.regs qL = Lp := by rw [k₁ qL (by simp)]; subst hz₁; wram_simp [hLp]
  have u₁beta : u₁.regs qBeta = radix w := by
    rw [k₁ qBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs qHalf = w / 2 := by
    rw [k₁ qHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁Lc : u₁.mem Lp = xs.L.length := by rw [u₁low Lp (by omega), hLc]
  -- the branches
  wram_exec [hBp, hfr₁', u₁L, u₁beta, u₁half, u₁Lc]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (MapRevW.exec (BranchesB.program C) (z₂.comap (bmap C)) (n := xs.L.length) (f₀ := F₁)
      (fun k m p f => LCosetListAt w m p (Bs.getD k []) f) (tB C xs.L B) (aB C xs.L B)
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = Lp := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]; show z₂.regs mpE0 = Lp
          subst hz₂; wram_simp
        have e1 : y.regs MapChainW.mE1 = Bp := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]; show z₂.regs mpE1 = Bp
          subst hz₂; wram_simp
        have eb : y.regs MapChainW.mBeta = radix w := by
          rw [hkept.2 MapChainW.mBeta (by simp) (by simp)]; show z₂.regs mpBeta = radix w
          subst hz₂; wram_simp
        have eh : y.regs MapChainW.mHalf = w / 2 := by
          rw [hkept.2 MapChainW.mHalf (by simp) (by simp)]; show z₂.regs mpHalf = w / 2
          subst hz₂; wram_simp
        have hyl : ∀ c < F₁, y.mem c = u₁.mem c := fun c hc => by
          rw [hylow c hc]; show z₂.mem c = _; rw [em₂]
        have hk' : xs.L.getD k (ent0 N) = xs.L[k] := List.getD_eq_getElem _ _ hk
        obtain ⟨z, hz, hV, z1, z2, z3, z4⟩ := BranchesB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := xs.L) (B := B) rfl hyk hk
          (by rw [e0]; exact (hL.mono_mem fun c hc => by
            rw [hyl c (by omega), u₁low c hc]).mono (by omega))
          (by rw [e1]; exact (hB₁'.mono_mem hyl).mono hylo) eb eh
          (by have := hyfit; unfold aB at this; rw [hk'] at this; exact this)
        refine ⟨z, ?_, ?_, z1, by unfold aB; rw [hk']; exact z2, z3, z4⟩
        · have e : tB C xs.L B k = BranchesB.time C N xs.L[k].2.2.length
              (BranchesB.ell xs.L[k].2 B) := by unfold tB; rw [hk']
          rw [e]; exact hz
        · have e : Bs.getD k [] = branches O xs.L[k].2 B := by
            rw [List.getD_eq_getElem _ _ (by simpa [hBs] using hk), List.getElem_map]
          rw [e]; exact hV)
      (by show z₂.regs mpFr = F₁; subst hz₂; wram_simp)
      (by show z₂.regs mpN = xs.L.length; subst hz₂; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hlo₂, hcnt₂, harr₂, hend₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  obtain ⟨Bq, hBq⟩ : ∃ v, u₂.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs mpFr = v := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ Bq := by rw [← hBq]; exact hlo₂
  have hend₂' : Bq + 1 + xs.L.length = F₂ := by rw [← hBq, ← hF₂]; exact hend₂
  have hhi₂' : F₂ ≤ F₁ + MapRevW.alloc (aB C xs.L B) xs.L.length := by rw [← hF₂]; exact hhi₂
  have hBs₂ : FlatBrW.BrArrAt w u₂.mem Bq Bs F₂ := by
    refine ⟨by simp [hBs]; omega, by rw [← hBq]; simpa [hBs] using hcnt₂, fun k hk => ?_⟩
    have := harr₂ k (by simpa [hBs] using hk)
    rw [hBq, hF₂, List.getD_eq_getElem _ _ hk] at this
    exact this
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hlow2 : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  have u₂L : u₂.regs qL = Lp := by rw [k₂ qL (by simp)]; subst hz₂; wram_simp [u₁L]
  -- the pairs
  wram_exec [hBq, hF₂, u₂L]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (FlatBrW.exec (z₃.comap (pb C (le_24 C))) (N := N) (f := F₂) (L := xs.L) (Bs := Bs)
      (by show z₃.regs fbFr = F₂; subst hz₃; wram_simp)
      (by show SetListAt w z₃.mem (z₃.regs fbL) xs.L F₂
          have e : z₃.regs fbL = Lp := by subst hz₃; wram_simp
          rw [em₃, e]; exact (hL.mono_mem hlow2).mono (by omega))
      (by show FlatBrW.BrArrAt w z₃.mem (z₃.regs fbB) Bs F₂
          have e : z₃.regs fbB = Bq := by subst hz₃; wram_simp
          rw [em₃, e]; exact hBs₂)
      (by simp [hBs]) (hfit.of_le (by rw [hTBe]; omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hres₃, hT₃, hfr₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => pb_ne C _ l j hj
  have hres₃' : u₃.regs fbRes = F₂ := hres₃
  have hfr₃' : u₃.regs fbFr = F₂ + 2 * TB.length + 1 := by rw [← hTBe]; exact hfr₃
  have hT₃' : SetListAt w u₃.mem F₂ TB (F₂ + 2 * TB.length + 1) := by
    rw [← hfr₃', ← hTBe]; exact hT₃
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have hlow3 : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), hlow2 c hc]
  have u₃C : u₃.regs qC = Cp := by
    rw [k₃ qC (by simp)]; subst hz₃; wram_simp; rw [k₂ qC (by simp)]; subst hz₂; wram_simp
    rw [k₁ qC (by simp)]; subst hz₁; wram_simp [hCp]
  have u₃beta : u₃.regs qBeta = radix w := by
    rw [k₃ qBeta (by simp)]; subst hz₃; wram_simp; rw [k₂ qBeta (by simp)]; subst hz₂
    wram_simp [u₁beta]
  have u₃half : u₃.regs qHalf = w / 2 := by
    rw [k₃ qHalf (by simp)]; subst hz₃; wram_simp; rw [k₂ qHalf (by simp)]; subst hz₂
    wram_simp [u₁half]
  have u₃TBc : u₃.mem F₂ = TB.length := hT₃'.2.1
  set F₃ := F₂ + 2 * TB.length + 1 with hF₃
  -- the keys of the pairs
  wram_exec [hres₃', hfr₃', u₃C, u₃beta, u₃half, u₃TBc]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (MapRevW.exec (RestrKeyB.program C) (z₄.comap (bmap C)) (n := TB.length) (f₀ := F₃)
      (fun k m p f => WordListAt w m p ((TB.map tkey).getD k []) f) (EqCommonP.tR C TB xs.C)
      (EqCommonP.aR C TB xs.C)
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = F₂ := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]; show z₄.regs mpE0 = F₂
          subst hz₄; wram_simp
        have e1 : y.regs MapChainW.mE1 = Cp := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]; show z₄.regs mpE1 = Cp
          subst hz₄; wram_simp
        have eb : y.regs MapChainW.mBeta = radix w := by
          rw [hkept.2 MapChainW.mBeta (by simp) (by simp)]; show z₄.regs mpBeta = radix w
          subst hz₄; wram_simp
        have eh : y.regs MapChainW.mHalf = w / 2 := by
          rw [hkept.2 MapChainW.mHalf (by simp) (by simp)]; show z₄.regs mpHalf = w / 2
          subst hz₄; wram_simp
        have hyl : ∀ c < F₃, y.mem c = u₃.mem c := fun c hc => by
          rw [hylow c hc]; show z₄.mem c = _; rw [em₄]
        have hk' : TB.getD k (EqCommonP.entry0 N) = TB[k] := List.getD_eq_getElem _ _ hk
        obtain ⟨z, hz, hV, z1, z2, z3, z4⟩ := RestrKeyB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := TB) (B := xs.C) rfl hyk hk
          (by rw [e0]; exact (hT₃'.mono_mem hyl).mono hylo)
          (by rw [e1]; exact (hC.mono_mem fun c hc => by
            rw [hyl c (by omega), hlow3 c hc]).mono (by omega)) eb eh
          (by have := hyfit; unfold EqCommonP.aR at this; rw [hk'] at this; exact this)
        refine ⟨z, ?_, ?_, z1, by unfold EqCommonP.aR; rw [hk']; exact z2, z3, z4⟩
        · have e : EqCommonP.tR C TB xs.C k = RestrKeyB.time C N TB[k].2.2.length
              (Keys.objSize (liftRestr O TB[k].2 xs.C).obj) := by
            unfold EqCommonP.tR; rw [hk']
          rw [e]; exact hz
        · have e : (TB.map tkey).getD k [] = restrKey (ser O) (liftRestr O) xs.C TB[k].2 := by
            rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]; rfl
          rw [e]; exact hV)
      (by show z₄.regs mpFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs mpN = TB.length; subst hz₄; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₄ ⟨⟨hlo₄, hcnt₄, harr₄, hend₄, hhi₄, hmem₄, -⟩, hframe₄⟩
  have k₄ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₄.regs j = z₄.regs j :=
    fun j hj => hframe₄ j fun l => pb_ne C _ l j hj
  obtain ⟨Kp, hKp⟩ : ∃ v, u₄.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, u₄.regs mpFr = v := ⟨_, rfl⟩
  have hlo₄' : F₃ ≤ Kp := by rw [← hKp]; exact hlo₄
  have hend₄' : Kp + 1 + TB.length = F₄ := by rw [← hKp, ← hF₄]; exact hend₄
  have hhi₄' : F₄ ≤ F₃ + MapRevW.alloc (EqCommonP.aR C TB xs.C) TB.length := by
    rw [← hF₄]; exact hhi₄
  have hK₄ : WordListListAt w u₄.mem Kp (TB.map tkey) F₄ := by
    refine wordListListAt_of_arr (by simp; omega) (by rw [← hKp]; simpa using hcnt₄)
      fun i hi => ?_
    have := harr₄ i (by simpa using hi)
    rw [hKp, hF₄] at this
    exact this
  have u₄low : ∀ c < F₃, u₄.mem c = u₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have u₄p3 : u₄.regs p3 = F₂ := by
    rw [k₄ p3 (by simp)]; subst hz₄; wram_simp [hres₃']
  obtain ⟨hplT, hrelT⟩ := SetListAt.ptrs hT₃'
  -- the bundles
  wram_exec [hKp, hF₄, u₄p3]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = u₄.mem := by subst hz₅; rfl
  wram_call (BundlesW.exec hw (z₅.comap (b80 C)) (es := setPtrs u₃.mem F₂ TB.length)
      (ks := TB.map tkey) (f := F₄) (ℓ := keyMax (TB.map tkey))
      (by show z₅.regs ocFr = F₄; subst hz₅; wram_simp)
      (by show PairListAt w z₅.mem (z₅.regs ocPe) _ F₄
          have e : z₅.regs ocPe = F₂ := by subst hz₅; wram_simp
          rw [em₅, e]; exact (hplT.mono_mem u₄low).mono (by omega))
      (by show WordListListAt w z₅.mem (z₅.regs ocPk) _ F₄
          have e : z₅.regs ocPk = Kp := by subst hz₅; wram_simp
          rw [em₅, e]; exact hK₄)
      (by simp) (fun s hs => le_keyMax hs) (hfit.of_le (by simp only [List.length_map]; omega)))
    renamed (pb_injective C _) with u₅ ⟨⟨hres₅, hE₅, hhi₅, hmem₅, -, -⟩, hframe₅⟩
  have k₅ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₅.regs j = z₅.regs j :=
    fun j hj => hframe₅ j fun l => pb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₅.regs ocRes = v := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅⟩ : ∃ v, u₅.regs ocFr = v := ⟨_, rfl⟩
  have hres₅' : F₄ ≤ Q := by rw [← hQ]; exact hres₅
  have hhi₅' : F₅ ≤ F₄ + BundlesW.alloc (TB.map tkey).length := by rw [← hF₅]; exact hhi₅
  rw [List.length_map] at hhi₅'
  have hE₅' : PairListListAt w u₅.mem Q
      ((bundles Prod.snd ((setPtrs u₃.mem F₂ TB.length).zip (TB.map tkey))).map
        (List.map Prod.fst)) F₅ := by rw [← hQ, ← hF₅]; exact hE₅
  have u₅low : ∀ c < F₄, u₅.mem c = u₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  have hlow53 : ∀ c < F₃, u₅.mem c = u₃.mem c := fun c hc => by
    rw [u₅low c (by omega), u₄low c hc]
  have hlo₅ : F₄ ≤ F₅ := by have := hE₅'.1; omega
  have hbs : SetListListAt w u₅.mem Q tbs F₅ := by
    rw [htbs']
    exact setListListAt_of hE₅' ((forall₂_bundles_zip tkey hrelT).imp fun _ _ h =>
      h.imp fun _ _ h' => (h'.mono_mem hlow53).mono (by omega))
  have u₅A : u₅.regs qA = Ap := by
    rw [k₅ qA (by simp)]; subst hz₅; wram_simp; rw [k₄ qA (by simp)]; subst hz₄; wram_simp
    rw [k₃ qA (by simp)]; subst hz₃; wram_simp; rw [k₂ qA (by simp)]; subst hz₂; wram_simp
    rw [k₁ qA (by simp)]; subst hz₁; wram_simp [hAp]
  have u₅C : u₅.regs qC = Cp := by
    rw [k₅ qC (by simp)]; subst hz₅; wram_simp; rw [k₄ qC (by simp)]; subst hz₄; wram_simp [u₃C]
  have hlow5 : ∀ c < f, u₅.mem c = x.mem c := fun c hc => by
    rw [hlow53 c (by omega), hlow3 c hc]
  -- the instances
  wram_exec [hQ, hF₅, u₅A, u₅C]
  refine WP.name fun z₆ hz₆ => ?_
  have em₆ : z₆.mem = u₅.mem := by subst hz₆; rfl
  wram_call (RecsW.exec (z₆.comap (b16 C)) (N := N) (f := F₅) (bs := tbs) (A' := xs.A)
      (C' := xs.C)
      (by show z₆.regs rcFr = F₅; subst hz₆; wram_simp)
      (by show SetListListAt w z₆.mem (z₆.regs rcPq) tbs F₅
          have e : z₆.regs rcPq = Q := by subst hz₆; wram_simp
          rw [em₆, e]; exact hbs)
      (by show VSetAt w z₆.mem (z₆.regs rcPa) xs.A F₅
          have e : z₆.regs rcPa = Ap := by subst hz₆; wram_simp
          rw [em₆, e]; exact (hA.mono_mem hlow5).mono (by omega))
      (by show VSetAt w z₆.mem (z₆.regs rcPb) xs.C F₅
          have e : z₆.regs rcPb = Cp := by subst hz₆; wram_simp
          rw [em₆, e]; exact (hC.mono_mem hlow5).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₆ ⟨⟨hres₆, hI₆, hfr₆, hmem₆, -, -, -⟩, hframe₆⟩
  have k₆ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₆.regs j = z₆.regs j :=
    fun j hj => hframe₆ j fun l => pb_ne C _ l j hj
  have hres₆' : u₆.regs rcRes = F₅ := hres₆
  have hfr₆' : u₆.regs rcFr = F₅ + RecsW.alloc tbs.length := hfr₆
  have hI₆' : SetInstListAt w u₆.mem F₅ (tbs.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))
      (F₅ + RecsW.alloc tbs.length) := by rw [← hfr₆']; exact hI₆
  have u₆low : ∀ c < F₅, u₆.mem c = u₅.mem c := fun c hc => by rw [hmem₆ c hc, em₆]
  have u₆R : u₆.regs qR = Rp := by
    rw [k₆ qR (by simp)]; subst hz₆; wram_simp; rw [k₅ qR (by simp)]; subst hz₅; wram_simp
    rw [k₄ qR (by simp)]; subst hz₄; wram_simp; rw [k₃ qR (by simp)]; subst hz₃; wram_simp
    rw [k₂ qR (by simp)]; subst hz₂; wram_simp; rw [k₁ qR (by simp)]; subst hz₁
    wram_simp [hRp]
  have u₆N : u₆.regs qN = N := by
    rw [k₆ qN (by simp)]; subst hz₆; wram_simp; rw [k₅ qN (by simp)]; subst hz₅; wram_simp
    rw [k₄ qN (by simp)]; subst hz₄; wram_simp; rw [k₃ qN (by simp)]; subst hz₃; wram_simp
    rw [k₂ qN (by simp)]; subst hz₂; wram_simp; rw [k₁ qN (by simp)]; subst hz₁
    wram_simp [hN]
  have hlow6 : ∀ c < f, u₆.mem c = x.mem c := fun c hc => by
    rw [u₆low c (by omega), hlow5 c hc]
  set F₆ := F₅ + RecsW.alloc tbs.length with hF₆
  -- the first request
  wram_exec [hres₆', hfr₆', u₆R, u₆N]
  refine WP.name fun z₇ hz₇ => ?_
  have em₇ : z₇.mem = u₆.mem := by subst hz₇; rfl
  wram_call (TransStartW.exec (O := O) (z₇.comap (b40 C)) (f := F₆) (N := N) (xs := xs) (D := D)
      (ys := tbs.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))
      (by show z₇.regs tsFr = F₆; subst hz₇; wram_simp)
      (by show z₇.regs tsDg = N; subst hz₇; wram_simp)
      (by show CoReqAt w z₇.mem (z₇.regs tsPq) _ F₆
          have e : z₇.regs tsPq = Rp := by subst hz₇; wram_simp
          rw [em₇, e]; exact (hR.mono_mem hlow6).mono (by omega))
      (by show SetInstListAt w z₇.mem (z₇.regs tsPys) _ F₆
          have e : z₇.regs tsPys = F₅ := by subst hz₇; wram_simp
          rw [em₇, e]; exact hI₆')
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₇ ⟨⟨hY₇, hlo₇, hhi₇, hmem₇, -, -, -⟩, hframe₇⟩
  have hY₇' : GYieldAt coRep (setStateRep O) w u₇.mem (u₇.regs tsRes)
      (collectStep ((tbs.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N)).map fun y => setMk N y D)
        (.trans N xs D (tbs.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))) (setTransFin O xs D) 0 [])
      (u₇.regs tsFr) := hY₇
  have hlo₇' : F₆ ≤ u₇.regs tsFr := hlo₇
  have hhi₇' : u₇.regs tsFr ≤ F₆ + TransStartW.alloc N := hhi₇
  have ht1 : FlatBrW.time xs.L.length (brPairs xs.L Bs).length =
      FlatBrW.time xs.L.length TB.length := by rw [hTBe]
  have ht2 : BundlesW.time (TB.map tkey).length (keyMax (TB.map tkey)) =
      BundlesW.time TB.length (keyMax (TB.map tkey)) := by rw [List.length_map]
  have ht3 : HalfW.time N = HalfW.time N := rfl
  wram_exec
  refine ⟨by unfold time; simp only [← hTB, ← htbs, ← htkey]; rw [ht1, ht2]; omega, by wram_simp; exact hY₇', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩
  wram_simp
  rw [hmem₇ c (by omega), em₇, hlow6 c hc]

end TransP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
