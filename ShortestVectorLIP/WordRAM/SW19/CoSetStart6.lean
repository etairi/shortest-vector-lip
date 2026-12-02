import ShortestVectorLIP.WordRAM.SW19.CoSetStart5

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 3 (M9, W5)

The case "(D), intransitive, some `A_{i,1}` differ" of `clSet`: the start of the collection of
kind `5`. It proves no numbered statement of [SW19] or of the paper.

* `CoSet.collectStep_zero`: a collection with a first request starts with it.
* `CoSet.wordListListAt_of_vsetListAt`: stored sets of vertices are their flag lists.
* `CoSet.NeP C`: from the canonical orbits `minOrbit Θᵢτᵢ A` (at `qX`, a `VSetListAt`): the bundles
  `neBundles minOrbit x` (`BundlesW`, `bundles_comp_injective`), their instances (`RecsW`), the
  sets `minOrbit (firstPair b).2 A` (`MapRevW FirstOrbitB`), the first request and the frame of
  kind `5` (`CollStartW 5`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-- **A collection with a first request starts with it.** -/
theorem collectStep_zero {M : ℕ} {σ : Type} {rs : List Req} {emb : ℕ → List (LCoset M) → σ}
    {k : List (LCoset M) → GYield σ Req Ans} (h : 0 < rs.length) :
    collectStep rs emb k 0 [] = .call rs[0] (emb 0 []) := by
  rw [collectStep, dite_eq_left h]

/-- **Stored sets of vertices are stored flag lists.** -/
theorem wordListListAt_of_vsetListAt {w : ℕ} {m : ℕ → ℕ} {q f N : ℕ} {As : List (Finset (Fin N))}
    (h : VSetListAt w m q As f) : WordListListAt w m q (As.map vflags) f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨by simp; omega, by simp [hlen], fun k hk => ?_⟩
  simp only [List.length_map] at hk
  rw [List.getElem_map]
  exact vsetAt_iff_wordListAt.1 (hl k hk)

namespace PhaseW

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `MapChainW.mN` of a map loop in the bank. -/
abbrev mpN : Fin (64 + bkP C) := bmap C MapChainW.mN
/-- `MapChainW.mFr` of a map loop in the bank. -/
abbrev mpFr : Fin (64 + bkP C) := bmap C MapChainW.mFr
/-- `MapChainW.mOut` of a map loop in the bank. -/
abbrev mpOut : Fin (64 + bkP C) := bmap C MapChainW.mOut
/-- `MapChainW.mE0` of a map loop in the bank. -/
abbrev mpE0 : Fin (64 + bkP C) := bmap C MapChainW.mE0
/-- `MapChainW.mE1` of a map loop in the bank. -/
abbrev mpE1 : Fin (64 + bkP C) := bmap C MapChainW.mE1
/-- `MapChainW.mE2` of a map loop in the bank. -/
abbrev mpE2 : Fin (64 + bkP C) := bmap C MapChainW.mE2
/-- `MapChainW.mBeta` of a map loop in the bank. -/
abbrev mpBeta : Fin (64 + bkP C) := bmap C MapChainW.mBeta
/-- `MapChainW.mHalf` of a map loop in the bank. -/
abbrev mpHalf : Fin (64 + bkP C) := bmap C MapChainW.mHalf
/-- `CollStartW.pr` in the bank. -/
abbrev csR : Fin (64 + bkP C) := b16 C CollStartW.pr
/-- `CollStartW.pbis` in the bank. -/
abbrev csBis : Fin (64 + bkP C) := b16 C CollStartW.pbis
/-- `CollStartW.pX` in the bank. -/
abbrev csX : Fin (64 + bkP C) := b16 C CollStartW.pX
/-- `CollStartW.pY` in the bank. -/
abbrev csY : Fin (64 + bkP C) := b16 C CollStartW.pY
/-- `CollStartW.nn` in the bank. -/
abbrev csN : Fin (64 + bkP C) := b16 C CollStartW.nn
/-- `CollStartW.pD` in the bank. -/
abbrev csD : Fin (64 + bkP C) := b16 C CollStartW.pD
/-- `CollStartW.frontier` in the bank. -/
abbrev csFr : Fin (64 + bkP C) := b16 C CollStartW.frontier
/-- `CollStartW.res` in the bank. -/
abbrev csRes : Fin (64 + bkP C) := b16 C CollStartW.res

end Roles

/-- The inputs of the map loops and of `CollStartW` in the bank are distinct. -/
theorem roles4 (C : MembershipCode O) :
    (mpN (C := C)) ≠ mpFr ∧ (mpN (C := C)) ≠ mpE0 ∧ (mpN (C := C)) ≠ mpE1 ∧
    (mpN (C := C)) ≠ mpE2 ∧ (mpN (C := C)) ≠ mpBeta ∧ (mpN (C := C)) ≠ mpHalf ∧
    (mpFr (C := C)) ≠ mpE0 ∧ (mpFr (C := C)) ≠ mpE1 ∧ (mpFr (C := C)) ≠ mpE2 ∧
    (mpFr (C := C)) ≠ mpBeta ∧ (mpFr (C := C)) ≠ mpHalf ∧ (mpE0 (C := C)) ≠ mpE1 ∧
    (mpE0 (C := C)) ≠ mpE2 ∧ (mpE0 (C := C)) ≠ mpBeta ∧ (mpE0 (C := C)) ≠ mpHalf ∧
    (mpE1 (C := C)) ≠ mpE2 ∧ (mpE1 (C := C)) ≠ mpBeta ∧ (mpE1 (C := C)) ≠ mpHalf ∧
    (mpE2 (C := C)) ≠ mpBeta ∧ (mpE2 (C := C)) ≠ mpHalf ∧ (mpBeta (C := C)) ≠ mpHalf ∧
    (csR (C := C)) ≠ csBis ∧ (csR (C := C)) ≠ csX ∧ (csR (C := C)) ≠ csY ∧
    (csR (C := C)) ≠ csN ∧ (csR (C := C)) ≠ csD ∧ (csR (C := C)) ≠ csFr ∧
    (csBis (C := C)) ≠ csX ∧ (csBis (C := C)) ≠ csY ∧ (csBis (C := C)) ≠ csN ∧
    (csBis (C := C)) ≠ csD ∧ (csBis (C := C)) ≠ csFr ∧ (csX (C := C)) ≠ csY ∧
    (csX (C := C)) ≠ csN ∧ (csX (C := C)) ≠ csD ∧ (csX (C := C)) ≠ csFr ∧
    (csY (C := C)) ≠ csN ∧ (csY (C := C)) ≠ csD ∧ (csY (C := C)) ≠ csFr ∧
    (csN (C := C)) ≠ csD ∧ (csN (C := C)) ≠ csFr ∧ (csD (C := C)) ≠ csFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [pb] at this

section Codes

variable (C : MembershipCode O)

/-- A map loop with the body `G` in the bank. -/
def mapCode (G : Code .standard (16 + (16 + KeyBody.bkK C))) : Code .standard (64 + bkP C) :=
  (MapRevW.program G).rename (bmap C)
/-- `CollStartW kd` in the bank. -/
def collCode (kd : ℕ) : Code .standard (64 + bkP C) := (CollStartW.program kd).rename (b16 C)

end Codes

end PhaseW

open PhaseW

/-! ### The case "some `A_{i,1}` differ" -/

namespace NeP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The case "some `A_{i,1}` differ"**: the bundles by the canonical orbits, their instances,
the sets `S_b`, the first request and the frame of kind `5`. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; pzero ← #0;
  ocPe ← qL; ocPk ← qX; ocFr ← qFr; ⟪buCode C⟫; p1 ← ocRes; qFr ← ocFr;
  rcPq ← p1; rcPa ← qA; rcPb ← qC; rcFr ← qFr; ⟪recsCode C⟫; p2 ← rcRes; qFr ← rcFr;
  pt ← *p1; mpN ← pt; mpE0 ← p1; mpE1 ← qA; mpFr ← qFr;
  ⟪mapCode C (FirstOrbitB.program C)⟫; p3 ← mpOut; qFr ← mpFr;
  csR ← qR; csBis ← p2; csX ← p3; csY ← pzero; csN ← qN; csD ← qD; csFr ← qFr; ⟪collCode C 5⟫;
  qRes ← csRes; qFr ← csFr ]

/-- The per-bundle bound of the map loop. -/
def tS {N : ℕ} (bs : List (List (LCoset N × LCoset N))) (k : ℕ) : ℕ :=
  FirstOrbitB.time N (firstPair (bs.getD k [])).2.2.length

/-- The instruction bound (degree `N`, `n` entries, the bundles `bs`). -/
def time {N : ℕ} (n : ℕ) (bs : List (List (LCoset N × LCoset N))) : ℕ :=
  BundlesW.time n N + RecsW.time bs.length + MapRevW.time (tS bs) bs.length +
    CollStartW.time + 60

/-- The cells allocated. -/
def alloc (N n c : ℕ) : ℕ :=
  BundlesW.alloc n + RecsW.alloc c + MapRevW.alloc (fun _ => MinOrbitW.alloc N) c + 1 +
    CollStartW.alloc

set_option maxHeartbeats 32000000 in
/-- **The case "some `A_{i,1}` differ" on the word RAM**: from the canonical orbits at `qX`, the
outcome record of the start of the collection of kind `5` (`setCoStart`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hR : CoReqAt w x.mem (x.regs qR) (.set N xs D) f)
    (hL : SetListAt w x.mem (x.regs qL) xs.L f) (hA : VSetAt w x.mem (x.regs qA) xs.A f)
    (hC : VSetAt w x.mem (x.regs qC) xs.C f) (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hO : VSetListAt w x.mem (x.regs qX) (xs.L.map fun p => minOrbit p.2 xs.A) f)
    (hne : xs.L ≠ [])
    (hfit : Fits w (f + alloc N xs.L.length (neBundles minOrbit xs).length)) :
    ∃ y, ExecWithin w (program C) x y (time xs.L.length (neBundles minOrbit xs)) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (collectStep ((neBundles minOrbit xs).map fun b => setMk N (neInst xs b) D)
          (.ne N xs D (neBundles minOrbit xs)) (setNeFin O xs D (neBundles minOrbit xs)) 0 [])
        (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc N xs.L.length (neBundles minOrbit xs).length ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Rp, hRp⟩ : ∃ v, x.regs qR = v := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  obtain ⟨Op, hOp⟩ : ∃ v, x.regs qX = v := ⟨_, rfl⟩
  rw [hRp] at hR
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  rw [hDp] at hD
  rw [hOp] at hO
  obtain ⟨hpl, hrel⟩ := SetListAt.ptrs hL
  set bs := neBundles minOrbit xs with hbsdef
  set key : LCoset N × LCoset N → List ℕ := fun p => vflags (minOrbit p.2 xs.A) with hkey
  set Ss := bs.map fun b => minOrbit (firstPair b).2 xs.A with hSs
  have hbk : bundles key xs.L = bs :=
    bundles_comp_injective vflags_injective (fun p : LCoset N × LCoset N => minOrbit p.2 xs.A) _
  have hK : WordListListAt w x.mem Op (xs.L.map key) f := by
    have := wordListListAt_of_vsetListAt hO
    rwa [List.map_map] at this
  have hℓ : ∀ s ∈ xs.L.map key, s.length ≤ N := by
    intro s hs
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
    simp [hkey]
  have hbs0 : 0 < bs.length := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil xs.L hne
    obtain ⟨c, hc, -⟩ := exists_mem_bundles (key := fun p : LCoset N × LCoset N => minOrbit p.2 xs.A) hp
    exact List.length_pos_of_mem hc
  have hbne : ∀ k (hk : k < bs.length), bs[k] ≠ [] := fun k hk =>
    ne_nil_of_mem_bundles (List.getElem_mem hk)
  rw [collectStep_zero (by simpa using hbs0)]
  have hal : alloc N xs.L.length bs.length = BundlesW.alloc xs.L.length + RecsW.alloc bs.length +
      MapRevW.alloc (fun _ => MinOrbitW.alloc N) bs.length + 1 + CollStartW.alloc := rfl
  have hca : CollStartW.alloc = 15 := rfl
  have hra : RecsW.alloc bs.length = 4 * bs.length + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38,
    g39, g40, g41, g42⟩ := roles4 C
  unfold program
  wram_exec [hLp, hOp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  -- the bundles
  wram_call (BundlesW.exec hw (z₁.comap (b80 C)) (es := setPtrs x.mem Lp xs.L.length)
      (ks := xs.L.map key) (f := f) (ℓ := N)
      (by show z₁.regs ocFr = f; subst hz₁; wram_simp)
      (by show PairListAt w z₁.mem (z₁.regs ocPe) _ f
          have e : z₁.regs ocPe = Lp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hpl)
      (by show WordListListAt w z₁.mem (z₁.regs ocPk) _ f
          have e : z₁.regs ocPk = Op := by subst hz₁; wram_simp
          rw [em₁, e]; exact hK)
      (by simp) hℓ (hfit.of_le (by simp only [List.length_map]; omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hres₁, hE₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₁.regs ocRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs ocFr = v := ⟨_, rfl⟩
  have hres₁' : f ≤ Q := by rw [← hQ]; exact hres₁
  have hhi₁' : F₁ ≤ f + BundlesW.alloc (xs.L.map key).length := by rw [← hF₁]; exact hhi₁
  rw [List.length_map] at hhi₁'
  have hE₁' : PairListListAt w u₁.mem Q
      ((bundles Prod.snd ((setPtrs x.mem Lp xs.L.length).zip (xs.L.map key))).map
        (List.map Prod.fst)) F₁ := by rw [← hQ, ← hF₁]; exact hE₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hbs : SetListListAt w u₁.mem Q bs F₁ := by
    rw [← hbk]
    exact setListListAt_of hE₁' ((forall₂_bundles_zip key hrel).imp fun _ _ h =>
      h.imp fun _ _ h' => (h'.mono_mem u₁low).mono (by have := hE₁'.1; omega))
  have hQf : Q + 1 + bs.length ≤ F₁ := hbs.1
  have hQc : u₁.mem Q = bs.length := hbs.2.1
  have u₁A : u₁.regs qA = Ap := by rw [k₁ qA (by simp)]; subst hz₁; wram_simp [hAp]
  have u₁C : u₁.regs qC = Cp := by rw [k₁ qC (by simp)]; subst hz₁; wram_simp [hCp]
  -- the bundle instances
  wram_exec [hQ, hF₁, u₁A, u₁C]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (RecsW.exec (z₂.comap (b16 C)) (N := N) (f := F₁) (bs := bs) (A' := xs.A)
      (C' := xs.C)
      (by show z₂.regs rcFr = F₁; subst hz₂; wram_simp)
      (by show SetListListAt w z₂.mem (z₂.regs rcPq) bs F₁
          have e : z₂.regs rcPq = Q := by subst hz₂; wram_simp
          rw [em₂, e]; exact hbs)
      (by show VSetAt w z₂.mem (z₂.regs rcPa) xs.A F₁
          have e : z₂.regs rcPa = Ap := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hA.mono_mem u₁low).mono (by omega))
      (by show VSetAt w z₂.mem (z₂.regs rcPb) xs.C F₁
          have e : z₂.regs rcPb = Cp := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hC.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hI₂, hfr₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hres₂' : u₂.regs rcRes = F₁ := hres₂
  have hfr₂' : u₂.regs rcFr = F₁ + RecsW.alloc bs.length := hfr₂
  have hI₂' : SetInstListAt w u₂.mem F₁ (bs.map (neInst xs))
      (F₁ + RecsW.alloc bs.length) := by rw [← hfr₂']; exact hI₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂p1 : u₂.regs p1 = Q := by rw [k₂ p1 (by simp)]; subst hz₂; wram_simp
  have u₂A : u₂.regs qA = Ap := by rw [k₂ qA (by simp)]; subst hz₂; wram_simp [u₁A]
  have u₂Q : u₂.mem Q = bs.length := by rw [u₂low Q (by omega), hQc]
  set F₂ := F₁ + RecsW.alloc bs.length with hF₂
  -- the sets of the hyperedges
  wram_exec [hres₂', hfr₂', u₂p1, u₂A, u₂Q]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (MapRevW.exec (FirstOrbitB.program C) (z₃.comap (bmap C)) (n := bs.length) (f₀ := F₂)
      (fun k m p f => VSetAt w m p (Ss.getD k ∅) f) (tS bs) (fun _ => MinOrbitW.alloc N)
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = Q := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]
          show z₃.regs mpE0 = Q
          subst hz₃; wram_simp
        have e1 : y.regs MapChainW.mE1 = Ap := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]
          show z₃.regs mpE1 = Ap
          subst hz₃; wram_simp
        have hyl : ∀ c < F₂, y.mem c = u₂.mem c := fun c hc => by
          rw [hylow c hc]; show z₃.mem c = _; rw [em₃]
        obtain ⟨z, hz, hV, h1, h2, h3, h4⟩ := FirstOrbitB.exec C y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (bs := bs) (A := xs.A) rfl hyk hk (hbne k hk)
          (by rw [e0]; exact (hbs.mono_mem fun c hc => by
            rw [hyl c (by omega), u₂low c hc]).mono (by omega))
          (by rw [e1]; exact (hA.mono_mem fun c hc => by
            rw [hyl c (by omega), u₂low c (by omega), u₁low c hc]).mono (by omega))
          hyfit
        refine ⟨z, ?_, ?_, h1, h2, h3, h4⟩
        · have e : tS bs k = FirstOrbitB.time N (firstPair bs[k]).2.2.length := by
            unfold tS; rw [List.getD_eq_getElem _ _ hk]
          rw [e]; exact hz
        · have e : Ss.getD k ∅ = minOrbit (firstPair bs[k]).2 xs.A := by
            rw [List.getD_eq_getElem _ _ (by simpa [hSs] using hk), List.getElem_map]
          rw [e]; exact hV)
      (by show z₃.regs mpFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs mpN = bs.length; subst hz₃; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hlo₃, hcnt₃, harr₃, hend₃, hhi₃, hmem₃, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => pb_ne C _ l j hj
  obtain ⟨Sp, hSp⟩ : ∃ v, u₃.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs mpFr = v := ⟨_, rfl⟩
  have hlo₃' : F₂ ≤ Sp := by rw [← hSp]; exact hlo₃
  have hend₃' : Sp + 1 + bs.length = F₃ := by rw [← hSp, ← hF₃]; exact hend₃
  have hhi₃' : F₃ ≤ F₂ + MapRevW.alloc (fun _ => MinOrbitW.alloc N) bs.length := by
    rw [← hF₃]; exact hhi₃
  have hSs₃ : VSetListAt w u₃.mem Sp Ss F₃ := by
    refine vsetListAt_of_arr (by simp only [hSs, List.length_map]; omega) (by rw [← hSp]; simpa [hSs] using hcnt₃)
      fun i hi => ?_
    have := harr₃ i (by simpa [hSs] using hi)
    rw [hSp, hF₃] at this
    exact this
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃R : u₃.regs qR = Rp := by
    rw [k₃ qR (by simp)]; subst hz₃; wram_simp; rw [k₂ qR (by simp)]; subst hz₂; wram_simp
    rw [k₁ qR (by simp)]; subst hz₁; wram_simp [hRp]
  have u₃N : u₃.regs qN = N := by
    rw [k₃ qN (by simp)]; subst hz₃; wram_simp; rw [k₂ qN (by simp)]; subst hz₂; wram_simp
    rw [k₁ qN (by simp)]; subst hz₁; wram_simp [hN]
  have u₃D : u₃.regs qD = Dp := by
    rw [k₃ qD (by simp)]; subst hz₃; wram_simp; rw [k₂ qD (by simp)]; subst hz₂; wram_simp
    rw [k₁ qD (by simp)]; subst hz₁; wram_simp [hDp]
  have u₃p2 : u₃.regs p2 = F₁ := by
    rw [k₃ p2 (by simp)]; subst hz₃; wram_simp [hres₂']
  have u₃zero : u₃.regs pzero = 0 := by
    rw [k₃ pzero (by simp)]; subst hz₃; wram_simp; rw [k₂ pzero (by simp)]; subst hz₂; wram_simp
    rw [k₁ pzero (by simp)]; subst hz₁; wram_simp
  have hlowF : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), u₂low c (by omega), u₁low c hc]
  have hbi : SetInstAt w u₃.mem (u₃.mem (F₁ + 1)) (neInst xs bs[0]) F₃ := by
    have := hI₂'.2.2 0 (by simpa using hbs0)
    rw [u₃low _ (by have := hI₂'.1; simp at this; omega)]
    simp only [List.getElem_map, Nat.add_zero] at this
    exact (this.mono_mem fun c hc => u₃low c hc).mono (by omega)
  -- the first request and the frame of kind 5
  wram_exec [hSp, hF₃, u₃R, u₃N, u₃D, u₃p2, u₃zero]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  wram_call (CollStartW.exec (O := O) 5 (by omega) (z₄.comap (b16 C)) (f := F₃)
      (Bi := u₃.mem (F₁ + 1)) (rqv := setMk N (neInst xs bs[0]) D) (st := .ne N xs D bs 0 [])
      (by show z₄.regs csFr = F₃; subst hz₄; wram_simp)
      (by show z₄.regs csBis + 1 < F₃
          have e : z₄.regs csBis = F₁ := by subst hz₄; wram_simp
          rw [e]; have := hI₂'.1; simp at this; omega)
      (by show z₄.mem (z₄.regs csBis + 1) = _
          have e : z₄.regs csBis = F₁ := by subst hz₄; wram_simp
          rw [e, em₄])
      (fun m p F' hp hF' hm h0 h1 h2 h3 => by
        subst p F'
        refine ⟨by unfold CollStartW.alloc; omega, h0, ?_, ?_, ?_⟩
        · rw [h1]; show (z₄.comap (b16 C)).regs CollStartW.nn = N
          show z₄.regs csN = N; subst hz₄; wram_simp
        · show SetInstAt w m (m (F₃ + 2)) (neInst xs bs[0]) (F₃ + CollStartW.alloc)
          rw [h2]
          exact (hbi.mono_mem fun c hc => by rw [hm c hc]; show z₄.mem c = _; rw [em₄]).mono (by omega)
        · show LCosetAt w m (m (F₃ + 3)) D (F₃ + CollStartW.alloc)
          rw [h3]
          have e : (z₄.comap (b16 C)).regs CollStartW.pD = Dp := by
            show z₄.regs csD = Dp; subst hz₄; wram_simp
          rw [e]
          exact (hD.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, hlowF c hc]).mono
            (by omega))
      (fun m p F' hp hF' hm h0 h1 h2 h3 h4 h6 h7 => by
        subst p F'
        refine ⟨by unfold CollStartW.alloc; omega, h0, h1, ?_, ?_, h4, hbs0, rfl, trivial, ?_⟩
        · rw [h2]
          have e : (z₄.comap (b16 C)).regs CollStartW.pr = Rp := by
            show z₄.regs csR = Rp; subst hz₄; wram_simp
          rw [e]
          exact (hR.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, hlowF c hc]).mono
            (by omega)
        · rw [h3]
          have e : (z₄.comap (b16 C)).regs CollStartW.pbis = F₁ := by
            show z₄.regs csBis = F₁; subst hz₄; wram_simp
          rw [e]
          exact (hI₂'.mono_mem fun c hc => by
            rw [hm c (by omega)]; show z₄.mem c = _; rw [em₄, u₃low c hc]).mono (by omega)
        · rw [h6]
          have e : (z₄.comap (b16 C)).regs CollStartW.pX = Sp := by
            show z₄.regs csX = Sp; subst hz₄; wram_simp
          rw [e]
          exact (hSs₃.mono_mem fun c hc => by
            rw [hm c hc]; show z₄.mem c = _; rw [em₄]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₄ ⟨⟨hY₄, hfr₄, hmem₄⟩, hframe₄⟩
  have hY₄' : GYieldAt coRep (setStateRep O) w u₄.mem (u₄.regs csRes)
      (.call (setMk N (neInst xs bs[0]) D) (.ne N xs D bs 0 [])) (u₄.regs csFr) := hY₄
  have hfr₄' : u₄.regs csFr = F₃ + CollStartW.alloc := hfr₄
  have ht : BundlesW.time (xs.L.map key).length N = BundlesW.time xs.L.length N := by
    rw [List.length_map]
  wram_exec
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩
  · wram_simp
    simp only [List.getElem_map]
    exact hY₄'
  · wram_simp
    rw [hmem₄ c (by omega), em₄, hlowF c hc]

end NeP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
