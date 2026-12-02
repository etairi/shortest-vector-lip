import ShortestVectorLIP.WordRAM.SW19.CoSetStart9
import ShortestVectorLIP.WordRAM.SW19.CoSetFlat2

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 6 (M9, W5)

The case `|A| ≤ 1` of `clSet` (`smallStep`). It proves no numbered statement of [SW19] or of the
paper.

* `CoSet.SmallP C`: the keys `smallKey (ser O) A p` (`MapRevW SmallKeyB`), the ordered partition
  (`OrdClassesW`, `forall₂_ordClasses_zip`), the list `smallList` (`FlatSmallW`) and the iterated
  CL_Int instance on it (`IterStepW 2 0`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace PhaseW

variable {O : MembershipOracle}

theorem le_24 (C : MembershipCode O) : 24 ≤ bkP C := by unfold bkP; omega

section Roles

variable {C : MembershipCode O}

/-- `FlatSmallW.pq` in the bank. -/
abbrev fsQ : Fin (64 + bkP C) := pb C (le_24 C) FlatSmallW.pq
/-- `FlatSmallW.frontier` in the bank. -/
abbrev fsFr : Fin (64 + bkP C) := pb C (le_24 C) FlatSmallW.frontier
/-- `FlatSmallW.res` in the bank. -/
abbrev fsRes : Fin (64 + bkP C) := pb C (le_24 C) FlatSmallW.res

end Roles

theorem roles6 (C : MembershipCode O) : (fsQ (C := C)) ≠ fsFr := by
  intro e; have := congrArg Fin.val e; simp [pb] at this

/-- `FlatSmallW` in the bank. -/
def fsCode (C : MembershipCode O) : Code .standard (64 + bkP C) :=
  FlatSmallW.program.rename (pb C (le_24 C))

end PhaseW

open PhaseW

/-! ### The case `|A| ≤ 1` -/

namespace SmallP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The case `|A| ≤ 1`**: the keys `A^τ`, the ordered partition, `smallList`, the iterated
CL_Int instance. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; pzero ← #0;
  pt ← *qL; mpN ← pt; mpE0 ← qL; mpE1 ← qA; mpBeta ← qBeta; mpHalf ← qHalf; mpFr ← qFr;
  ⟪mapCode C (SmallKeyB.program C)⟫; p1 ← mpOut; qFr ← mpFr;
  ocPe ← qL; ocPk ← p1; ocFr ← qFr; ⟪ocCode C⟫; p2 ← ocRes; qFr ← ocFr;
  fsQ ← p2; fsFr ← qFr; ⟪fsCode C⟫; p3 ← fsRes; qFr ← fsFr;
  itN ← qN; itXs ← p3; itIdx ← pzero; itD ← qD; itFr ← qFr; ⟪iterCode C 2 0⟫; qRes ← itRes;
  qFr ← itFr ]

/-- The instruction bound (degree `N`, `n` entries, `n'` = `objSize (vsetObj A)`, keys of length
at most `ℓ`, `c` classes, `T` entries in the classes). -/
def time (N n n' ℓ c T : ℕ) : ℕ :=
  MapRevW.time (fun _ => SmallKeyB.time C N n') n + OrdClassesW.time n ℓ +
    FlatSmallW.time c T + IterStepW.time + 60

/-- The cells allocated. -/
def alloc (N n n' T : ℕ) : ℕ :=
  MapRevW.alloc (fun _ => SmallKeyB.alloc C N n') n + 1 + OrdClassesW.alloc n + (2 * T + 1) +
    IterStepW.alloc

set_option maxHeartbeats 32000000 in
/-- **The case `|A| ≤ 1` on the word RAM**: the outcome record of the iterated CL_Int instance on
`smallList (ser O) x` with `Δρ`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hL : SetListAt w x.mem (x.regs qL) xs.L f) (hA : VSetAt w x.mem (x.regs qA) xs.A f)
    (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hbeta : x.regs qBeta = radix w) (hhalf : x.regs qHalf = w / 2)
    (hfit : Fits w (f + alloc C N xs.L.length (Keys.objSize (vsetObj xs.A))
      (smallSorted (ser O) xs).length)) :
    ∃ y, ExecWithin w (program C) x y (time C N xs.L.length (Keys.objSize (vsetObj xs.A))
        (keyMax (xs.L.map (smallKey (ser O) xs.A))) (ordClasses (smallKey (ser O) xs.A) xs.L).length
        (smallSorted (ser O) xs).length) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (iterStep (intMk N) (smallList (ser O) xs) (.iterInt N (smallList (ser O) xs)) 0 D)
        (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc C N xs.L.length (Keys.objSize (vsetObj xs.A))
        (smallSorted (ser O) xs).length ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hDp] at hD
  obtain ⟨hpl, hrel⟩ := SetListAt.ptrs hL
  set key := smallKey (ser O) xs.A with hkey
  set n' := Keys.objSize (vsetObj xs.A) with hn'
  set cls := ordClasses key xs.L with hcls
  have hss : smallSorted (ser O) xs = cls.flatten := rfl
  have hsl : smallList (ser O) xs = cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd := rfl
  rw [hss] at hfit ⊢
  rw [hsl]
  have hLc : x.mem Lp = xs.L.length := hL.2.1
  have hLf : Lp + 1 + 2 * xs.L.length ≤ f := hL.1
  have hal : alloc C N xs.L.length n' cls.flatten.length =
      MapRevW.alloc (fun _ => SmallKeyB.alloc C N n') xs.L.length + 1 +
      OrdClassesW.alloc xs.L.length + (2 * cls.flatten.length + 1) + IterStepW.alloc := rfl
  have hia : IterStepW.alloc = 12 := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, -⟩ := roles4 C
  obtain ⟨d1, d2, d3, -⟩ := roles3 C
  obtain ⟨-, -, -, -, -, -, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := roles C
  have r6 := roles6 C
  unfold program
  wram_exec [hLp, hLc, hAp, hf, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  -- the keys
  wram_call (MapRevW.exec (SmallKeyB.program C) (z₁.comap (bmap C)) (n := xs.L.length) (f₀ := f)
      (fun k m p f => WordListAt w m p ((xs.L.map key).getD k []) f)
      (fun _ => SmallKeyB.time C N n') (fun _ => SmallKeyB.alloc C N n')
      (fun _ _ _ _ _ h hm => h.mono_mem hm) (fun _ _ _ _ _ h hf => h.mono hf)
      (fun k hk y hyk _ hkept hylow hylo hyfit => by
        have e0 : y.regs MapChainW.mE0 = Lp := by
          rw [hkept.2 MapChainW.mE0 (by simp) (by simp)]
          show z₁.regs mpE0 = Lp
          subst hz₁; wram_simp
        have e1 : y.regs MapChainW.mE1 = Ap := by
          rw [hkept.2 MapChainW.mE1 (by simp) (by simp)]
          show z₁.regs mpE1 = Ap
          subst hz₁; wram_simp
        have eb : y.regs MapChainW.mBeta = radix w := by
          rw [hkept.2 MapChainW.mBeta (by simp) (by simp)]
          show z₁.regs mpBeta = radix w
          subst hz₁; wram_simp
        have eh : y.regs MapChainW.mHalf = w / 2 := by
          rw [hkept.2 MapChainW.mHalf (by simp) (by simp)]
          show z₁.regs mpHalf = w / 2
          subst hz₁; wram_simp
        have hyl : ∀ c < f, y.mem c = x.mem c := fun c hc => by
          rw [hylow c hc]; show z₁.mem c = _; rw [em₁]
        obtain ⟨z, hz, hV, h1, h2, h3, h4⟩ := SmallKeyB.exec C hw y (N := N)
          (F := y.regs MapChainW.mFr) (k := k) (L := xs.L) (A := xs.A) rfl hyk hk
          (by rw [e0]; exact (hL.mono_mem hyl).mono hylo)
          (by rw [e1]; exact (hA.mono_mem hyl).mono hylo) eb eh hyfit
        refine ⟨z, hz, ?_, h1, h2, h3, h4⟩
        have e : (xs.L.map key).getD k [] = smallKey (ser O) xs.A xs.L[k] := by
          rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
        rw [e]; exact hV)
      (by show z₁.regs mpFr = f; subst hz₁; wram_simp)
      (by show z₁.regs mpN = xs.L.length; subst hz₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hlo₁, hcnt₁, harr₁, hend₁, hhi₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  obtain ⟨Kp, hKp⟩ : ∃ v, u₁.regs mpOut = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs mpFr = v := ⟨_, rfl⟩
  have hlo₁' : f ≤ Kp := by rw [← hKp]; exact hlo₁
  have hend₁' : Kp + 1 + xs.L.length = F₁ := by rw [← hKp, ← hF₁]; exact hend₁
  have hhi₁' : F₁ ≤ f + MapRevW.alloc (fun _ => SmallKeyB.alloc C N n') xs.L.length := by
    rw [← hF₁]; exact hhi₁
  have hK₁ : WordListListAt w u₁.mem Kp (xs.L.map key) F₁ := by
    refine wordListListAt_of_arr (by simp; omega) (by rw [← hKp]; simpa using hcnt₁)
      fun i hi => ?_
    have := harr₁ i (by simpa using hi)
    rw [hKp, hF₁] at this
    exact this
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁L : u₁.regs qL = Lp := by rw [k₁ qL (by simp)]; subst hz₁; wram_simp [hLp]
  -- the ordered partition
  wram_exec [hKp, hF₁, u₁L]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (OrdClassesW.exec hw (z₂.comap (b80 C)) (es := setPtrs x.mem Lp xs.L.length)
      (ks := xs.L.map key) (f := F₁) (ℓ := keyMax (xs.L.map key))
      (by show z₂.regs ocFr = F₁; subst hz₂; wram_simp)
      (by show PairListAt w z₂.mem (z₂.regs ocPe) _ F₁
          have e : z₂.regs ocPe = Lp := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hpl.mono_mem u₁low).mono (by omega))
      (by show WordListListAt w z₂.mem (z₂.regs ocPk) _ F₁
          have e : z₂.regs ocPk = Kp := by subst hz₂; wram_simp
          rw [em₂, e]; exact hK₁)
      (by simp) (fun s hs => le_keyMax hs) (hfit.of_le (by simp only [List.length_map]; omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hE₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₂.regs ocRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs ocFr = v := ⟨_, rfl⟩
  have hres₂' : F₁ ≤ Q := by rw [← hQ]; exact hres₂
  have hhi₂' : F₂ ≤ F₁ + OrdClassesW.alloc (xs.L.map key).length := by rw [← hF₂]; exact hhi₂
  rw [List.length_map] at hhi₂'
  have hE₂' : PairListListAt w u₂.mem Q
      ((ordClasses Prod.snd ((setPtrs x.mem Lp xs.L.length).zip (xs.L.map key))).map
        (List.map Prod.fst)) F₂ := by rw [← hQ, ← hF₂]; exact hE₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hlow2 : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  have hlo₂ : F₁ ≤ F₂ := by have := hE₂'.1; omega
  have hbs : SetListListAt w u₂.mem Q cls F₂ :=
    setListListAt_of hE₂' ((forall₂_ordClasses_zip key hrel).imp fun _ _ h =>
      h.imp fun _ _ h' => (h'.mono_mem hlow2).mono (by omega))
  -- the list `smallList`
  wram_exec [hQ, hF₂]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (FlatSmallW.exec (z₃.comap (pb C (le_24 C))) (N := N) (f := F₂) (cls := cls)
      (by show z₃.regs fsFr = F₂; subst hz₃; wram_simp)
      (by show SetListListAt w z₃.mem (z₃.regs fsQ) cls F₂
          have e : z₃.regs fsQ = Q := by subst hz₃; wram_simp
          rw [em₃, e]; exact hbs)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hres₃, hX₃, hfr₃, hmem₃, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => pb_ne C _ l j hj
  have hres₃' : u₃.regs fsRes = F₂ := hres₃
  have hfr₃' : u₃.regs fsFr = F₂ + 2 * cls.flatten.length + 1 := hfr₃
  have hX₃' : LCosetListAt w u₃.mem F₂ (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
      (F₂ + 2 * cls.flatten.length + 1) := by rw [← hfr₃']; exact hX₃
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃N : u₃.regs qN = N := by
    rw [k₃ qN (by simp)]; subst hz₃; wram_simp; rw [k₂ qN (by simp)]; subst hz₂; wram_simp
    rw [k₁ qN (by simp)]; subst hz₁; wram_simp [hN]
  have u₃D : u₃.regs qD = Dp := by
    rw [k₃ qD (by simp)]; subst hz₃; wram_simp; rw [k₂ qD (by simp)]; subst hz₂; wram_simp
    rw [k₁ qD (by simp)]; subst hz₁; wram_simp [hDp]
  have u₃zero : u₃.regs pzero = 0 := by
    rw [k₃ pzero (by simp)]; subst hz₃; wram_simp; rw [k₂ pzero (by simp)]; subst hz₂; wram_simp
    rw [k₁ pzero (by simp)]; subst hz₁; wram_simp
  have hlow3 : ∀ c < f, u₃.mem c = x.mem c := fun c hc => by
    rw [u₃low c (by omega), hlow2 c hc]
  -- the iterated CL_Int instance
  wram_exec [hres₃', hfr₃', u₃N, u₃D, u₃zero]
  refine WP.name fun z₄ hz₄ => ?_
  have em₄ : z₄.mem = u₃.mem := by subst hz₄; rfl
  obtain ⟨hs1, hs2⟩ := IterStepW.int_hyps (O := O) (w := w)
    (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd) D
  wram_call (IterStepW.exec (O := O) 2 0 (by omega) (by omega) (z₄.comap (b16 C))
      (f := F₂ + 2 * cls.flatten.length + 1) (i := 0) (mk := intMk N)
      (xs := cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
      (emb := SetCoSt.iterInt N (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)) (Λ := D)
      (fun m q f => LCosetListAt w m q (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd) f)
      (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hs1 hs2
      (by show z₄.regs itFr = _; subst hz₄; wram_simp)
      (by show z₄.regs itN = N; subst hz₄; wram_simp)
      (by show LCosetListAt w z₄.mem (z₄.regs itXs) _ _
          have e : z₄.regs itXs = F₂ := by subst hz₄; wram_simp
          rw [em₄, e]; exact hX₃')
      (by show z₄.regs itIdx = 0; subst hz₄; wram_simp)
      (by show LCosetAt w z₄.mem (z₄.regs itD) D _
          have e : z₄.regs itD = Dp := by subst hz₄; wram_simp
          rw [em₄, e]
          exact (hD.mono_mem hlow3).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₄ ⟨⟨hY₄, hlo₄, hhi₄, hmem₄⟩, hframe₄⟩
  have hY₄' : GYieldAt coRep (setStateRep O) w u₄.mem (u₄.regs itRes)
      (iterStep (intMk N) (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)
        (.iterInt N (cls.flatten.map Prod.fst ++ cls.flatten.map Prod.snd)) 0 D)
      (u₄.regs itFr) := hY₄
  have hlo₄' : F₂ + 2 * cls.flatten.length + 1 ≤ u₄.regs itFr := hlo₄
  have hhi₄' : u₄.regs itFr ≤ F₂ + 2 * cls.flatten.length + 1 + IterStepW.alloc := hhi₄
  have ht : OrdClassesW.time (xs.L.map key).length (keyMax (xs.L.map key)) =
      OrdClassesW.time xs.L.length (keyMax (xs.L.map key)) := by rw [List.length_map]
  wram_exec
  refine ⟨by unfold time; rw [ht]; omega, by wram_simp; exact hY₄', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩
  wram_simp
  rw [hmem₄ c (by omega), em₄, hlow3 c hc]

end SmallP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
