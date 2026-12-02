import ShortestVectorLIP.WordRAM.SW19.CoSetStart4

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 2 (M9, W5)

The case "(D) fails" of `clSet` (two classes of canonical triples at least). It proves no numbered
statement of [SW19] or of the paper.

* `CoSet.TripleP C`: from the keys `ser (tripleObj A C p)` of the entries (at `qX`), the classes
  (`OrdClassesW` on the pointer pairs of `L`, `forall₂_ordClasses_zip`), the instances
  `tripleInsts (ser O) x` (`RecsW`) and the iterated CL_Set instance (`IterStepW 4 1`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace PhaseW

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `OrdClassesW.pe` (also `BundlesW.pe`) in the bank. -/
abbrev ocPe : Fin (64 + bkP C) := b80 C OrdClassesW.pe
/-- `OrdClassesW.pk` in the bank. -/
abbrev ocPk : Fin (64 + bkP C) := b80 C OrdClassesW.pk
/-- `OrdClassesW.frontier` in the bank. -/
abbrev ocFr : Fin (64 + bkP C) := b80 C OrdClassesW.frontier
/-- `OrdClassesW.res` in the bank. -/
abbrev ocRes : Fin (64 + bkP C) := b80 C OrdClassesW.res
/-- `RecsW.pq` in the bank. -/
abbrev rcPq : Fin (64 + bkP C) := b16 C RecsW.pq
/-- `RecsW.pa` in the bank. -/
abbrev rcPa : Fin (64 + bkP C) := b16 C RecsW.pa
/-- `RecsW.pb` in the bank. -/
abbrev rcPb : Fin (64 + bkP C) := b16 C RecsW.pb
/-- `RecsW.frontier` in the bank. -/
abbrev rcFr : Fin (64 + bkP C) := b16 C RecsW.frontier
/-- `RecsW.res` in the bank. -/
abbrev rcRes : Fin (64 + bkP C) := b16 C RecsW.res

end Roles

/-- The inputs of `OrdClassesW` and `RecsW` in the bank are distinct. -/
theorem roles3 (C : MembershipCode O) :
    (ocPe (C := C)) ≠ ocPk ∧ (ocPe (C := C)) ≠ ocFr ∧ (ocPk (C := C)) ≠ ocFr ∧
    (rcPq (C := C)) ≠ rcPa ∧ (rcPq (C := C)) ≠ rcPb ∧ (rcPq (C := C)) ≠ rcFr ∧
    (rcPa (C := C)) ≠ rcPb ∧ (rcPa (C := C)) ≠ rcFr ∧ (rcPb (C := C)) ≠ rcFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [pb] at this

section Codes

variable (C : MembershipCode O)

/-- `OrdClassesW` in the bank. -/
def ocCode : Code .standard (64 + bkP C) := OrdClassesW.program.rename (b80 C)
/-- `BundlesW` in the bank. -/
def buCode : Code .standard (64 + bkP C) := BundlesW.program.rename (b80 C)
/-- `RecsW` in the bank. -/
def recsCode : Code .standard (64 + bkP C) := RecsW.program.rename (b16 C)

end Codes

end PhaseW

open PhaseW

/-- A bound on the lengths of a list of keys. -/
def keyMax (ks : List (List ℕ)) : ℕ := (ks.map List.length).foldr max 0

theorem le_keyMax {ks : List (List ℕ)} {s : List ℕ} (hs : s ∈ ks) : s.length ≤ keyMax ks := by
  induction ks with
  | nil => simp at hs
  | cons k ks ih =>
    simp only [keyMax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hs with rfl | hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)

/-! ### The case "(D) fails" -/

namespace TripleP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The case "(D) fails"**: the classes of the canonical triples, their instances, the iterated
CL_Set instance. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; pzero ← #0;
  ocPe ← qL; ocPk ← qX; ocFr ← qFr; ⟪ocCode C⟫; p1 ← ocRes; qFr ← ocFr;
  rcPq ← p1; rcPa ← qA; rcPb ← qC; rcFr ← qFr; ⟪recsCode C⟫; p2 ← rcRes; qFr ← rcFr;
  itN ← qN; itXs ← p2; itIdx ← pzero; itD ← qD; itFr ← qFr; ⟪iterCode C 4 1⟫; qRes ← itRes;
  qFr ← itFr ]

/-- The instruction bound (`n` entries, keys of length at most `ℓ`, `c` classes). -/
def time (n ℓ c : ℕ) : ℕ := OrdClassesW.time n ℓ + RecsW.time c + IterStepW.time + 40

/-- The cells allocated. -/
def alloc (n c : ℕ) : ℕ := OrdClassesW.alloc n + RecsW.alloc c + IterStepW.alloc

set_option maxHeartbeats 16000000 in
/-- **The case "(D) fails" on the word RAM**: from the keys of the canonical triples at `qX`, the
outcome record of the iterated CL_Set instance on `tripleInsts (ser O) x` with `Δρ`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f ℓ : ℕ} {xs : SetInst N}
    {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hL : SetListAt w x.mem (x.regs qL) xs.L f) (hA : VSetAt w x.mem (x.regs qA) xs.A f)
    (hC : VSetAt w x.mem (x.regs qC) xs.C f) (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hK : WordListListAt w x.mem (x.regs qX)
      (xs.L.map fun p => ser O (tripleObj xs.A xs.C p)) f)
    (hℓ : ∀ s ∈ xs.L.map (fun p => ser O (tripleObj xs.A xs.C p)), s.length ≤ ℓ)
    (hfit : Fits w (f + alloc xs.L.length (tripleInsts (ser O) xs).length)) :
    ∃ y, ExecWithin w (program C) x y
        (time xs.L.length ℓ (tripleInsts (ser O) xs).length) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (iterStep (setMk N) (tripleInsts (ser O) xs) (.iterSet N (tripleInsts (ser O) xs)) 0 D)
        (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc xs.L.length (tripleInsts (ser O) xs).length ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Lp, hLp⟩ : ∃ v, x.regs qL = v := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  obtain ⟨Kp, hKp⟩ : ∃ v, x.regs qX = v := ⟨_, rfl⟩
  rw [hLp] at hL
  rw [hAp] at hA
  rw [hCp] at hC
  rw [hDp] at hD
  rw [hKp] at hK
  obtain ⟨hpl, hrel⟩ := SetListAt.ptrs hL
  set key : LCoset N × LCoset N → List ℕ := fun p => ser O (tripleObj xs.A xs.C p) with hkey
  set cls := ordClasses key xs.L with hcls
  have hti : tripleInsts (ser O) xs = cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N) := rfl
  rw [hti] at hfit ⊢
  rw [List.length_map] at hfit ⊢
  have hal : alloc xs.L.length cls.length = OrdClassesW.alloc xs.L.length + RecsW.alloc cls.length +
      IterStepW.alloc := rfl
  have hia : IterStepW.alloc = 12 := rfl
  have hra : RecsW.alloc cls.length = 4 * cls.length + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := roles3 C
  obtain ⟨-, -, -, -, -, -, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := roles C
  unfold program
  wram_exec [hLp, hKp, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (OrdClassesW.exec hw (z₁.comap (b80 C)) (es := setPtrs x.mem Lp xs.L.length)
      (ks := xs.L.map key) (f := f) (ℓ := ℓ)
      (by show z₁.regs ocFr = f; subst hz₁; wram_simp)
      (by show PairListAt w z₁.mem (z₁.regs ocPe) _ f
          have e : z₁.regs ocPe = Lp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hpl)
      (by show WordListListAt w z₁.mem (z₁.regs ocPk) _ f
          have e : z₁.regs ocPk = Kp := by subst hz₁; wram_simp
          rw [em₁, e]; exact hK)
      (by simp) hℓ (hfit.of_le (by simp only [List.length_map]; omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hres₁, hE₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₁.regs ocRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs ocFr = v := ⟨_, rfl⟩
  have hres₁' : f ≤ Q := by rw [← hQ]; exact hres₁
  have hhi₁' : F₁ ≤ f + OrdClassesW.alloc (xs.L.map key).length := by rw [← hF₁]; exact hhi₁
  rw [List.length_map] at hhi₁'
  have hE₁' : PairListListAt w u₁.mem Q
      ((ordClasses Prod.snd ((setPtrs x.mem Lp xs.L.length).zip (xs.L.map key))).map
        (List.map Prod.fst)) F₁ := by rw [← hQ, ← hF₁]; exact hE₁
  have hQf : Q < F₁ := by have := hE₁'.1; omega
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hbs : SetListListAt w u₁.mem Q cls F₁ :=
    setListListAt_of hE₁' ((forall₂_ordClasses_zip key hrel).imp fun _ _ h =>
      h.imp fun _ _ h' => (h'.mono_mem u₁low).mono (by omega))
  have u₁A : u₁.regs qA = Ap := by rw [k₁ qA (by simp)]; subst hz₁; wram_simp [hAp]
  have u₁C : u₁.regs qC = Cp := by rw [k₁ qC (by simp)]; subst hz₁; wram_simp [hCp]
  wram_exec [hQ, hF₁, u₁A, u₁C]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (RecsW.exec (z₂.comap (b16 C)) (N := N) (f := F₁) (bs := cls) (A' := xs.A)
      (C' := xs.C)
      (by show z₂.regs rcFr = F₁; subst hz₂; wram_simp)
      (by show SetListListAt w z₂.mem (z₂.regs rcPq) cls F₁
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
  have hfr₂' : u₂.regs rcFr = F₁ + RecsW.alloc cls.length := hfr₂
  have hI₂' : SetInstListAt w u₂.mem F₁ (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))
      (F₁ + RecsW.alloc cls.length) := by rw [← hfr₂']; exact hI₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂N : u₂.regs qN = N := by
    rw [k₂ qN (by simp)]; subst hz₂; wram_simp; rw [k₁ qN (by simp)]; subst hz₁; wram_simp [hN]
  have u₂D : u₂.regs qD = Dp := by
    rw [k₂ qD (by simp)]; subst hz₂; wram_simp; rw [k₁ qD (by simp)]; subst hz₁; wram_simp [hDp]
  have u₂zero : u₂.regs pzero = 0 := by
    rw [k₂ pzero (by simp)]; subst hz₂; wram_simp; rw [k₁ pzero (by simp)]; subst hz₁; wram_simp
  wram_exec [hres₂', hfr₂', u₂N, u₂D, u₂zero]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  obtain ⟨hs1, hs2⟩ := IterStepW.set_hyps (O := O) (w := w)
    (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N)) D
  wram_call (IterStepW.exec (O := O) 4 1 (by omega) (by omega) (z₃.comap (b16 C))
      (f := F₁ + RecsW.alloc cls.length) (i := 0) (mk := setMk N)
      (xs := cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))
      (emb := SetCoSt.iterSet N (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))) (Λ := D)
      (fun m q f => SetInstListAt w m q (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N)) f)
      (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hs1 hs2
      (by show z₃.regs itFr = _; subst hz₃; wram_simp)
      (by show z₃.regs itN = N; subst hz₃; wram_simp)
      (by show SetInstListAt w z₃.mem (z₃.regs itXs) _ _
          have e : z₃.regs itXs = F₁ := by subst hz₃; wram_simp
          rw [em₃, e]; exact hI₂')
      (by show z₃.regs itIdx = 0; subst hz₃; wram_simp)
      (by show LCosetAt w z₃.mem (z₃.regs itD) D _
          have e : z₃.regs itD = Dp := by subst hz₃; wram_simp
          rw [em₃, e]
          exact (hD.mono_mem fun c hc => by
            rw [u₂low c (by omega), u₁low c hc]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hY₃, hlo₃, hhi₃, hmem₃⟩, hframe₃⟩
  have hY₃' : GYieldAt coRep (setStateRep O) w u₃.mem (u₃.regs itRes)
      (iterStep (setMk N) (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))
        (.iterSet N (cls.map fun b => (⟨b, xs.A, xs.C⟩ : SetInst N))) 0 D) (u₃.regs itFr) := hY₃
  have hlo₃' : F₁ + RecsW.alloc cls.length ≤ u₃.regs itFr := hlo₃
  have hhi₃' : u₃.regs itFr ≤ F₁ + RecsW.alloc cls.length + IterStepW.alloc := hhi₃
  have ht : OrdClassesW.time (xs.L.map key).length ℓ = OrdClassesW.time xs.L.length ℓ := by
    rw [List.length_map]
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hY₃', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩
  wram_simp
  rw [hmem₃ c (by omega), em₃, u₂low c (by omega), u₁low c hc]

end TripleP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
