import ShortestVectorLIP.WordRAM.SW19.CoSetStart11

/-!
# [SW19, Lemma 15] on the word RAM: the leaf cases of the first transition of CL_Set (M9, W5)

The cases of `setCoStart` that run one phase and write its outcome record (`|L| = 0`, `|A| ≤ 1`,
"(D) fails", the transitive case, "some `A_{i,1}` differ"), as codes of the dispatcher of
`WordRAM/SW19/CoSetStart9.lean`: the phase interface (`setupCode`), the extra inputs, the phase
and the copy of its outcome (`leafCode`). Each case has a bound `…Cost` on its instructions and
on the cells it allocates. It proves no numbered statement of [SW19] or of the paper.

* `CoSet.SetStartW.nil_exec`, `small_exec`, `triple_exec`, `trans_exec`, `ne_exec`: from the
  context `Ctx`, the outcome record of the corresponding branch of `setCoStart`.
* `CoSet.setHd_eq_getElem`, `CoSet.vsetListAt_of_wordListListAt`: the first entry of a nonempty
  list, and stored flag lists as stored sets of vertices.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### Two helpers -/

/-- The first entry of a nonempty list `L`. -/
theorem setHd_eq_getElem {N : ℕ} (xs : SetInst N) (hne : xs.L ≠ []) :
    setHd xs = xs.L[0]'(List.length_pos_of_ne_nil hne) := by
  obtain ⟨p, l, hx⟩ := List.exists_cons_of_ne_nil hne
  simp only [setHd, firstPair, hx, List.headD_cons, List.getElem_cons_zero]

/-- **Stored flag lists are stored sets of vertices.** -/
theorem vsetListAt_of_wordListListAt {w : ℕ} {m : ℕ → ℕ} {q f N : ℕ}
    {As : List (Finset (Fin N))} (h : WordListListAt w m q (As.map vflags) f) :
    VSetListAt w m q As f := by
  obtain ⟨hq, hlen, hl⟩ := h
  simp only [List.length_map] at hq hlen
  refine ⟨hq, hlen, fun k hk => ?_⟩
  have e := hl k (by simpa using hk)
  rw [List.getElem_map] at e
  exact vsetAt_iff_wordListAt.2 e

/-- The keys of the canonical triples. -/
def tripleKeys (O : MembershipOracle) {N : ℕ} (xs : SetInst N) : List (List ℕ) :=
  xs.L.map fun p => ser O (tripleObj xs.A xs.C p)

namespace SetStartW

open PhaseW

variable {O : MembershipOracle}

/-! ### The codes -/

section Codes

variable (C : MembershipCode O)

/-- **The case `|L| = 0`.** -/
def nilCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; ⟪leafCode C (NilP.program C)⟫ ]

/-- **The case `|A| ≤ 1`.** -/
def smallCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; ⟪leafCode C (SmallP.program C)⟫ ]

/-- **The case "(D) fails"** (the keys of the canonical triples at `sK`). -/
def tripleCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; φX ← sK; ⟪leafCode C (TripleP.program C)⟫ ]

/-- **The transitive case.** -/
def transCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; ⟪leafCode C (TransP.program C)⟫ ]

/-- **The case "some `A_{i,1}` differ"** (the canonical orbits at `sOs`). -/
def neCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; φX ← sOs; ⟪leafCode C (NeP.program C)⟫ ]

end Codes

/-! ### The costs (instructions and cells) -/

section Costs

variable (C : MembershipCode O)

/-- The bound of `nilCode`. -/
def nilCost (N : ℕ) : ℕ := NilP.time C N + NilP.alloc C N + 20

/-- The bound of `smallCode`. -/
def smallCost {N : ℕ} (xs : SetInst N) : ℕ :=
  SmallP.time C N xs.L.length (Keys.objSize (vsetObj xs.A))
      (keyMax (xs.L.map (smallKey (ser O) xs.A))) (ordClasses (smallKey (ser O) xs.A) xs.L).length
      (smallSorted (ser O) xs).length +
    SmallP.alloc C N xs.L.length (Keys.objSize (vsetObj xs.A)) (smallSorted (ser O) xs).length + 20

/-- The bound of `tripleCode`. -/
def tripleCost (O : MembershipOracle) {N : ℕ} (xs : SetInst N) : ℕ :=
  TripleP.time xs.L.length (keyMax (tripleKeys O xs)) (tripleInsts (ser O) xs).length +
    TripleP.alloc xs.L.length (tripleInsts (ser O) xs).length + 20

/-- The bound of `transCode`. -/
def transCost {N : ℕ} (xs : SetInst N) : ℕ :=
  TransP.time C xs (transB half xs) + TransP.alloc C xs (transB half xs) + 20

/-- The bound of `neCode`. -/
def neCost {N : ℕ} (xs : SetInst N) : ℕ :=
  NeP.time xs.L.length (neBundles minOrbit xs) +
    NeP.alloc N xs.L.length (neBundles minOrbit xs).length + 20

end Costs

/-! ### The leaf cases on the word RAM -/

section Leaves

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The case `|L| = 0` on the word RAM**, from the context. -/
theorem nil_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f) (hfit : Fits w (f + nilCost C N)) :
    ∃ y, ExecWithin w (nilCode C) z y (nilCost C N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (iterStep (intMk N) [liftLabel O xs.A, liftLabel O xs.C]
          (.iterInt N [liftLabel O xs.A, liftLabel O xs.C]) 0 D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + nilCost C N ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  have hc : nilCost C N = NilP.time C N + NilP.alloc C N + 20 := rfl
  unfold nilCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (NilP.program C) z₁ (f := f)
    (NilP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (A := xs.A) (Cs := xs.C) (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show VSetAt w z₁.mem (z₁.regs φC) xs.C f
          rw [em₁]; subst hz₁; wram_simp; exact hz.c)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      (by show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta])
      (by show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half])
      (hfit.of_le (by omega)))
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

set_option maxHeartbeats 16000000 in
/-- **The case `|A| ≤ 1` on the word RAM**, from the context. -/
theorem small_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f) (hfit : Fits w (f + smallCost C xs)) :
    ∃ y, ExecWithin w (smallCode C) z y (smallCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (iterStep (intMk N) (smallList (ser O) xs) (.iterInt N (smallList (ser O) xs)) 0 D)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + smallCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  have hc : smallCost C xs =
      SmallP.time C N xs.L.length (Keys.objSize (vsetObj xs.A))
        (keyMax (xs.L.map (smallKey (ser O) xs.A)))
        (ordClasses (smallKey (ser O) xs.A) xs.L).length (smallSorted (ser O) xs).length +
      SmallP.alloc C N xs.L.length (Keys.objSize (vsetObj xs.A))
        (smallSorted (ser O) xs).length + 20 := rfl
  unfold smallCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (SmallP.program C) z₁ (f := f)
    (SmallP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (xs := xs) (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      (by show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta])
      (by show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half])
      (hfit.of_le (by omega)))
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

set_option maxHeartbeats 16000000 in
/-- **The case "(D) fails" on the word RAM**, from the context and the keys of the canonical
triples at `sK`. -/
theorem triple_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f)
    (hK : WordListListAt w z.mem (z.regs sK) (tripleKeys O xs) f)
    (hfit : Fits w (f + tripleCost O xs)) :
    ∃ y, ExecWithin w (tripleCode C) z y (tripleCost O xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (iterStep (setMk N) (tripleInsts (ser O) xs) (.iterSet N (tripleInsts (ser O) xs)) 0 D)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + tripleCost O xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  have hc : tripleCost O xs =
      TripleP.time xs.L.length (keyMax (tripleKeys O xs)) (tripleInsts (ser O) xs).length +
      TripleP.alloc xs.L.length (tripleInsts (ser O) xs).length + 20 := rfl
  have nk : ∀ j : Fin (64 + bkP C), sph C j ≠ sK := fun j => sb_ne C _ j sK (by simp)
  unfold tripleCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (TripleP.program C) z₁ (f := f)
    (TripleP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (ℓ := keyMax (tripleKeys O xs))
      (xs := xs) (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show VSetAt w z₁.mem (z₁.regs φC) xs.C f
          rw [em₁]; subst hz₁; wram_simp; exact hz.c)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      (by show WordListListAt w z₁.mem (z₁.regs φX) (tripleKeys O xs) f
          rw [em₁]; subst hz₁; wram_simp [nk]; exact hK)
      (fun s hs => le_keyMax hs)
      (hfit.of_le (by omega)))
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

set_option maxHeartbeats 16000000 in
/-- **The transitive case on the word RAM**, from the context, for nonempty `L`. -/
theorem trans_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f) (hne : xs.L ≠ [])
    (hfit : Fits w (f + transCost C xs)) :
    ∃ y, ExecWithin w (transCode C) z y (transCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (collectStep ((transInsts (branches O) half (liftRestr O) (ser O) xs).map
            fun y => setMk N y D)
          (.trans N xs D (transInsts (branches O) half (liftRestr O) (ser O) xs))
          (setTransFin O xs D) 0 []) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + transCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  have hc : transCost C xs =
      TransP.time C xs (transB half xs) + TransP.alloc C xs (transB half xs) + 20 := rfl
  unfold transCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (TransP.program C) z₁ (f := f)
    (TransP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (xs := xs) (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show CoReqAt w z₁.mem (z₁.regs φR) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hz.req)
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show VSetAt w z₁.mem (z₁.regs φC) xs.C f
          rw [em₁]; subst hz₁; wram_simp; exact hz.c)
      (by show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta])
      (by show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half])
      hne (hfit.of_le (by omega)))
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

set_option maxHeartbeats 16000000 in
/-- **The case "some `A_{i,1}` differ" on the word RAM**, from the context and the canonical
orbits at `sOs`, for nonempty `L`. -/
theorem ne_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f)
    (hO : VSetListAt w z.mem (z.regs sOs) (xs.L.map fun p => minOrbit p.2 xs.A) f)
    (hne : xs.L ≠ []) (hfit : Fits w (f + neCost xs)) :
    ∃ y, ExecWithin w (neCode C) z y (neCost xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (collectStep ((neBundles minOrbit xs).map fun b => setMk N (neInst xs b) D)
          (.ne N xs D (neBundles minOrbit xs)) (setNeFin O xs D (neBundles minOrbit xs)) 0 [])
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + neCost xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  have hc : neCost xs = NeP.time xs.L.length (neBundles minOrbit xs) +
      NeP.alloc N xs.L.length (neBundles minOrbit xs).length + 20 := rfl
  have no : ∀ j : Fin (64 + bkP C), sph C j ≠ sOs := fun j => sb_ne C _ j sOs (by simp)
  unfold neCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (NeP.program C) z₁ (f := f)
    (NeP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (xs := xs) (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show CoReqAt w z₁.mem (z₁.regs φR) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hz.req)
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show VSetAt w z₁.mem (z₁.regs φC) xs.C f
          rw [em₁]; subst hz₁; wram_simp; exact hz.c)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      (by show VSetListAt w z₁.mem (z₁.regs φX) _ f
          rw [em₁]; subst hz₁; wram_simp [no]; exact hO)
      hne (hfit.of_le (by omega)))
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

end Leaves

end SetStartW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
