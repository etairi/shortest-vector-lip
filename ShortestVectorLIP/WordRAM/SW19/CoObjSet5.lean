import ShortestVectorLIP.WordRAM.SW19.CoObjSet4

/-!
# [SW19, Theorem 17] on the word RAM: the keys of the entries of a set (M9, W6)

The first loop of the set case of CL_Object after its entries (`ObjSetFin`): for each entry `Xⱼ`
of the set `X = {X₀, …, X_{t-1}}` with its answer `Λⱼ = (ρⱼ, Sⱼ)`, the program `ObjSetKeysW C`
writes the relabeled entry `Xⱼ^{ρⱼ}` (`RelabelObjW`), its key `kf j = ser (Xⱼ^{ρⱼ})`
(`= cform ser Xⱼ Λⱼ`) and the key `k2 j = ser Λⱼ` of the answer (`SerW C`, twice), and records the
two keys in a chain at the frontier (most recent first). The oracle code runs while no region is
reserved. It proves no numbered statement of [SW19] or of the paper.

Registers `Fin (24 + bkK C)`: the inputs, constants and scratch registers `0, …, 23` and one
shared bank `24 + j` (`kbank`) for `RelabelObjW` and `SerW C`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

/-! ### Level F: the keys -/

/-- The key of entry `j` relabeled by its answer: `ser (Xⱼ^{ρⱼ})`. -/
def objSetKf (O : MembershipOracle) {N : ℕ} (l : List (HFObj N)) (Λs : List (LCoset N))
    (j : ℕ) : List ℕ :=
  ser O (CanonTransporter.relabelObj (Λs.getD j (1, [])).1 (l.getD j (.tuple [])))

/-- The key of the answer of entry `j`: `ser Λⱼ`. -/
def objSetK2 (O : MembershipOracle) {N : ℕ} (Λs : List (LCoset N)) (j : ℕ) : List ℕ :=
  ser O (Λs.getD j (1, [])).obj

namespace ObjSetKeysW

variable {O : MembershipOracle}

/-- The registers of the shared bank. -/
abbrev bkK (C : MembershipCode O) : ℕ := 82 + SerTrans.rT C

/-- The shared bank: register `j` of a routine with at most `bkK C` registers is register
`24 + j`. -/
def kbank (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkK C) (j : Fin kk) : Fin (24 + bkK C) :=
  ⟨24 + j.val, by have := j.2; omega⟩

theorem kbank_injective (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkK C) :
    (kbank C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kbank] at this; exact Fin.ext (by omega)

theorem kbank_ne (C : MembershipCode O) {kk : ℕ} (hk : kk ≤ bkK C) (j : Fin kk)
    (r : Fin (24 + bkK C)) (hr : r.val < 24) : kbank C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [kbank] at this; omega

theorem le_rel (C : MembershipCode O) : 14 + 68 ≤ bkK C := by unfold bkK; omega
theorem le_ser (C : MembershipCode O) : 14 + SerTrans.rT C ≤ bkK C := by unfold bkK; omega

/-- `RelabelObjW` in the shared bank. -/
abbrev rbank (C : MembershipCode O) : Fin (14 + 68) → Fin (24 + bkK C) := kbank C (le_rel C)
/-- `SerW C` in the shared bank. -/
abbrev sbank (C : MembershipCode O) : Fin (14 + SerTrans.rT C) → Fin (24 + bkK C) :=
  kbank C (le_ser C)

section Roles

variable {C : MembershipCode O}

/-- Bank register: the object of `RelabelObjW`. -/
abbrev rPtr : Fin (24 + bkK C) := rbank C GMachineDriver.ptr
/-- Bank register: the frontier of `RelabelObjW`. -/
abbrev rFr : Fin (24 + bkK C) := rbank C GMachineDriver.frontier
/-- Bank register: the permutation of `RelabelObjW`. -/
abbrev rEnv : Fin (24 + bkK C) := rbank C (GMachineDriver.bank RelabelTrans.env)
/-- Bank register: `radix w` for `RelabelObjW`. -/
abbrev rBeta : Fin (24 + bkK C) := rbank C (GMachineDriver.bank RelabelTrans.beta)
/-- Bank register: `w / 2` for `RelabelObjW`. -/
abbrev rHalf : Fin (24 + bkK C) := rbank C (GMachineDriver.bank RelabelTrans.half)
/-- Bank register: the object of `SerW`. -/
abbrev sPtr : Fin (24 + bkK C) := sbank C GMachineDriver.ptr
/-- Bank register: the frontier of `SerW`. -/
abbrev sFr : Fin (24 + bkK C) := sbank C GMachineDriver.frontier
/-- Bank register: `radix w` for `SerW`. -/
abbrev sBeta : Fin (24 + bkK C) := sbank C (GMachineDriver.bank SerTrans.beta)
/-- Bank register: `w / 2` for `SerW`. -/
abbrev sHalf : Fin (24 + bkK C) := sbank C (GMachineDriver.bank SerTrans.half)

end Roles

/-- Input: the set `X` (`HFObjAt`; kept). -/
abbrev px {M : ℕ} : Fin (24 + M) := ⟨0, by omega⟩
/-- Input: the answers (`LCosetListAt`; kept). -/
abbrev pa {M : ℕ} : Fin (24 + M) := ⟨1, by omega⟩
/-- Input: the number of entries (kept). -/
abbrev pn {M : ℕ} : Fin (24 + M) := ⟨2, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (24 + M) := ⟨3, by omega⟩
/-- Output: the chain of the keys. -/
abbrev res {M : ℕ} : Fin (24 + M) := ⟨4, by omega⟩
/-- Input: `radix w` (kept). -/
abbrev beta {M : ℕ} : Fin (24 + M) := ⟨5, by omega⟩
/-- Input: `w / 2` (kept). -/
abbrev half {M : ℕ} : Fin (24 + M) := ⟨6, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (24 + M) := ⟨7, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (24 + M) := ⟨8, by omega⟩
/-- The loop counter (the entry). -/
abbrev k {M : ℕ} : Fin (24 + M) := ⟨9, by omega⟩
/-- Address scratch. -/
abbrev t {M : ℕ} : Fin (24 + M) := ⟨10, by omega⟩
/-- The answer of the entry. -/
abbrev pl {M : ℕ} : Fin (24 + M) := ⟨11, by omega⟩
/-- Its representative. -/
abbrev pp {M : ℕ} : Fin (24 + M) := ⟨12, by omega⟩
/-- The entry. -/
abbrev pxj {M : ℕ} : Fin (24 + M) := ⟨13, by omega⟩
/-- The relabeled entry. -/
abbrev rr {M : ℕ} : Fin (24 + M) := ⟨14, by omega⟩
/-- Its key. -/
abbrev kk {M : ℕ} : Fin (24 + M) := ⟨15, by omega⟩
/-- The key of the answer. -/
abbrev kq {M : ℕ} : Fin (24 + M) := ⟨16, by omega⟩
/-- The chain record. -/
abbrev rec {M : ℕ} : Fin (24 + M) := ⟨17, by omega⟩

variable (C : MembershipCode O)

/-- `RelabelObjW` in the bank. -/
def relCode : Code .standard (24 + bkK C) := RelabelObjW.program.rename (rbank C)
/-- `SerW C` in the bank. -/
def serCode : Code .standard (24 + bkK C) := (SerW.program C).rename (sbank C)

/-- The keys of entry `k`. -/
def body : Code .standard (24 + bkK C) := ram[
  t ← pa + one; t ← t + k; pl ← *t; t ← pl + one; pp ← *t;
  t ← px + two; t ← t + k; pxj ← *t;
  rPtr ← pxj; rEnv ← pp; rBeta ← beta; rHalf ← half; rFr ← frontier; ⟪relCode C⟫;
  rr ← rPtr; frontier ← rFr;
  sPtr ← rr; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪serCode C⟫; kk ← sPtr; frontier ← sFr;
  sPtr ← pl; sBeta ← beta; sHalf ← half; sFr ← frontier; ⟪serCode C⟫; kq ← sPtr; frontier ← sFr;
  rec ← frontier; *rec ← kk; t ← rec + one; *t ← kq; t ← t + one; *t ← res; res ← rec;
  frontier ← t + one; k ← k + one ]

/-- All entries. -/
def loop : Code .standard (24 + bkK C) := .loop (.lt k pn) (body C)

/-- **The keys of the entries.** -/
def program : Code .standard (24 + bkK C) := ram[
  one ← #1; two ← #2; res ← #0; k ← #0; ⟪loop C⟫ ]

/-- The instruction bound of one entry, for the degree `N`, entries of size at most `n` and
answers of size at most `n'`. -/
def bodyTime (N n n' : ℕ) : ℕ :=
  RelabelObjW.time N n + SerW.time C N n + SerW.time C N n' + 45

/-- The cells written for one entry. -/
def bodyAlloc (N n n' : ℕ) : ℕ :=
  RelabelObjW.alloc N n + SerW.alloc C N n + SerW.alloc C N n' + 3

/-- The instruction bound for `t` entries. -/
def time (N t n n' : ℕ) : ℕ := t * (bodyTime C N n n' + 2) + 8

theorem bodyTime_mono {N n n₁ n' n₁' : ℕ} (hn : n ≤ n₁) (hn' : n' ≤ n₁') :
    bodyTime C N n n' ≤ bodyTime C N n₁ n₁' := by
  unfold bodyTime
  have := RelabelObjW.time_mono (le_refl N) hn
  have := SerW.time_mono C N hn
  have := SerW.time_mono C N hn'
  omega

theorem bodyAlloc_mono {N n n₁ n' n₁' : ℕ} (hn : n ≤ n₁) (hn' : n' ≤ n₁') :
    bodyAlloc C N n n' ≤ bodyAlloc C N n₁ n₁' := by
  unfold bodyAlloc
  have := RelabelObjW.alloc_mono (le_refl N) hn
  have := SerW.alloc_mono C N hn
  have := SerW.alloc_mono C N hn'
  omega

/-- The invariant of the loop after `j` entries (`x₀` the data before the loop, `F₀` the frontier
before the loop, `Ab` the cells of one entry). -/
def KInv (w : ℕ) (x₀ : Data (24 + bkK C)) {N : ℕ} (l : List (HFObj N)) (Λs : List (LCoset N))
    (F₀ Ab : ℕ) (j : ℕ) (y : Data (24 + bkK C)) : Prop :=
  (∀ q : Fin (24 + bkK C), q.val < 9 → q.val ≠ 3 → q.val ≠ 4 → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * Ab ∧ (∀ a < F₀, y.mem a = x₀.mem a) ∧
    ∃ vs : List (ℕ × ℕ), vs.length = j ∧ ObjSetChainAt y.mem (y.regs res) vs (y.regs frontier) ∧
      ∀ i (hi : i < vs.length),
        WordListAt w y.mem (vs[vs.length - 1 - i]).1 (objSetKf O l Λs i) (y.regs frontier) ∧
        WordListAt w y.mem (vs[vs.length - 1 - i]).2 (objSetK2 O Λs i) (y.regs frontier)

omit C in
/-- The bank registers of `SerW` are distinct. -/
theorem sroles {C : MembershipCode O} :
    (sPtr (C := C)) ≠ sFr ∧ (sPtr (C := C)) ≠ sBeta ∧ (sPtr (C := C)) ≠ sHalf ∧
      (sFr (C := C)) ≠ sBeta ∧ (sFr (C := C)) ≠ sHalf ∧ (sBeta (C := C)) ≠ sHalf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [kbank] at this

omit C in
/-- The registers of the inputs and constants are not written by the body. -/
private theorem kept_ne {C : MembershipCode O} {q : Fin (24 + bkK C)} (h1 : q.val < 9)
    (h3 : q.val ≠ 3) (h4 : q.val ≠ 4) :
    q ≠ frontier ∧ q ≠ res ∧ q ≠ k ∧ q ≠ t ∧ q ≠ pl ∧ q ≠ pp ∧ q ≠ pxj ∧ q ≠ rr ∧ q ≠ kk ∧
      q ≠ kq ∧ q ≠ rec ∧ q ≠ rPtr ∧ q ≠ rFr ∧ q ≠ rEnv ∧ q ≠ rBeta ∧ q ≠ rHalf ∧ q ≠ sPtr ∧
      q ≠ sFr ∧ q ≠ sBeta ∧ q ≠ sHalf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro e; have h := congrArg Fin.val e; simp [kbank] at h; omega)

set_option maxHeartbeats 32000000 in
theorem keys_step {w : ℕ} (hw : 2 ≤ w) {N : ℕ} {x₀ : Data (24 + bkK C)} {l : List (HFObj N)}
    {Λs : List (LCoset N)} {PX A F₀ n n' : ℕ}
    (hpx : x₀.regs px = PX) (hpa : x₀.regs pa = A) (hbeta : x₀.regs beta = radix w)
    (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2)
    (hX : HFObjAt w x₀.mem PX (.set l) F₀) (hA : LCosetListAt w x₀.mem A Λs F₀)
    (hlen : Λs.length = l.length) (hsz : ∀ j (hj : j < l.length), Keys.objSize l[j] ≤ n)
    (hsz' : ∀ Λ ∈ Λs, Λ.2.length + 2 ≤ n')
    (hfit : Fits w (F₀ + l.length * bodyAlloc C N n n'))
    (y : Data (24 + bkK C)) (hy : KInv C w x₀ l Λs F₀ (bodyAlloc C N n n') (y.regs k) y)
    (hlt : y.regs k < l.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C N n n') ∧
      KInv C w x₀ l Λs F₀ (bodyAlloc C N n n') (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨hkeep, hF₀F, hFhi, hlow, vs, hvsl, hch, hkeys⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hFhi hvsl hlt ⊢
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, y.regs res = v := ⟨_, rfl⟩
  rw [hF] at hF₀F hFhi hch hkeys
  rw [hR] at hch
  set Ab := bodyAlloc C N n n' with hAb
  have hjAb : F + Ab ≤ F₀ + l.length * Ab := by
    have := Nat.mul_le_mul_right Ab (show j + 1 ≤ l.length by omega)
    rw [Nat.succ_mul] at this
    omega
  have hfitF : Fits w (F + Ab) := hfit.of_le hjAb
  -- the entry and its answer
  obtain ⟨hPX, hPXlen, hent⟩ : PX + 1 + l.length < F₀ ∧ x₀.mem (PX + 1) = l.length ∧
      ∀ (i : ℕ) (hi : i < l.length), HFObjAt w x₀.mem (x₀.mem (PX + 2 + i)) l[i] F₀ := by
    cases hX with
    | set _ hp _ hl he => exact ⟨hp, hl, he⟩
  obtain ⟨hAF, -, hAk⟩ := hA
  have hjΛ : j < Λs.length := by omega
  obtain ⟨PL, hPL⟩ : ∃ v, x₀.mem (A + 1 + j) = v := ⟨_, rfl⟩
  have hΛ : LCosetAt w x₀.mem PL Λs[j] F₀ := by have := hAk j hjΛ; rwa [hPL] at this
  obtain ⟨PP, hPP⟩ : ∃ v, x₀.mem (PL + 1) = v := ⟨_, rfl⟩
  have hπ : PermAt w x₀.mem PP Λs[j].1 F₀ := by have := hΛ.rep; rwa [hPP] at this
  obtain ⟨PXj, hPXj⟩ : ∃ v, x₀.mem (PX + 2 + j) = v := ⟨_, rfl⟩
  have hXj : HFObjAt w x₀.mem PXj l[j] F₀ := by have := hent j hlt; rwa [hPXj] at this
  have hPLF : PL + 2 < F₀ := hΛ.1
  have hszj : Keys.objSize l[j] ≤ n := hsz j hlt
  have hszΛ : Keys.objSize Λs[j].obj ≤ n' := by
    have := hsz' _ (List.getElem_mem hjΛ)
    show Λs[j].2.length + 2 ≤ n'
    exact this
  have hrel : Keys.objSize (CanonTransporter.relabelObj Λs[j].1 l[j]) = Keys.objSize l[j] :=
    Keys.objSize_relabelObj _ _
  -- the registers and memory read
  have ypx : y.regs px = PX := by rw [hkeep px (by simp) (by simp) (by simp), hpx]
  have ypa : y.regs pa = A := by rw [hkeep pa (by simp) (by simp) (by simp), hpa]
  have ybeta : y.regs beta = radix w := by rw [hkeep beta (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by rw [hkeep half (by simp) (by simp) (by simp), hhalf]
  have yone : y.regs one = 1 := by rw [hkeep one (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs two = 2 := by rw [hkeep two (by simp) (by simp) (by simp), htwo]
  have yPL : y.mem (A + 1 + j) = PL := by rw [hlow _ (by omega), hPL]
  have yPP : y.mem (PL + 1) = PP := by rw [hlow _ (by omega), hPP]
  have yPXj : y.mem (PX + 2 + j) = PXj := by rw [hlow _ (by omega), hPXj]
  have hAbge : RelabelObjW.alloc N (Keys.objSize l[j]) +
      SerW.alloc C N (Keys.objSize (CanonTransporter.relabelObj Λs[j].1 l[j])) +
      SerW.alloc C N (Keys.objSize Λs[j].obj) + 3 ≤ Ab := by
    rw [hAb, hrel]
    unfold bodyAlloc
    have := RelabelObjW.alloc_mono (le_refl N) hszj
    have := SerW.alloc_mono C N hszj
    have := SerW.alloc_mono C N hszΛ
    omega
  obtain ⟨sr1, sr2, sr3, sr4, sr5, sr6⟩ := sroles (C := C)
  have f1 : Fits w (A + 1) := hfit.of_le (by omega)
  have f2 : Fits w (A + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (PL + 1) := hfit.of_le (by omega)
  have f4 : Fits w (PX + 2) := hfit.of_le (by omega)
  have f5 : Fits w (PX + 2 + j) := hfit.of_le (by omega)
  unfold body
  wram_exec [ypa, yone, hj, yPL, yPP, ypx, ytwo, yPXj, ybeta, yhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have x₁ptr : x₁.regs rPtr = PXj := by subst hx₁; wram_simp
  have x₁env : x₁.regs rEnv = PP := by subst hx₁; wram_simp
  have x₁beta : x₁.regs rBeta = radix w := by subst hx₁; wram_simp [ybeta]
  have x₁half : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp [yhalf]
  have x₁fr : x₁.regs rFr = F := by subst hx₁; wram_simp [hF]
  have x₁keep : ∀ q : Fin (24 + bkK C), q.val < 9 → q.val ≠ 3 → q.val ≠ 4 →
      x₁.regs q = x₀.regs q := by
    intro q h1 h3 h4
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, -⟩ :=
      kept_ne h1 h3 h4
    rw [← hkeep q h1 h3 h4]
    subst hx₁; wram_simp
  have x₁pl : x₁.regs pl = PL := by subst hx₁; wram_simp
  have x₁res : x₁.regs res = R := by subst hx₁; wram_simp [hR]
  have x₁k : x₁.regs k = j := by subst hx₁; wram_simp [hj]
  have ylow₀ : ∀ a < F₀, x₁.mem a = x₀.mem a := fun a ha => by rw [em₁, hlow a ha]
  -- the relabeled entry
  wram_call (RelabelObjW.exec hw (x₁.comap (rbank C)) (N := N) (f := F) (X := l[j])
    (π := Λs[j].1) x₁fr
    (by show HFObjAt w x₁.mem (x₁.regs rPtr) l[j] F
        rw [x₁ptr]; exact hfObjAt_mono_bound (hXj.mono_mem ylow₀) hF₀F)
    (by show PermAt w x₁.mem (x₁.regs rEnv) Λs[j].1 F
        rw [x₁env]; exact (hπ.mono_mem ylow₀).mono hF₀F)
    x₁beta x₁half (hfitF.of_le (by omega)))
    renamed (kbank_injective C _) with y₁ ⟨⟨hrel₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (24 + bkK C), r.val < 24 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun i => kbank_ne C _ i r hr
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs rPtr = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs rFr = v := ⟨_, rfl⟩
  rw [hR₁, hF₁] at hrel₁
  rw [hF₁] at hlo₁ hhi₁
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by simp), x₁keep beta (by simp) (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by simp), x₁keep half (by simp) (by simp) (by simp), hhalf]
  have y₁low : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hR₁, hF₁, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have x₂ptr : x₂.regs sPtr = R₁ := by subst hx₂; wram_simp [hR₁]
  have x₂beta : x₂.regs sBeta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs sHalf = w / 2 := by subst hx₂; wram_simp [y₁half]
  have x₂fr : x₂.regs sFr = F₁ := by subst hx₂; wram_simp [hF₁]
  have x₂keep : ∀ q : Fin (24 + bkK C), q.val < 9 → q.val ≠ 3 → q.val ≠ 4 →
      x₂.regs q = x₀.regs q := by
    intro q h1 h3 h4
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
      n19, n20⟩ := kept_ne h1 h3 h4
    rw [← x₁keep q h1 h3 h4, ← k₁ q (by omega)]
    subst hx₂; wram_simp
  have x₂pl : x₂.regs pl = PL := by
    rw [show x₂.regs pl = y₁.regs pl by subst hx₂; wram_simp, k₁ pl (by simp), x₁pl]
  have x₂res : x₂.regs res = R := by
    rw [show x₂.regs res = y₁.regs res by subst hx₂; wram_simp, k₁ res (by simp), x₁res]
  have x₂k : x₂.regs k = j := by
    rw [show x₂.regs k = y₁.regs k by subst hx₂; wram_simp, k₁ k (by simp), x₁k]
  -- the key of the relabeled entry
  wram_call (SerW.exec C hw (x₂.comap (sbank C)) (N := N) (f := F₁)
    (X := CanonTransporter.relabelObj Λs[j].1 l[j]) x₂fr
    (by show HFObjAt w x₂.mem (x₂.regs sPtr) _ F₁
        rw [x₂ptr, em₂]; exact hrel₁)
    x₂beta x₂half (hfitF.of_le (by omega)))
    renamed (kbank_injective C _) with y₂ ⟨⟨hser₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (24 + bkK C), r.val < 24 → y₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun i => kbank_ne C _ i r hr
  obtain ⟨K₂, hK₂⟩ : ∃ v, y₂.regs sPtr = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs sFr = v := ⟨_, rfl⟩
  rw [hK₂, hF₂] at hser₂
  rw [hF₂] at hlo₂ hhi₂
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp), x₂keep beta (by simp) (by simp) (by simp), hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by simp), x₂keep half (by simp) (by simp) (by simp), hhalf]
  have y₂pl : y₂.regs pl = PL := by rw [k₂ pl (by simp), x₂pl]
  have y₂low : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, y₁low a ha]
  wram_exec [hK₂, hF₂, y₂beta, y₂half, y₂pl]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃ptr : x₃.regs sPtr = PL := by subst hx₃; wram_simp [y₂pl]
  have x₃beta : x₃.regs sBeta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs sHalf = w / 2 := by subst hx₃; wram_simp [y₂half]
  have x₃fr : x₃.regs sFr = F₂ := by subst hx₃; wram_simp [hF₂]
  have x₃keep : ∀ q : Fin (24 + bkK C), q.val < 9 → q.val ≠ 3 → q.val ≠ 4 →
      x₃.regs q = x₀.regs q := by
    intro q h1 h3 h4
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
      n19, n20⟩ := kept_ne h1 h3 h4
    rw [← x₂keep q h1 h3 h4, ← k₂ q (by omega)]
    subst hx₃; wram_simp
  have x₃kk : x₃.regs kk = K₂ := by subst hx₃; wram_simp [hK₂]
  have x₃res : x₃.regs res = R := by
    rw [show x₃.regs res = y₂.regs res by subst hx₃; wram_simp, k₂ res (by simp), x₂res]
  have x₃k : x₃.regs k = j := by
    rw [show x₃.regs k = y₂.regs k by subst hx₃; wram_simp, k₂ k (by simp), x₂k]
  -- the key of the answer
  wram_call (SerW.exec C hw (x₃.comap (sbank C)) (N := N) (f := F₂) (X := Λs[j].obj) x₃fr
    (by show HFObjAt w x₃.mem (x₃.regs sPtr) _ F₂
        rw [x₃ptr, em₃]
        exact lcosetAt_iff_hfObjAt.1 ((hΛ.mono_mem fun a ha => by
          rw [y₂low a (by omega), hlow a ha]).mono (by omega)))
    x₃beta x₃half (hfitF.of_le (by omega)))
    renamed (kbank_injective C _) with y₃ ⟨⟨hser₃, hlo₃, hhi₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (24 + bkK C), r.val < 24 → y₃.regs r = x₃.regs r :=
    fun r hr => hframe₃ r fun i => kbank_ne C _ i r hr
  obtain ⟨K₃, hK₃⟩ : ∃ v, y₃.regs sPtr = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs sFr = v := ⟨_, rfl⟩
  rw [hK₃, hF₃] at hser₃
  rw [hF₃] at hlo₃ hhi₃
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by simp), x₃keep one (by simp) (by simp) (by simp), hone]
  have y₃kk : y₃.regs kk = K₂ := by rw [k₃ kk (by simp), x₃kk]
  have y₃res : y₃.regs res = R := by rw [k₃ res (by simp), x₃res]
  have y₃k : y₃.regs k = j := by rw [k₃ k (by simp), x₃k]
  have y₃low₂ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have y₃low : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [y₃low₂ a (by omega), y₂low a ha]
  have hF₃Ab : F₃ + 3 ≤ F + Ab := by omega
  have f6 : ∀ i ≤ 3, Fits w (F₃ + i) := fun i hi => hfitF.of_le (by omega)
  have g₁ : Fits w (F₃ + 1) := f6 1 (by omega)
  have g₂ : Fits w (F₃ + 1 + 1) := f6 2 (by omega)
  have g₃ : Fits w (F₃ + 1 + 1 + 1) := f6 3 (by omega)
  have g₄ : Fits w (j + 1) := hfit.of_le (by omega)
  have htime : RelabelObjW.time N (Keys.objSize l[j]) +
      SerW.time C N (Keys.objSize (CanonTransporter.relabelObj Λs[j].1 l[j])) +
      SerW.time C N (Keys.objSize Λs[j].obj) ≤
        RelabelObjW.time N n + SerW.time C N n + SerW.time C N n' := by
    rw [hrel]
    have := RelabelObjW.time_mono (le_refl N) hszj
    have := SerW.time_mono C N hszj
    have := SerW.time_mono C N hszΛ
    omega
  have hbt : bodyTime C N n n' = RelabelObjW.time N n + SerW.time C N n + SerW.time C N n' + 45 :=
    rfl
  have hm : (j + 1) * Ab = j * Ab + Ab := Nat.succ_mul j Ab
  have hkf : objSetKf O l Λs j = ser O (CanonTransporter.relabelObj Λs[j].1 l[j]) := by
    unfold objSetKf
    rw [List.getD_eq_getElem _ _ hjΛ, List.getD_eq_getElem _ _ hlt]
  have hk2 : objSetK2 O Λs j = ser O Λs[j].obj := by
    unfold objSetK2
    rw [List.getD_eq_getElem _ _ hjΛ]
  wram_exec [hK₃, hF₃, y₃one, y₃kk, y₃res, y₃k]
  refine ⟨⟨fun q h1 h3 h4 => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    (K₂, K₃) :: vs, by simp [hvsl], ?_, fun i hi => ?_⟩, by wram_simp⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, -⟩ := kept_ne h1 h3 h4
    wram_simp
    rw [k₃ q (by omega), x₃keep q h1 h3 h4]
  · wram_simp
    rw [y₃low a (by omega), hlow a ha]
  · refine ObjSetChainAt.cons (p := R) (by wram_simp; omega) (by wram_simp) (by wram_simp)
      (by wram_simp) ?_
    wram_simp
    exact (hch.mono_mem fun a ha => by sw19co_upd; exact y₃low a ha).mono (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < vs.length + 1 by simpa using hi) with hi' | hi'
    · rw [objSet_getElem_cons_sub (K₂, K₃) vs hi']
      wram_simp
      obtain ⟨h₁, h₂⟩ := hkeys i hi'
      exact ⟨(h₁.mono_mem fun a ha => by sw19co_upd; exact y₃low a ha).mono (by omega),
        (h₂.mono_mem fun a ha => by sw19co_upd; exact y₃low a ha).mono (by omega)⟩
    · subst hi'
      rw [objSet_getElem_cons_last, hvsl, hkf, hk2]
      wram_simp
      exact ⟨((hser₂.mono_mem fun a ha => by sw19co_upd; exact y₃low₂ a (by omega))).mono
          (by omega),
        (hser₃.mono_mem fun a ha => by sw19co_upd).mono (by omega)⟩

set_option maxHeartbeats 8000000 in
/-- **The keys of the entries on the word RAM.** With the set `X = .set l` at `px` (`HFObjAt`),
its answers `Λs` (`|Λs| = |l|`) at `pa` (`LCosetListAt`), `|l|` at `pn`, `radix w`, `w / 2` at
`beta`, `half`, all below the frontier `f`, entries of size at most `n` and answers with at most
`n' - 2` generators, the program writes the chain of the pairs of keys
`(kf j, k2 j)` (`objSetKf`, `objSetK2`, most recent first) at the frontier, within
`time C N |l| n n'` instructions and `|l| · bodyAlloc C N n n'` cells; memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + bkK C)) {N f n n' : ℕ} {l : List (HFObj N)}
    {Λs : List (LCoset N)} (hf : x.regs frontier = f)
    (hX : HFObjAt w x.mem (x.regs px) (.set l) f) (hA : LCosetListAt w x.mem (x.regs pa) Λs f)
    (hlen : Λs.length = l.length) (hn : x.regs pn = l.length)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hsz : ∀ j (hj : j < l.length), Keys.objSize l[j] ≤ n)
    (hsz' : ∀ Λ ∈ Λs, Λ.2.length + 2 ≤ n')
    (hfit : Fits w (f + l.length * bodyAlloc C N n n')) :
    ∃ y, ExecWithin w (program C) x y (time C N l.length n n') ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + l.length * bodyAlloc C N n n' ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∃ vs : List (ℕ × ℕ), vs.length = l.length ∧
        ObjSetChainAt y.mem (y.regs res) vs (y.regs frontier) ∧
        ∀ i (hi : i < vs.length),
          WordListAt w y.mem (vs[vs.length - 1 - i]).1 (objSetKf O l Λs i) (y.regs frontier) ∧
          WordListAt w y.mem (vs[vs.length - 1 - i]).2 (objSetK2 O Λs i) (y.regs frontier) := by
  obtain ⟨PX, hPX⟩ : ∃ v, x.regs px = v := ⟨_, rfl⟩
  obtain ⟨A, hA'⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hA'] at hA
  have f2 : Fits w 2 := objSet_fits_two hw
  have f1 : Fits w 1 := f2.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun z hz => ?_
  have zmem : z.mem = x.mem := by subst hz; rfl
  have zpx : z.regs px = PX := by subst hz; wram_simp [hPX]
  have zpa : z.regs pa = A := by subst hz; wram_simp [hA']
  have zbeta : z.regs beta = radix w := by subst hz; wram_simp [hbeta]
  have zhalf : z.regs half = w / 2 := by subst hz; wram_simp [hhalf]
  have zone : z.regs one = 1 := by subst hz; wram_simp
  have ztwo : z.regs two = 2 := by subst hz; wram_simp
  have zk : z.regs k = 0 := by subst hz; wram_simp
  have zfr : z.regs frontier = f := by subst hz; wram_simp [hf]
  have zpn : z.regs pn = l.length := by subst hz; wram_simp [hn]
  have hI₀ : KInv C w z l Λs f (bodyAlloc C N n n') (z.regs k) z := by
    rw [zk]
    refine ⟨fun _ _ _ _ => rfl, by rw [zfr], by rw [zfr]; omega, fun _ _ => rfl, [], rfl,
      trivial, fun i hi => absurd hi (by simp)⟩
  obtain ⟨y, hy, ⟨-, hylo, hyhi, hylow, vs, hvsl, hych, hykeys⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := pn) (N := l.length) (T := bodyTime C N n n')
      (body := body C) (KInv C w z l Λs f (bodyAlloc C N n n'))
      (fun y hy => by rw [hy.1 pn (by simp) (by simp) (by simp), zpn])
      (fun y hy hlt => keys_step C hw zpx zpa zbeta zhalf zone ztwo (by rw [zmem]; exact hX)
        (by rw [zmem]; exact hA) hlen hsz hsz' hfit y hy hlt) (by omega) hI₀
  rw [zk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  exact ⟨by unfold time; omega, hylo, hyhi, fun a ha => by rw [hylow a ha, zmem], vs, hvsl,
    hych, hykeys⟩

/-- `ObjSetKeysW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin (24 + bkK C) → Fin r) (hg : g.Injective)
    (x : Data r) {N f n n' : ℕ} {l : List (HFObj N)} {Λs : List (LCoset N)}
    (hf : x.regs (g frontier) = f) (hX : HFObjAt w x.mem (x.regs (g px)) (.set l) f)
    (hA : LCosetListAt w x.mem (x.regs (g pa)) Λs f) (hlen : Λs.length = l.length)
    (hn : x.regs (g pn) = l.length) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hsz : ∀ j (hj : j < l.length), Keys.objSize l[j] ≤ n)
    (hsz' : ∀ Λ ∈ Λs, Λ.2.length + 2 ≤ n')
    (hfit : Fits w (f + l.length * bodyAlloc C N n n')) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N l.length n n') ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + l.length * bodyAlloc C N n n' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∃ vs : List (ℕ × ℕ), vs.length = l.length ∧
        ObjSetChainAt y.mem (y.regs (g res)) vs (y.regs (g frontier)) ∧
        ∀ i (hi : i < vs.length),
          WordListAt w y.mem (vs[vs.length - 1 - i]).1 (objSetKf O l Λs i)
            (y.regs (g frontier)) ∧
          WordListAt w y.mem (vs[vs.length - 1 - i]).2 (objSetK2 O Λs i)
            (y.regs (g frontier))) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec C hw (x.comap g) hf hX hA hlen hn hbeta hhalf hsz hsz' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end ObjSetKeysW

end ShortestVectorLIP.WordRAM.SW19W
