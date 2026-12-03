import ShortestVectorLIP.WordRAM.KL90.RadicalChainW
import ShortestVectorLIP.WordRAM.KL90.RadImagesCode
import ShortestVectorLIP.WordRAM.KL90.PreimageW

/-!
# [KL90] stage W3 on the word RAM: P16 (`K = 1`) and P6 (`K = Rad G`)

The two cited computations of [KL90] that milestone 2 replaces first, on the word RAM:

* **P16(i), `K = 1`**: `radicalGens O S = kernelGens O S (radImages O S)` (the solvable radical
  of `⟨S⟩`, `Algorithm/KL90/RadicalChain.lean`, `isSolvableRadicalMod_radicalGens`);
* **P6(i), `K = Rad G`**: `centralizerModRad O gG gA gB` (Luk87 §3, via Luk93 Prop. 7.3 in the
  image of `ψ`, `centralizerModRad_oracle_spec`).

Both are parametric in a radical-chain code `R : RadImagesCodeW O` and (P6) a centralizer code
`Z : CentralizerCodeW O`; `radImagesCodeOf C L Z` is the radical-chain code built from
`RadImagesW C L Z`. No result of the paper is proved here.

## Main definitions and results

* `monoEnv T n s`: the monotone envelope `max_{a ≤ n, b ≤ s} T a b` (`le_monoEnv`, `monoEnv_mono`,
  `monoEnv_le`), used to state contracts with monotone bounds;
* `radImagesCodeOf C L Z : RadImagesCodeW O` (bound `monoEnv (time + alloc)` of `RadImagesW`);
* `RadicalGensW C R` (`16 + KR` registers: `pS 0, nn 1, beta 2, half 3, frontier 4, res 5`):
  `RadicalGensW.exec`, output `radicalGens O S`;
* `CentralizerModRadW C R Z` (`16 + KC` registers: `pG 0, pA 1, pB 2, nn 3, beta 4, half 5,
  frontier 6, res 7`): `CentralizerModRadW.exec`, output `centralizerModRad O gG gA gB`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Monotone envelopes -/

/-- The monotone envelope of a bound in two size arguments. -/
def monoEnv (T : ℕ → ℕ → ℕ) (n s : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun a => (Finset.range (s + 1)).sup fun b => T a b

theorem le_monoEnv (T : ℕ → ℕ → ℕ) (n s : ℕ) : T n s ≤ monoEnv T n s := by
  unfold monoEnv
  refine le_trans ?_ (Finset.le_sup (f := fun a => (Finset.range (s + 1)).sup fun b => T a b)
    (Finset.self_mem_range_succ n))
  exact Finset.le_sup (f := fun b => T n b) (Finset.self_mem_range_succ s)

theorem monoEnv_mono (T : ℕ → ℕ → ℕ) {n n' s s' : ℕ} (hn : n ≤ n') (hs : s ≤ s') :
    monoEnv T n s ≤ monoEnv T n' s' := by
  unfold monoEnv
  calc (Finset.range (n + 1)).sup (fun a => (Finset.range (s + 1)).sup fun b => T a b)
      ≤ (Finset.range (n + 1)).sup (fun a => (Finset.range (s' + 1)).sup fun b => T a b) :=
        Finset.sup_mono_fun fun a _ => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hs))
    _ ≤ (Finset.range (n' + 1)).sup (fun a => (Finset.range (s' + 1)).sup fun b => T a b) :=
        Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hn))

/-- A bound monotone in both arguments bounds the envelope. -/
theorem monoEnv_le (T P : ℕ → ℕ → ℕ) (hP : ∀ {a a' b b'}, a ≤ a' → b ≤ b' → P a b ≤ P a' b')
    (hTP : ∀ a b, T a b ≤ P a b) (n s : ℕ) : monoEnv T n s ≤ P n s := by
  unfold monoEnv
  refine Finset.sup_le fun a ha => Finset.sup_le fun b hb => ?_
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  exact (hTP a b).trans (hP (by omega) (by omega))

/-- Raising the instruction bound. -/
private theorem ew_mono₂ {r w T T' : ℕ} {c : Code .standard r} {x y : Data r}
    (h : ExecWithin w c x y T) (hT : T ≤ T') : ExecWithin w c x y T' :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk.trans hT, he⟩

/-- Raising the bound of a `CitedRun` contract. -/
theorem citedRun_mono_time {r w : ℕ} {code : Code .standard r} {x : Data r} {frontier : Fin r}
    {keep : List (Fin r)} {f T T' : ℕ} {out : Data r → Prop}
    (h : CitedRun w code x frontier keep f T out) (hT : T ≤ T') :
    CitedRun w code x frontier keep f T' out := by
  obtain ⟨y, hy, hout, hlo, hhi, hmem, hkeep⟩ := h
  exact ⟨y, ew_mono₂ hy hT, hout, hlo, by omega, hmem, hkeep⟩

/-! ### The radical-chain code -/

section RadCode

variable {O : MembershipOracle} (C : MembershipCode O) (L : Lemma93Code O)
  (Z : CentralizerCodeW O)

/-- The bound of the radical-chain code: the envelope of `time + alloc` of `RadImagesW`. -/
def radTime (n s : ℕ) : ℕ :=
  monoEnv (fun a b => RadImagesW.time C L Z a b + RadImagesW.alloc C L Z a b) n s

/-- **The radical chain as a `RadImagesCodeW`**, from `RadImagesW C L Z`. -/
def radImagesCodeOf : RadImagesCodeW O where
  r := 32 + RadImagesW.KB C L Z
  code := RadImagesW.program C L Z
  pS := RadImagesW.pS
  nn := RadImagesW.nn
  beta := RadImagesW.beta
  half := RadImagesW.half
  frontier := RadImagesW.frontier
  res := RadImagesW.res
  roles_nodup := by simp
  time := radTime C L Z
  time_mono := fun hn hs => monoEnv_mono _ hn hs
  exec := by
    intro w x n f S hw hbeta hhalf hf hnn hS hfit
    have hle := le_monoEnv (fun a b => RadImagesW.time C L Z a b + RadImagesW.alloc C L Z a b)
      n S.length
    exact citedRun_mono_time (RadImagesW.exec_citedRun C L Z x hw hbeta hhalf hf hnn hS
      (hfit.of_le (by unfold radTime; omega))) (by unfold radTime; omega)

/-- The program of the radical-chain code is `RadImagesW.program C L Z`. -/
theorem radImagesCodeOf_code : (radImagesCodeOf C L Z).code = RadImagesW.program C L Z := rfl

end RadCode

/-! ### P16(i), `K = 1`: the solvable radical -/

namespace RadicalGensW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev KR (C : MembershipCode O) (R : RadImagesCodeW O) : ℕ := max R.r (16 + KernelGensW.bk C)

variable (C : MembershipCode O) (R : RadImagesCodeW O)

/-- The bank of the radical-chain code. -/
def rb (j : Fin R.r) : Fin (16 + KR C R) :=
  ⟨16 + j.val, by have := j.2; have : R.r ≤ KR C R := le_max_left _ _; omega⟩
/-- The bank of `KernelGensW`. -/
def kb (j : Fin (16 + KernelGensW.bk C)) : Fin (16 + KR C R) :=
  ⟨16 + j.val, by have := j.2; have : 16 + KernelGensW.bk C ≤ KR C R := le_max_right _ _; omega⟩

theorem rb_injective : (rb C R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [rb] at this; exact Fin.ext (by omega)
theorem kb_injective : (kb C R).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kb] at this; exact Fin.ext (by omega)
theorem rb_ne (j : Fin R.r) (i : Fin (16 + KR C R)) (hi : i.val < 16) : rb C R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [rb] at this; omega
theorem kb_ne (j : Fin (16 + KernelGensW.bk C)) (i : Fin (16 + KR C R)) (hi : i.val < 16) :
    kb C R j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [kb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (16 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (16 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨4, by omega⟩
/-- Output: the address of `radicalGens O S`. -/
abbrev res : Fin (16 + M) := ⟨5, by omega⟩
/-- The address of `radImages O S`. -/
abbrev pI : Fin (16 + M) := ⟨6, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {R : RadImagesCodeW O}

/-- Bank register `R.pS`. -/
abbrev rpS : Fin (16 + KR C R) := rb C R R.pS
/-- Bank register `R.nn`. -/
abbrev rnn : Fin (16 + KR C R) := rb C R R.nn
/-- Bank register `R.beta`. -/
abbrev rbeta : Fin (16 + KR C R) := rb C R R.beta
/-- Bank register `R.half`. -/
abbrev rhalf : Fin (16 + KR C R) := rb C R R.half
/-- Bank register `R.frontier`. -/
abbrev rfr : Fin (16 + KR C R) := rb C R R.frontier
/-- Bank register `R.res`. -/
abbrev rres : Fin (16 + KR C R) := rb C R R.res

theorem le_KR : 16 + KernelGensW.bk C ≤ KR C R := le_max_right _ _

/-- Bank register `KernelGensW.pS`. -/
abbrev k0 : Fin (16 + KR C R) := ⟨16, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.pT`. -/
abbrev k1 : Fin (16 + KR C R) := ⟨17, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.nn`. -/
abbrev k2 : Fin (16 + KR C R) := ⟨18, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.mm`. -/
abbrev k3 : Fin (16 + KR C R) := ⟨19, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.beta`. -/
abbrev k4 : Fin (16 + KR C R) := ⟨20, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.half`. -/
abbrev k5 : Fin (16 + KR C R) := ⟨21, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.frontier`. -/
abbrev k6 : Fin (16 + KR C R) := ⟨22, by have := le_KR (C := C) (R := R); omega⟩
/-- Bank register `KernelGensW.res`. -/
abbrev k7 : Fin (16 + KR C R) := ⟨23, by have := le_KR (C := C) (R := R); omega⟩

end BRegs

/-- **P16(i), `K = 1`**: the radical chain, then the kernel of `ψ` on `⟨S⟩`. -/
def program : Code .standard (16 + KR C R) := ram[
  rpS ← pS; rnn ← nn; rbeta ← beta; rhalf ← half; rfr ← frontier;
  ⟪R.code.rename (rb C R)⟫; pI ← rres; frontier ← rfr;
  k0 ← pS; k1 ← pI; k2 ← nn; k3 ← nn; k4 ← beta; k5 ← half; k6 ← frontier;
  ⟪(KernelGensW.program C).rename (kb C R)⟫; res ← k7; frontier ← k6 ]

/-- The instruction bound for degree `n` and `s` generators. -/
def time (n s : ℕ) : ℕ := R.time n s + KernelGensW.time C n n s + 30

/-- The cells allocated. -/
def alloc (n s : ℕ) : ℕ := R.time n s + KernelGensW.alloc C n n s

/-- The register roles of a radical-chain code are distinct. -/
theorem radCode_roles_ne :
    R.pS ≠ R.nn ∧ R.pS ≠ R.beta ∧ R.pS ≠ R.half ∧ R.pS ≠ R.frontier ∧ R.pS ≠ R.res ∧
    R.nn ≠ R.beta ∧ R.nn ≠ R.half ∧ R.nn ≠ R.frontier ∧ R.nn ≠ R.res ∧ R.beta ≠ R.half ∧
    R.beta ≠ R.frontier ∧ R.beta ≠ R.res ∧ R.half ≠ R.frontier ∧ R.half ≠ R.res ∧
    R.frontier ≠ R.res := by
  have h := R.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **P16(i), `K = 1`, on the word RAM.** With `S` (`PermListAt`, degree `n` in `nn`) at `pS`
below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, and `f + alloc C R n |S|`
fitting a word, the program writes `radicalGens O S` (`PermListAt`) at the address in `res`,
within `time C R n |S|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + KR C R)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C R n S.length)) :
    ∃ y, ExecWithin w (program C R) x y (time C R n S.length) ∧
      PermListAt w y.mem (y.regs res) (radicalGens O S) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C R n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs nn = n ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
    radCode_roles_ne R
  have hRi := rb_injective C R
  have l1 : rpS (C := C) (R := R) ≠ rnn := fun e => d1 (hRi e)
  have l2 : rpS (C := C) (R := R) ≠ rbeta := fun e => d2 (hRi e)
  have l3 : rpS (C := C) (R := R) ≠ rhalf := fun e => d3 (hRi e)
  have l4 : rpS (C := C) (R := R) ≠ rfr := fun e => d4 (hRi e)
  have l6 : rnn (C := C) (R := R) ≠ rbeta := fun e => d6 (hRi e)
  have l7 : rnn (C := C) (R := R) ≠ rhalf := fun e => d7 (hRi e)
  have l8 : rnn (C := C) (R := R) ≠ rfr := fun e => d8 (hRi e)
  have l10 : rbeta (C := C) (R := R) ≠ rhalf := fun e => d10 (hRi e)
  have l11 : rbeta (C := C) (R := R) ≠ rfr := fun e => d11 (hRi e)
  have l13 : rhalf (C := C) (R := R) ≠ rfr := fun e => d13 (hRi e)
  have o1 : ∀ k, rb C R k ≠ nn := fun k => rb_ne C R k nn (by simp)
  have o2 : ∀ k, rb C R k ≠ beta := fun k => rb_ne C R k beta (by simp)
  have o3 : ∀ k, rb C R k ≠ half := fun k => rb_ne C R k half (by simp)
  have o4 : ∀ k, rb C R k ≠ frontier := fun k => rb_ne C R k frontier (by simp)
  have hal : alloc C R n S.length = R.time n S.length + KernelGensW.alloc C n n S.length := rfl
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    R.exec_rename hRi y₁ (S := S) hw
      (by show y₁.regs rbeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs rhalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs rfr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs rnn = n; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs rpS) S f; rw [em₁]; subst hy₁; wram_simp; exact hS)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (16 + KR C R), q.val < 16 → y₂.regs q = x.regs q := by
    intro q hq
    rw [hframe₂ q fun k => rb_ne C R k q hq]
    have e : ∀ k, rb C R k ≠ q := fun k => rb_ne C R k q hq
    subst hy₁; wram_simp
  obtain ⟨PI, hPI⟩ : ∃ v, y₂.regs rres = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs rfr = v := ⟨_, rfl⟩
  have hI : PermListAt w y₂.mem PI (radImages O S) F₁ := by rw [← hPI, ← hF₁]; exact hout₂
  have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + R.time n S.length := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hlenI : (radImages O S).length = S.length := length_radImages (O := O) S
  have hmin : min S.length (radImages O S).length = S.length := by rw [hlenI, min_self]
  wram_exec [hPI, hF₁, k₂ pS (by simp), k₂ nn (by simp), k₂ beta (by simp), k₂ half (by simp),
    hnn, hbeta, hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (KernelGensW.exec C hw (y₃.comap (kb C R)) (n := n) (m := n) (f := F₁) (S := S)
      (T := radImages O S)
      (by show y₃.regs k6 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs k2 = n; subst hy₃; wram_simp)
      (by show y₃.regs k3 = n; subst hy₃; wram_simp)
      (by show y₃.regs k4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs k5 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs k0) S F₁; rw [em₃]; subst hy₃; wram_simp
          exact (hS.mono_mem m₂).mono hlo₂')
      (by show PermListAt w y₃.mem (y₃.regs k1) _ F₁; rw [em₃]; subst hy₃; wram_simp; exact hI)
      (hfit.of_le (by rw [hmin]; omega)))
    renamed (kb_injective C R) with y₄ ⟨⟨hK₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + KR C R), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => kb_ne C R k q hq
  obtain ⟨PK, hPK⟩ : ∃ v, y₄.regs k7 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs k6 = v := ⟨_, rfl⟩
  have hK₄' : PermListAt w y₄.mem PK (radicalGens O S) F₂ := by
    rw [← hPK, ← hF₂]; exact hK₄
  have hlo₄' : F₁ ≤ PK := by rw [← hPK]; exact hlo₄
  have hhi₄' : F₂ ≤ F₁ + KernelGensW.alloc C n n S.length := by
    rw [← hF₂, ← hmin]; exact hhi₄
  have hF₂lo : F₁ ≤ F₂ := by have := hK₄'.1; omega
  have back : ∀ q : Fin (16 + KR C R), q.val < 4 → y₄.regs q = x.regs q := by
    intro q hq
    rw [k₄ q (by omega)]
    have e1 : q ≠ pI := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e3 : q ≠ k0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ k1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e5 : q ≠ k2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e6 : q ≠ k3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e7 : q ≠ k4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e8 : q ≠ k5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have e9 : q ≠ k6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    rw [← k₂ q (by omega)]
    subst hy₃; wram_simp
  wram_exec [hPK, hF₂]
  refine ⟨by rw [hmin] at *; omega, by wram_simp; exact hK₄', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [back pS (by simp)],
    by wram_simp [back nn (by simp), hnn], by wram_simp [back beta (by simp), hbeta],
    by wram_simp [back half (by simp), hhalf]⟩
  wram_simp
  rw [hmem₄ a (by omega), em₃, m₂ a ha]

set_option maxHeartbeats 2000000 in
/-- **P16(i), `K = 1`, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (gr : Fin (16 + KR C R) → Fin r) (hgr : gr.Injective)
    (x : Data r) {n f : ℕ} {S : List (Equiv.Perm (Fin n))} (hf : x.regs (gr frontier) = f)
    (hnn : x.regs (gr nn) = n) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hS : PermListAt w x.mem (x.regs (gr pS)) S f)
    (hfit : Fits w (f + alloc C R n S.length)) :
    ∃ y, ExecWithin w ((program C R).rename gr) x y (time C R n S.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (radicalGens O S) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C R n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧ y.regs (gr nn) = n ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C R hw (x.comap gr) hf hnn hbeta hhalf hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RadicalGensW

end ShortestVectorLIP.WordRAM.KL90W
