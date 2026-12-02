import ShortestVectorLIP.WordRAM.SW19.CoHyperBase

/-!
# [SW19, Lemma 12] on the word RAM: the first transition of CL_Hyper (M9, W4)

The first transition `HyperW.startCode C` of CL_Hyper refines `hyperStart O`
(`WordRAM/SW19/CoHyper.lean`) in the shape of `ProcTrans 3 (hyperCo O)`: `loadCode` (the request,
`|K|`, `|A|`), then `K = ∅` (`emptyCode`), `|A| ≤ 1` (`baseCode`), or `orbCode` followed by the
transitive (`transCode`) or the intransitive case (`intransCode`). It proves no numbered statement
of [SW19] or of the paper.

The instruction bound `startCost C N s t ℓ` (`s = |D.2|`, `t = |K|`, `ℓ = hyperEll D A`, the
number of branches) charges every case.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

section Program

variable (C : MembershipCode O)

/-- **The case `|A| ≥ 2`**: the test of transitivity, then the transitive or intransitive case. -/
def bigCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪orbCode C⟫; if ru = rzero then [ ⟪transCode C⟫ ] else [ ⟪intransCode C⟫ ] ]

/-- **The first transition of CL_Hyper.** -/
def startCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪loadCode C⟫;
  if rtK = rzero then [ ⟪emptyCode C⟫ ] else [
    if rcnt < rtwo then [ ⟪baseCode C⟫ ] else [ ⟪bigCode C⟫ ] ] ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of `bigCode`. -/
def bigTime (N s t ℓ : ℕ) : ℕ := orbTime N s + transTime C N s ℓ + intransTime N t + 4

/-- The cells of `bigCode`. -/
def bigAlloc (N s t ℓ : ℕ) : ℕ := orbAlloc N + transAlloc C N s ℓ + intransAlloc N t

/-- **The instruction bound of the first transition** for the degree `N`, `s` generators of `Δρ`,
`t` hyperedges and `ℓ` branches. -/
def startTimeOf (N s t ℓ : ℕ) : ℕ :=
  loadTime N + emptyTime + baseTime C N t + bigTime C N s t ℓ + 6

/-- **The cells of the first transition.** -/
def startAllocOf (N s t ℓ : ℕ) : ℕ :=
  loadAlloc N + emptyAlloc + baseAlloc C N t + bigAlloc C N s t ℓ

/-- **The bound charged to the first transition** (instructions and cells). -/
def startCost (N s t ℓ : ℕ) : ℕ := startTimeOf C N s t ℓ + startAllocOf C N s t ℓ

end Costs

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 8000000 in
/-- **The case `|A| ≥ 2`**: the test of transitivity, then the transitive or intransitive case. -/
theorem big_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f P Pk Pa N : ℕ}
    {xi : HyperInst N} {D : LCoset N} (hKne : xi.K ≠ []) (hf : x.regs coFr = f)
    (hP : x.regs coPa = P) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (htwo : x.regs rtwo = 2) (hthree : x.regs rthree = 3) (hfour : x.regs rfour = 4)
    (hN : x.regs rN = N) (hrK : x.regs rK = Pk) (hrA : x.regs rA = Pa)
    (htK : x.regs rtK = xi.K.length) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hq : CoReqAt w x.mem P (.hyper N xi D) f)
    (hK : HyperListAt w x.mem Pk xi.K f) (hA : VSetAt w x.mem Pa xi.A f)
    (hD : LCosetAt w x.mem (x.regs rD) D f)
    (hfit : Fits w (f + bigAlloc C N D.2.length xi.K.length (hyperEll D xi.A))) :
    ∃ y, ExecWithin w (bigCode C) x y (bigTime C N D.2.length xi.K.length (hyperEll D xi.A)) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (if minOrbit D xi.A = xi.A then
          coMapSt HyperSt.branch (branchStart O (.hyper N xi D) (branches O D (half D xi.A)))
        else hyperIntransStart N xi D (minOrbit D xi.A) (xi.A \ minOrbit D xi.A))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bigAlloc C N D.2.length xi.K.length (hyperEll D xi.A) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  rw [hPd] at hD
  have hal : bigAlloc C N D.2.length xi.K.length (hyperEll D xi.A) = orbAlloc N +
      transAlloc C N D.2.length (hyperEll D xi.A) + intransAlloc N xi.K.length := rfl
  have htm : bigTime C N D.2.length xi.K.length (hyperEll D xi.A) = orbTime N D.2.length +
      transTime C N D.2.length (hyperEll D xi.A) + intransTime N xi.K.length + 4 := rfl
  obtain ⟨y₁, hy₁, hA1₁, hA2₁, hiff₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ :=
    orb_exec C x hf hrA hPd hA hD (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs coFr = v := ⟨_, rfl⟩
  rw [hF₁] at hA1₁ hA2₁ hlo₁ hhi₁
  have y₁r : ∀ j : Fin (7 + (41 + bkH C)), (j.val < 5 ∨ (7 ≤ j.val ∧ j.val < 13) ∨
      (14 ≤ j.val ∧ j.val < 21) ∨
      (23 ≤ j.val ∧ j.val < 39) ∨ (40 ≤ j.val ∧ j.val < 48)) → j ≠ coFr →
      y₁.regs j = x.regs j := fun j hj h =>
    hkeep₁ j (by omega) (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega) h
  have y₁P : y₁.regs coPa = P := by rw [y₁r coPa (by simp) (by simp), hP]
  have y₁beta : y₁.regs coBeta = radix w := by rw [y₁r coBeta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs coHalf = w / 2 := by rw [y₁r coHalf (by simp) (by simp), hhalf]
  have y₁A : y₁.regs rA = Pa := by rw [y₁r rA (by simp) (by simp), hrA]
  have y₁K : y₁.regs rK = Pk := by rw [y₁r rK (by simp) (by simp), hrK]
  have y₁D : y₁.regs rD = Pd := by rw [y₁r rD (by simp) (by simp), hPd]
  have y₁N : y₁.regs rN = N := by rw [y₁r rN (by simp) (by simp), hN]
  have y₁tK : y₁.regs rtK = xi.K.length := by rw [y₁r rtK (by simp) (by simp), htK]
  have y₁one : y₁.regs rone = 1 := by rw [y₁r rone (by simp) (by simp), hone]
  have y₁zero : y₁.regs rzero = 0 := by rw [y₁r rzero (by simp) (by simp), hzero]
  have y₁two : y₁.regs rtwo = 2 := by rw [y₁r rtwo (by simp) (by simp), htwo]
  have y₁three : y₁.regs rthree = 3 := by rw [y₁r rthree (by simp) (by simp), hthree]
  have y₁four : y₁.regs rfour = 4 := by rw [y₁r rfour (by simp) (by simp), hfour]
  have hq₁ : CoReqAt w y₁.mem P (.hyper N xi D) F₁ := (hq.mono_mem hmem₁).mono hlo₁
  have hK₁ : HyperListAt w y₁.mem Pk xi.K F₁ := (hK.mono_mem hmem₁).mono hlo₁
  have hA₁ : VSetAt w y₁.mem Pa xi.A F₁ := (hA.mono_mem hmem₁).mono hlo₁
  have hD₁ : LCosetAt w y₁.mem Pd D F₁ := (hD.mono_mem hmem₁).mono hlo₁
  unfold bigCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases ht : minOrbit D xi.A = xi.A
  · have hz : y₁.regs ru = 0 := hiff₁.2 ht
    rw [ite_eq_left ht]
    wram_exec [hz, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      trans_exec C hw y₁ hF₁ y₁P y₁A y₁D y₁N y₁beta y₁half hq₁ hD₁ hA₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [htm]; omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun j hj h₂ h₃ => ?_⟩
    rw [hkeep₂ j hj h₂ h₃, y₁r j (Or.inl (by
      have h5 : j.val ≠ 5 := fun h => h₂ (Fin.ext h)
      have h6 : j.val ≠ 6 := fun h => h₃ (Fin.ext h)
      omega)) h₂]
  · have hne : ¬ y₁.regs ru = 0 := fun h => ht (hiff₁.1 h)
    rw [ite_eq_right ht]
    wram_exec [hne, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      intrans_exec C hw y₁ hKne hF₁ y₁one y₁zero y₁two y₁three y₁four y₁N y₁K y₁tK hK₁
        (by rw [y₁D]; exact hD₁) hA1₁ hA2₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [htm]; omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun j hj h₂ h₃ => ?_⟩
    rw [hkeep₂ j hj h₂ h₃, y₁r j (Or.inl (by
      have h5 : j.val ≠ 5 := fun h => h₂ (Fin.ext h)
      have h6 : j.val ≠ 6 := fun h => h₃ (Fin.ext h)
      omega)) h₂]

set_option maxHeartbeats 8000000 in
/-- **The first transition of CL_Hyper on the word RAM** (refines `hyperStart O`, `O` the oracle
of `C`), as a contract in the shape of `ProcTrans`: with the request `.hyper N x D` at `coPa`
(`CoReqAt`) below the frontier `f`, `radix w` in `coBeta`, `w / 2` in `coHalf`, and
`f + startCost C N |D.2| |K| (hyperEll D A)` fitting a word, the program writes the outcome record
of `hyperStart O (.hyper N x D)` (states as `hyperStateAt O`) at the address in `coRes`. -/
theorem start_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f N : ℕ}
    {xi : HyperInst N} {D : LCoset N} (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hq : CoReqAt w x.mem (x.regs coPa) (.hyper N xi D) f)
    (hfit : Fits w (f + startCost C N D.2.length xi.K.length (hyperEll D xi.A))) :
    CitedRun w (startCode C) x coFr [coEnv, coBeta, coHalf] f
      (startCost C N D.2.length xi.K.length (hyperEll D xi.A))
      fun y => GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (hyperStart O (.hyper N xi D)) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  rw [hP] at hq
  have hc : startCost C N D.2.length xi.K.length (hyperEll D xi.A) =
      startTimeOf C N D.2.length xi.K.length (hyperEll D xi.A) +
        startAllocOf C N D.2.length xi.K.length (hyperEll D xi.A) := rfl
  have ht : startTimeOf C N D.2.length xi.K.length (hyperEll D xi.A) = loadTime N + emptyTime +
      baseTime C N xi.K.length + bigTime C N D.2.length xi.K.length (hyperEll D xi.A) + 6 := rfl
  have ha : startAllocOf C N D.2.length xi.K.length (hyperEll D xi.A) = loadAlloc N + emptyAlloc +
      baseAlloc C N xi.K.length + bigAlloc C N D.2.length xi.K.length (hyperEll D xi.A) := rfl
  have he : emptyTime = 10 := rfl
  have hea : emptyAlloc = 2 := rfl
  obtain ⟨y₁, hy₁, y₁one, y₁zero, y₁two, y₁three, y₁four, y₁N, y₁tK, y₁cnt, hq₁, hX₁, hK₁, hA₁,
    hD₁, y₁fr, y₁low, y₁roles⟩ := load_exec C x hf hP hq (hfit.of_le (by omega))
  have y₁P : y₁.regs coPa = P := by rw [y₁roles coPa (by simp) (by simp), hP]
  have y₁beta : y₁.regs coBeta = radix w := by rw [y₁roles coBeta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs coHalf = w / 2 := by rw [y₁roles coHalf (by simp) (by simp), hhalf]
  obtain ⟨Pk, hPk⟩ : ∃ v, y₁.regs rK = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, y₁.regs rA = v := ⟨_, rfl⟩
  rw [hPk] at hK₁
  rw [hPa] at hA₁
  rw [y₁fr] at hq₁ hK₁ hA₁ hD₁
  have hkeep : ∀ y : Data (7 + (41 + bkH C)), (∀ j : Fin (7 + (41 + bkH C)), j.val < 7 →
      j ≠ coFr → j ≠ coRes → y.regs j = y₁.regs j) →
      ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro y hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hy _ (by simp) (by simp) (by simp), y₁roles _ (by simp) (by simp)]
  unfold CitedRun startCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  rw [hyperStart_hyper]
  by_cases hK0 : xi.K = []
  · have h0 : y₁.regs rtK = 0 := by rw [y₁tK, hK0]; rfl
    rw [ite_eq_left (List.isEmpty_iff.2 hK0)]
    wram_exec [h0, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hfr₂, hmem₂, hkeep₂⟩ :=
      empty_exec (O := O) C y₁ (N := N) y₁fr y₁one rfl hD₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, by omega, by omega,
      fun c hc' => by rw [hmem₂ c (by omega), y₁low c hc'], hkeep y₂ hkeep₂⟩
  · have hK0' : ¬ xi.K.isEmpty = true := fun h => hK0 (List.isEmpty_iff.1 h)
    have hne0 : ¬ xi.K.length = 0 := fun h => hK0 (List.length_eq_zero_iff.1 h)
    rw [ite_eq_right hK0']
    by_cases h1 : xi.A.card ≤ 1
    · have hlt : xi.A.card < 2 := by omega
      rw [ite_eq_left h1]
      wram_exec [y₁tK, y₁zero, hne0, y₁cnt, y₁two, hlt]
      obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
        base_exec C hw y₁ hK0 y₁fr y₁one y₁zero y₁two y₁three y₁N hPk hPa y₁tK y₁beta y₁half
          hK₁ hA₁ hD₁ (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, by omega, by omega,
        fun c hc' => by rw [hmem₂ c (by omega), y₁low c hc'], hkeep y₂ hkeep₂⟩
    · have hlt : ¬ xi.A.card < 2 := by omega
      rw [ite_eq_right h1]
      wram_exec [y₁tK, y₁zero, hne0, y₁cnt, y₁two, hlt]
      obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
        big_exec C hw y₁ hK0 y₁fr y₁P y₁one y₁zero y₁two y₁three y₁four y₁N hPk hPa y₁tK y₁beta
          y₁half hq₁ hK₁ hA₁ hD₁ (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, by omega, by omega,
        fun c hc' => by rw [hmem₂ c (by omega), y₁low c hc'], hkeep y₂ hkeep₂⟩

end Main

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
