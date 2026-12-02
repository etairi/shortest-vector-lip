import ShortestVectorLIP.WordRAM.SW19.CoHyperMixed2

/-!
# [SW19, Lemma 12] on the word RAM: the resumption of CL_Hyper and its transitions (M9, W4)

The resumption `HyperW.resumeCode C` refines `hyperResume O` (`WordRAM/SW19/CoHyper.lean`): the
kind of the state (cell 1 of the frame) selects `finalCode`, `iterIntCode`, `iterHypCode`,
`branchCode` (`WordRAM/SW19/CoHyperResume.lean`) or the bundle step (`bundLoadCode`, then
`bundNextCode` or the classes `mixedCode`, `WordRAM/SW19/CoHyperMixed*.lean`). With the first
transition (`WordRAM/SW19/CoHyperStartW.lean`) this gives **`hyperTrans C : ProcTrans 3 (hyperCo O)`**.
It proves no numbered statement of [SW19] or of the paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

section Program

variable (C : MembershipCode O)

/-- **The classes, part 1**: the chain of the entries of the bundles. -/
def mix1Code : Code .standard (7 + (41 + bkH C)) := ram[ rch ← rzero; rk ← #0; ⟪mix1Loop C⟫ ]

/-- **The classes of the case `1 < s < t`** after the answer to the last bundle. -/
def mixedCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪mix1Code C⟫; ⟪mix2Code C⟫; ⟪mix3Code C⟫ ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of the classes. -/
def mixedTime {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  bs.length * (mixT C A₂ bs + 2) + 4 + mix2Time A₂ bs + mix3Time bs.length + 4

/-- The cells of the classes. -/
def mixedAlloc {N : ℕ} (A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) : ℕ :=
  bs.length * mixA C A₂ bs + mix2Alloc bs.length + mix3Alloc bs.length

end Costs

section Mixed

variable (C : MembershipCode O)

set_option maxHeartbeats 8000000 in
/-- **The classes, part 1, on the word RAM.** -/
theorem mix1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f N Pl Pa1 Pa2 : ℕ}
    {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))} {l : List (LCoset N)}
    (hl : l.length = bs.length) (hne : ∀ b ∈ bs, b ≠ []) (hf : x.regs coFr = f)
    (hrL : x.regs rL = Pl) (hrA1 : x.regs rA1 = Pa1) (hrA2 : x.regs rA2 = Pa2)
    (hrs : x.regs rs = bs.length) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (htwo : x.regs rtwo = 2) (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hbs : HyperListListAt w x.mem Pl bs f) (hA₁ : VSetAt w x.mem Pa1 A₁ f)
    (hA₂ : VSetAt w x.mem Pa2 A₂ f) (hch : MatchChainAt w x.mem (x.regs rcur) l f)
    (hfit : Fits w (f + bs.length * mixA C A₂ bs)) :
    ∃ y, ExecWithin w (mix1Code C) x y (bs.length * (mixT C A₂ bs + 2) + 4) ∧
      MixChainAt w y.mem (y.regs rch)
        ((List.range bs.length).map (mixEntry O A₁ A₂ bs l.reverse)) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bs.length * mixA C A₂ bs ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → y.regs r = x.regs r := by
  unfold mix1Code
  wram_exec [hzero]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have z₁k : z₁.regs rk = 0 := by subst hz₁; wram_simp
  have z₁r : ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → z₁.regs r = x.regs r := by
    intro r hr; subst hz₁; wram_simp
  have hI : MInv C A₁ A₂ bs l z₁ f w (z₁.regs rk) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp [hf]; omega, by subst hz₁; wram_simp [hf]; omega, ?_, trivial,
      fun c _ => rfl, fun r _ => rfl⟩
    rw [List.drop_zero, em₁]
    have e : z₁.regs coFr = f := by subst hz₁; wram_simp [hf]
    have e' : z₁.regs rcur = x.regs rcur := by subst hz₁; wram_simp
    rw [e, e']; exact hch
  obtain ⟨y₂, hy₂, ⟨y₂lo, y₂hi, -, y₂ch, y₂low, y₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := rk) (limit := rs) (body := mix1Body C) (N := bs.length)
      (T := mixT C A₂ bs) (MInv C A₁ A₂ bs l z₁ f w)
      (fun z hz => by rw [hz.2.2.2.2.2 rs (by simp [mixKeep]), z₁r rs (by simp [mixKeep]), hrs])
      (mix1_step C hw (z₀ := z₁) hl hne (by rw [em₁]; exact hbs) (by rw [em₁]; exact hA₁)
        (by rw [em₁]; exact hA₂) (by rw [z₁r rL (by simp [mixKeep]), hrL])
        (by rw [z₁r rA1 (by simp [mixKeep]), hrA1]) (by rw [z₁r rA2 (by simp [mixKeep]), hrA2])
        (by rw [z₁r rs (by simp [mixKeep]), hrs]) (by rw [z₁r rone (by simp [mixKeep]), hone])
        (by rw [z₁r rtwo (by simp [mixKeep]), htwo])
        (by rw [z₁r coBeta (by simp [mixKeep]), hbeta])
        (by rw [z₁r coHalf (by simp [mixKeep]), hhalf]) hfit)
      (by omega) hI
  rw [z₁k, Nat.sub_zero] at hy₂
  rw [Nat.sub_self, ← List.range_eq_range'] at y₂ch
  refine WP.of_execWithin hy₂ ⟨by omega, y₂ch, y₂lo, y₂hi, fun c hc => by rw [y₂low c hc, em₁],
    fun r hr => by rw [y₂regs r hr, z₁r r hr]⟩

/-- There are at most as many classes as bundles. -/
theorem length_hyperMixedOf_le {N : ℕ} (A₁ A₂ : Finset (Fin N))
    (bs : List (List (LCoset N × Finset (Fin N)))) (ans : List (LCoset N)) :
    (hyperMixedOf (ser O) A₁ A₂ bs ans).length ≤ bs.length := by
  rw [hyperMixedOf, List.length_map]
  exact (length_ordClasses_le _ _).trans (by simp)

set_option maxHeartbeats 16000000 in
/-- **The classes of the case `1 < s < t` on the word RAM**, then the first request of the
iterated instance on them. -/
theorem mixed_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f N Pd Pl Pa1 Pa2 : ℕ}
    {D : LCoset N} {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))}
    {l : List (LCoset N)} (hl : l.length = bs.length) (hne : ∀ b ∈ bs, b ≠ [])
    (hf : x.regs coFr = f) (hrL : x.regs rL = Pl) (hrA1 : x.regs rA1 = Pa1)
    (hrA2 : x.regs rA2 = Pa2) (hrD : x.regs rD = Pd) (hN : x.regs rN = N)
    (hrs : x.regs rs = bs.length) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (htwo : x.regs rtwo = 2) (hthree : x.regs rthree = 3) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hbs : HyperListListAt w x.mem Pl bs f)
    (hA₁ : VSetAt w x.mem Pa1 A₁ f) (hA₂ : VSetAt w x.mem Pa2 A₂ f)
    (hD : LCosetAt w x.mem Pd D f) (hch : MatchChainAt w x.mem (x.regs rcur) l f)
    (hfit : Fits w (f + mixedAlloc C A₂ bs)) :
    ∃ y, ExecWithin w (mixedCode C) x y (mixedTime C A₂ bs) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (hyperIterHypStart N (hyperMixedOf (ser O) A₁ A₂ bs l.reverse) D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + mixedAlloc C A₂ bs ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : mixedAlloc C A₂ bs =
      bs.length * mixA C A₂ bs + mix2Alloc bs.length + mix3Alloc bs.length := rfl
  have htm : mixedTime C A₂ bs =
      bs.length * (mixT C A₂ bs + 2) + 4 + mix2Time A₂ bs + mix3Time bs.length + 4 := rfl
  have hans : l.reverse.length = bs.length := by simp [hl]
  obtain ⟨y₁, hy₁, hmix₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ :=
    mix1_exec C hw x hl hne hf hrL hrA1 hrA2 hrs hone hzero htwo hbeta hhalf hbs hA₁ hA₂ hch
      (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs coFr = v := ⟨_, rfl⟩
  rw [hF₁] at hmix₁ hlo₁ hhi₁
  obtain ⟨Hd, hHd⟩ : ∃ v, y₁.regs rch = v := ⟨_, rfl⟩
  rw [hHd] at hmix₁
  have y₁k : ∀ r : Fin (7 + (41 + bkH C)), mixKeep C r → ∀ v, x.regs r = v → y₁.regs r = v :=
    fun r hr v hv => by rw [hkeep₁ r hr, hv]
  obtain ⟨y₂, hy₂, hcl₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
    mix2_exec (O := O) C hw y₁ (A₁ := A₁) (A₂ := A₂) (bs := bs) (ans := l.reverse) hF₁
      (y₁k rs (by simp [mixKeep]) _ hrs) hHd (y₁k rone (by simp [mixKeep]) _ hone)
      (y₁k rtwo (by simp [mixKeep]) _ htwo) (y₁k rthree (by simp [mixKeep]) _ hthree) hmix₁
      (hfit.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs coFr = v := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ v, y₂.regs rL = v := ⟨_, rfl⟩
  rw [hF₂] at hcl₂ hlo₂ hhi₂
  rw [hLc] at hcl₂
  have y₂k : ∀ r : Fin (7 + (41 + bkH C)), (r.val < 5 ∨ r.val = 7 ∨ r.val = 9 ∨
      (14 ≤ r.val ∧ r.val < 18) ∨ r.val = 21) → ∀ v, x.regs r = v → y₂.regs r = v := by
    intro r hr v hv
    rw [hkeep₂ r (by omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)
      (fun e => by have := congrArg Fin.val e; simp at this; omega),
      hkeep₁ r (by simp only [mixKeep]; omega), hv]
  have hlow₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := hmem₂
  -- the classes as stored hypergraphs
  set ans := l.reverse with hansdef
  have hcells := hmix₁.cell
  simp only [List.length_map, List.length_range] at hcells
  have hidx : hyperMixedOf (ser O) A₁ A₂ bs ans = (mixIdxClasses O A₂ bs ans).map fun cl =>
      ⟨cl.map fun i => (ans.getD i mixDflt, hyperBundleKey A₁ (bs.getD i [])), A₁⟩ :=
    hyperMixedOf_eq_idx O A₁ A₂ bs ans hans
  have hA : ∀ y ∈ hyperMixedOf (ser O) A₁ A₂ bs ans, y.A = A₁ := by
    intro y hy
    rw [hidx, List.mem_map] at hy
    obtain ⟨cl, -, rfl⟩ := hy
    rfl
  have hcls : HyperListListAt w y₂.mem Lc ((hyperMixedOf (ser O) A₁ A₂ bs ans).map HyperInst.K)
      F₂ := by
    obtain ⟨hq, hlen, hcl⟩ := hcl₂
    rw [hidx, List.map_map]
    refine ⟨by simpa using hq, by simpa using hlen, fun c hc => ?_⟩
    simp only [List.length_map] at hc
    have h₁ := hcl c (by simpa using hc)
    simp only [List.getElem_map, Function.comp_apply] at h₁ ⊢
    refine hyperListAt_of_ptrs (fun i hi => ?_) h₁
    have his : i < bs.length := List.mem_range.1 (mem_of_mem_ordClasses (List.getElem_mem hc) hi)
    obtain ⟨-, -, hT, hR⟩ := hcells i his
    simp only [List.getElem_map, List.getElem_range] at hT hR
    exact ⟨(hT.mono_mem hlow₂).mono (by omega), (hR.mono_mem hlow₂).mono (by omega)⟩
  have hr := length_hyperMixedOf_le (O := O) A₁ A₂ bs ans
  have hm3a : mix3Alloc (hyperMixedOf (ser O) A₁ A₂ bs ans).length ≤ mix3Alloc bs.length := by
    unfold mix3Alloc; omega
  have hm3t : mix3Time (hyperMixedOf (ser O) A₁ A₂ bs ans).length ≤ mix3Time bs.length := by
    unfold mix3Time; have := Nat.mul_le_mul_right 25 hr; omega
  have hlow : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hlow₂ c (by omega), hmem₁ c hc]
  obtain ⟨y₃, hy₃, hY₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ :=
    mix3_exec (O := O) C y₂ (D := D) hA hF₂ hLc (y₂k rA1 (by simp) _ hrA1)
      (y₂k rD (by simp) _ hrD) (y₂k rN (by simp) _ hN)
      (y₂k rone (by simp) _ hone)
      (y₂k rzero (by simp) _ hzero)
      (y₂k rtwo (by simp) _ htwo)
      (y₂k rthree (by simp) _ hthree) hcls
      ((hA₁.mono_mem hlow).mono (by omega)) ((hD.mono_mem hlow).mono (by omega))
      (hfit.of_le (by omega))
  unfold mixedCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  refine WP.of_execWithin hy₃ ⟨by rw [htm]; omega, hY₃, by omega, by omega,
    fun c hc => by rw [hmem₃ c (by omega), hlow c hc], fun j hj h₁ h₂ => ?_⟩
  have h5 : j.val ≠ 5 := fun h => h₁ (Fin.ext h)
  have h6 : j.val ≠ 6 := fun h => h₂ (Fin.ext h)
  rw [hkeep₃ j hj h₁ h₂]
  exact y₂k j (Or.inl (by omega)) _ rfl

end Mixed

/-! ### The dispatch -/

section Dispatch

variable (C : MembershipCode O)

/-- **Kind `4`**: the bundle step. -/
def bundCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪bundLoadCode C⟫; if rj < rs then [ ⟪bundNextCode C⟫ ] else [ ⟪mixedCode C⟫ ] ]

/-- The constants and the kind of the state. -/
def resLoadCode : Code .standard (7 + (41 + bkH C)) := ram[
  rone ← #1; rzero ← #0; rtwo ← #2; rthree ← #3; rfour ← #4; rt ← coPa + rone; rkd ← *rt ]

/-- **The resumption of CL_Hyper.** -/
def resumeCode : Code .standard (7 + (41 + bkH C)) := ram[
  ⟪resLoadCode C⟫;
  if rkd = rzero then [ ⟪finalCode C⟫ ] else [
    if rkd = rone then [ ⟪iterIntCode C⟫ ] else [
      if rkd = rtwo then [ ⟪iterHypCode C⟫ ] else [
        if rkd = rthree then [ ⟪branchCode C⟫ ] else [ ⟪bundCode C⟫ ] ] ] ] ]

/-- **The bound charged to the resumption** (instructions and cells) on a state and an answer. -/
def hyperResumeTime : HyperSt → Ans → ℕ
  | .final N, _ => finalTime N + finalAlloc N + 20
  | .iterInt N _, _ => iterTime N + iterAlloc N + 20
  | .iterHyp N _, _ => iterTime N + iterAlloc N + 20
  | .branch st, a => BranchResumeW.time C hyperObjW st a + BranchResumeW.alloc C hyperObjW st a + 30
  | .bund N _ _ A₂ bs _ _, _ => bundLoadTime N + bundLoadAlloc N + bundNextTime + bundNextAlloc +
      mixedTime C A₂ bs + mixedAlloc C A₂ bs + 30

set_option maxHeartbeats 16000000 in
/-- **Kind `4` on the word RAM**: the next bundle, or the classes after the last one. -/
theorem bund_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f P N : ℕ}
    {D : LCoset N} {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))}
    {j : ℕ} {acc : List (LCoset N)} {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hone : x.regs rone = 1) (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2)
    (hthree : x.regs rthree = 3) (hfour : x.regs rfour = 4) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hs : HyperFrameAt O w x.mem P (.bund N D A₁ A₂ bs j acc) f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + (bundLoadAlloc N + bundNextAlloc + mixedAlloc C A₂ bs))) :
    ∃ y, ExecWithin w (bundCode C) x y
        (bundLoadTime N + bundNextTime + mixedTime C A₂ bs + 2) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (hyperResume O (.bund N D A₁ A₂ bs j acc) a) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + (bundLoadAlloc N + bundNextAlloc + mixedAlloc C A₂ bs) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), r.val < 7 → r ≠ coFr → r ≠ coRes → y.regs r = x.regs r := by
  have hs₀ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, hjlt, hne, -, hacc⟩ := hs₀
  obtain ⟨y₁, hy₁, y₁N, hD₁, hA1₁, hA2₁, hbs₁, y₁j, y₁s, hch₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ :=
    bundLoad_exec C x hf hP hone htwo hs ha (hfit.of_le (by omega))
  have y₁k : ∀ r : Fin (7 + (41 + bkH C)), (r.val < 5 ∨ (14 ≤ r.val ∧ r.val < 19)) →
      ∀ v, x.regs r = v → y₁.regs r = v := fun r hr v hv => by
    rw [hkeep₁ r (by omega) (fun e => by have := congrArg Fin.val e; simp at this; omega), hv]
  have hres : hyperResume O (.bund N D A₁ A₂ bs j acc) a =
      if h : j + 1 < bs.length then
        .call (.hyper N ⟨bs[j + 1], A₂⟩ D) (.bund N D A₁ A₂ bs (j + 1) (a.get N :: acc))
      else hyperIterHypStart N (hyperMixedOf (ser O) A₁ A₂ bs (a.get N :: acc).reverse) D := rfl
  rw [hres]
  unfold bundCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases hjs : j + 1 < bs.length
  · rw [dite_eq_left hjs]
    wram_exec [y₁j, y₁s, hjs]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      bundNext_exec (O := O) C y₁ hjs hne hacc rfl (y₁k rone (by simp) _ hone)
        (y₁k rzero (by simp) _ hzero) (y₁k rthree (by simp) _ hthree)
        (y₁k rfour (by simp) _ hfour) y₁N hD₁ hA1₁ hA2₁ hbs₁ y₁j hch₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun r hr h₁ h₂ => ?_⟩
    have h5 : r.val ≠ 5 := fun h => h₁ (Fin.ext h)
    have h6 : r.val ≠ 6 := fun h => h₂ (Fin.ext h)
    rw [hkeep₂ r hr h₁ h₂]
    exact y₁k r (Or.inl (by omega)) _ rfl
  · rw [dite_eq_right hjs]
    have hjs' : ¬ j + 1 < bs.length := hjs
    wram_exec [y₁j, y₁s, hjs']
    have hl : (a.get N :: acc).length = bs.length := by simp; omega
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      mixed_exec C hw y₁ (D := D) hl hne rfl rfl rfl rfl rfl y₁N y₁s
        (y₁k rone (by simp) _ hone) (y₁k rzero (by simp) _ hzero) (y₁k rtwo (by simp) _ htwo)
        (y₁k rthree (by simp) _ hthree) (y₁k coBeta (by simp) _ hbeta)
        (y₁k coHalf (by simp) _ hhalf) hbs₁ hA1₁ hA2₁ hD₁ hch₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun r hr h₁ h₂ => ?_⟩
    have h5 : r.val ≠ 5 := fun h => h₁ (Fin.ext h)
    have h6 : r.val ≠ 6 := fun h => h₂ (Fin.ext h)
    rw [hkeep₂ r hr h₁ h₂]
    exact y₁k r (Or.inl (by omega)) _ rfl

end Dispatch

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
